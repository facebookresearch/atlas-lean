/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Name

/-!
# SVCB and HTTPS SvcParams on the wire (RFC 9460 §2.2, §2.4.3, §7, §8)

The RDATA is SvcPriority (two octets), the uncompressed TargetName, then SvcParams to the end of
the RDATA. Each SvcParam is a 2-octet key, a 2-octet value length and the value (§2.2). A client
treats the RR as malformed if the data ends inside a SvcParam, if keys are not strictly
increasing, or if a value does not have its key's format (§2.2). A ServiceMode RR must also be
self-consistent (§2.4.3): keys listed in `mandatory` are present (§8), and `no-default-alpn`
comes with `alpn` (§7.1.1).
-/

namespace DnsWire.Svcb

/-- A SvcParam: its key and its value octets. -/
structure Param where
  /-- SvcParamKey. -/
  key : Nat
  /-- SvcParamValue in wire format. -/
  value : Bytes
deriving DecidableEq, Repr

/-! The keys RFC 9460 §14.3.2 registers. -/
namespace Key
/-- `mandatory` (§8). -/
def mandatory : Nat := 0
/-- `alpn` (§7.1). -/
def alpn : Nat := 1
/-- `no-default-alpn` (§7.1). -/
def noDefaultAlpn : Nat := 2
/-- `port` (§7.2). -/
def port : Nat := 3
/-- `ipv4hint` (§7.3). -/
def ipv4hint : Nat := 4
/-- `ech` (reserved by §14.3.2). -/
def ech : Nat := 5
/-- `ipv6hint` (§7.3). -/
def ipv6hint : Nat := 6
end Key

/-- The wire domain of a SvcParam (§2.2): a two-octet key other than 65535, which §14.3.2
registers as "Invalid key", and a value whose length fits the two-octet length field. -/
def Param.Valid (p : Param) : Bool := decide (p.key < 65535) && decide (p.value.length < 65536)

/-- One SvcParam in wire format (§2.2). A raw serializer: the key and the length are written
mod 65536, so it is faithful only on `Param.Valid` parameters (`paramsWire` checks them). -/
def encodeParam (p : Param) : Bytes := u16 p.key ++ u16 p.value.length ++ p.value

/-- SvcParams in wire format. -/
def encodeParams : List Param → Bytes
  | [] => []
  | p :: ps => encodeParam p ++ encodeParams ps

theorem encodeParams_eq_flatten : ∀ ps : List Param, encodeParams ps = (ps.map encodeParam).flatten
  | [] => rfl
  | p :: ps => by simp [encodeParams, encodeParams_eq_flatten ps]

/-- The executable form of `encodeParams`: one concatenation, no recursion per parameter. -/
def encodeParamsImpl (ps : List Param) : Bytes := (ps.map encodeParam).flatten

@[csimp] theorem encodeParams_eq_encodeParamsImpl : @encodeParams = @encodeParamsImpl := by
  funext ps
  exact encodeParams_eq_flatten ps

/-- SvcParams that exactly fill `b`; `none` if the data ends inside a SvcParam (§2.2). -/
def decodeParams : Nat → Bytes → Option (List Param)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, k1 :: k2 :: l1 :: l2 :: rest =>
    if be16 l1 l2 ≤ rest.length then
      (decodeParams fuel (rest.drop (be16 l1 l2))).map (⟨be16 k1 k2, rest.take (be16 l1 l2)⟩ :: ·)
    else none
  | _ + 1, _ => none

/-- `decodeParams` with the length of the input carried in `len`, so that no suffix is measured
again, and the parameters read so far in `acc`, in reverse: one tail call per SvcParam, and each
octet is visited a constant number of times. -/
def decodeParamsTR : Nat → Bytes → Nat → List Param → Option (List Param)
  | _, [], _, acc => some acc.reverse
  | 0, _ :: _, _, _ => none
  | fuel + 1, k1 :: k2 :: l1 :: l2 :: rest, len, acc =>
    if be16 l1 l2 ≤ len - 4 then
      decodeParamsTR fuel (rest.drop (be16 l1 l2)) (len - 4 - be16 l1 l2)
        (⟨be16 k1 k2, rest.take (be16 l1 l2)⟩ :: acc)
    else none
  | _ + 1, _, _, _ => none

theorem decodeParamsTR_eq : ∀ (fuel : Nat) (b : Bytes) (acc : List Param),
    decodeParamsTR fuel b b.length acc = (decodeParams fuel b).map (acc.reverse ++ ·)
  | _, [], acc => by simp [decodeParamsTR, decodeParams]
  | 0, _ :: _, acc => by simp [decodeParamsTR, decodeParams]
  | fuel + 1, [_], acc => by simp [decodeParamsTR, decodeParams]
  | fuel + 1, [_, _], acc => by simp [decodeParamsTR, decodeParams]
  | fuel + 1, [_, _, _], acc => by simp [decodeParamsTR, decodeParams]
  | fuel + 1, k1 :: k2 :: l1 :: l2 :: rest, acc => by
    simp only [decodeParamsTR, decodeParams, List.length_cons,
      show rest.length + 1 + 1 + 1 + 1 - 4 = rest.length by omega]
    split
    · have := decodeParamsTR_eq fuel (rest.drop (be16 l1 l2))
        (⟨be16 k1 k2, rest.take (be16 l1 l2)⟩ :: acc)
      rw [List.length_drop] at this
      rw [this]
      cases decodeParams fuel (rest.drop (be16 l1 l2)) <;> simp
    · rfl

/-- The executable form of `decodeParams`, linear in the input
(`decodeParams_eq_decodeParamsImpl`). -/
def decodeParamsImpl (fuel : Nat) (b : Bytes) : Option (List Param) :=
  decodeParamsTR fuel b b.length []

@[csimp] theorem decodeParams_eq_decodeParamsImpl : @decodeParams = @decodeParamsImpl := by
  funext fuel b
  simp [decodeParamsImpl, decodeParamsTR_eq]

/-- The SvcParams of `w`; each takes at least four octets, so `w.length` is enough fuel. -/
def params (w : Bytes) : Option (List Param) := decodeParams w.length w

/-- The alpn-ids of an `alpn` value: each a length octet and that many octets, at least one octet
long (§7.1.1: alpn-id = 1*255OCTET), exactly filling the value. -/
def alpnIds : Nat → Bytes → Option (List Bytes)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, len :: rest =>
    if 0 < len.toNat ∧ len.toNat ≤ rest.length then
      (alpnIds fuel (rest.drop len.toNat)).map (rest.take len.toNat :: ·)
    else none

/-- `alpnIds` with the length of the input carried in `n` and the ids read so far in `acc`, in
reverse: one tail call per alpn-id. -/
def alpnIdsTR : Nat → Bytes → Nat → List Bytes → Option (List Bytes)
  | _, [], _, acc => some acc.reverse
  | 0, _ :: _, _, _ => none
  | fuel + 1, len :: rest, n, acc =>
    if 0 < len.toNat ∧ len.toNat ≤ n - 1 then
      alpnIdsTR fuel (rest.drop len.toNat) (n - 1 - len.toNat) (rest.take len.toNat :: acc)
    else none

theorem alpnIdsTR_eq : ∀ (fuel : Nat) (b : Bytes) (acc : List Bytes),
    alpnIdsTR fuel b b.length acc = (alpnIds fuel b).map (acc.reverse ++ ·)
  | _, [], acc => by simp [alpnIdsTR, alpnIds]
  | 0, _ :: _, acc => by simp [alpnIdsTR, alpnIds]
  | fuel + 1, len :: rest, acc => by
    simp only [alpnIdsTR, alpnIds, List.length_cons, Nat.add_sub_cancel]
    split
    · have := alpnIdsTR_eq fuel (rest.drop len.toNat) (rest.take len.toNat :: acc)
      rw [List.length_drop] at this
      rw [this]
      cases alpnIds fuel (rest.drop len.toNat) <;> simp
    · rfl

/-- The executable form of `alpnIds`, linear in the input (`alpnIds_eq_alpnIdsImpl`). -/
def alpnIdsImpl (fuel : Nat) (b : Bytes) : Option (List Bytes) := alpnIdsTR fuel b b.length []

@[csimp] theorem alpnIds_eq_alpnIdsImpl : @alpnIds = @alpnIdsImpl := by
  funext fuel b
  simp [alpnIdsImpl, alpnIdsTR_eq]

/-- §7.1.1: "at least one alpn-id prefixed by its length as a single octet ... These pairs MUST
exactly fill the SvcParamValue". -/
def alpnOk (v : Bytes) : Bool :=
  match alpnIds v.length v with
  | some (_ :: _) => true
  | _ => false

/-- The keys of a `mandatory` value, two octets each. -/
def keyList : Bytes → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: rest => (keyList rest).map (be16 a b :: ·)

/-- `keyList` with the keys read so far in `acc`, in reverse: one tail call per key. -/
def keyListTR : Bytes → List Nat → Option (List Nat)
  | [], acc => some acc.reverse
  | [_], _ => none
  | a :: b :: rest, acc => keyListTR rest (be16 a b :: acc)

theorem keyListTR_eq : ∀ (b : Bytes) (acc : List Nat),
    keyListTR b acc = (keyList b).map (acc.reverse ++ ·)
  | [], acc => by simp [keyListTR, keyList]
  | [_], acc => by simp [keyListTR, keyList]
  | a :: b :: rest, acc => by
    simp only [keyListTR, keyList]
    rw [keyListTR_eq rest]
    cases keyList rest <;> simp

/-- The executable form of `keyList` (`keyList_eq_keyListImpl`). -/
def keyListImpl (b : Bytes) : Option (List Nat) := keyListTR b []

@[csimp] theorem keyList_eq_keyListImpl : @keyList = @keyListImpl := by
  funext b
  simp [keyListImpl, keyListTR_eq]

/-- Strictly increasing. -/
def increasing : List Nat → Bool
  | a :: b :: rest => decide (a < b) && increasing (b :: rest)
  | _ => true

theorem increasing_iff_pairwise : ∀ l : List Nat, increasing l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [increasing]
  | [a] => by simp [increasing]
  | a :: b :: rest => by
    have ih := increasing_iff_pairwise (b :: rest)
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hab, hb⟩
      refine List.Pairwise.cons ?_ hb
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact Nat.lt_trans hab (List.rel_of_pairwise_cons hb hc)
    · intro h
      exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..), h.of_cons⟩

/-- §8: one or more valid keys (not 65535, §14.3.2), "in strictly increasing numeric order" on the
wire, and the key `mandatory` "MUST NOT appear in its own value-list". -/
def mandatoryOk (v : Bytes) : Bool :=
  match keyList v with
  | some ks =>
    !ks.isEmpty && increasing ks && ks.all fun k => decide (k ≠ Key.mandatory) && decide (k < 65535)
  | none => false

/-- The value formats of §7 and §8. `ech` (defined outside RFC 9460) and unregistered keys are
opaque here. -/
def valueOk (key : Nat) (v : Bytes) : Bool :=
  if key = Key.mandatory then mandatoryOk v
  else if key = Key.alpn then alpnOk v
  else if key = Key.noDefaultAlpn then v.isEmpty
  else if key = Key.port then decide (v.length = 2)
  else if key = Key.ipv4hint then decide (0 < v.length ∧ v.length % 4 = 0)
  else if key = Key.ipv6hint then decide (0 < v.length ∧ v.length % 16 = 0)
  else true

/-- §2.2: every parameter in the wire domain, keys strictly increasing, and every value in its
key's format. -/
def wellFormed (ps : List Param) : Bool :=
  ps.all Param.Valid && increasing (ps.map (·.key)) && ps.all fun p => valueOk p.key p.value

/-- §2.2: SvcParams in wire format that a client does not consider malformed. The field consumes
the remainder of the RDATA, "so smaller than 65535 octets". -/
def wireOk (w : Bytes) : Bool :=
  decide (w.length < 65535) &&
    match params w with
    | some ps => wellFormed ps
    | none => false

/-- SvcParams in wire format, or `none` when one is outside the wire domain or the whole field
would not be smaller than 65535 octets (§2.2). -/
def paramsWire (ps : List Param) : Option Bytes :=
  if ps.all Param.Valid && decide ((encodeParams ps).length < 65535) then some (encodeParams ps)
  else none

/-- Insert `x` into a list sorted by strictly increasing `key`; `none` when its key is already
there. -/
def insertBy {α : Type} (key : α → Nat) (x : α) : List α → Option (List α)
  | [] => some [x]
  | y :: ys => if key x < key y then some (x :: y :: ys) else if key x = key y then none
      else (insertBy key x ys).map (y :: ·)

/-- The elements of `l` in strictly increasing `key` order, by repeated `insertBy`; `none` when
two of them have the same key. -/
def sortBy {α : Type} (key : α → Nat) (l : List α) : Option (List α) :=
  l.foldl (fun o x => o.bind (insertBy key x)) (some [])

theorem insertBy_spec {α : Type} (key : α → Nat) : ∀ (x : α) (ys : List α),
    (ys.map key).Pairwise (· < ·) →
    (key x ∈ ys.map key → insertBy key x ys = none) ∧
    (key x ∉ ys.map key → ∃ r, insertBy key x ys = some r ∧ r.Perm (x :: ys) ∧
      (r.map key).Pairwise (· < ·))
  | x, [], _ => by simp [insertBy]
  | x, y :: ys, hs => by
    have hs' : (ys.map key).Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hy : ∀ z ∈ ys, key y < key z := by
      intro z hz; exact (List.pairwise_cons.mp hs).1 _ (List.mem_map_of_mem hz)
    obtain ⟨ih1, ih2⟩ := insertBy_spec key x ys hs'
    constructor
    · intro hmem
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hmem
      simp only [insertBy]
      by_cases h1 : key x < key y
      · exfalso
        rcases hmem with h | ⟨z, hz, hzx⟩
        · omega
        · have := hy z hz; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : key x = key y
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          have : key x ∈ ys.map key := by
            rcases hmem with h | ⟨z, hz, hzx⟩
            · exact absurd h h2
            · exact List.mem_map.mpr ⟨z, hz, hzx⟩
          rw [ih1 this]; rfl
    · intro hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [insertBy]
      by_cases h1 : key x < key y
      · simp only [h1, ↓reduceIte]
        refine ⟨_, rfl, List.Perm.refl _, ?_⟩
        simp only [List.map_cons]
        refine List.Pairwise.cons ?_ hs
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h1
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
          exact Nat.lt_trans h1 (hy z hz)
      · simp only [h1, hnot.1, ↓reduceIte]
        obtain ⟨r, hr, hperm, hsort⟩ := ih2 hnot.2
        refine ⟨y :: r, by rw [hr]; rfl, ?_, ?_⟩
        · exact (List.Perm.cons y hperm).trans (List.Perm.swap x y ys)
        · simp only [List.map_cons]
          refine List.Pairwise.cons ?_ hsort
          intro c hc
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
          rcases List.mem_cons.mp (hperm.mem_iff.mp hz) with rfl | hz
          · omega
          · exact hy z hz

/-- Repeated insertion gives a strictly sorted permutation exactly when the keys are distinct. -/
theorem foldl_insertBy {α : Type} (key : α → Nat) : ∀ (l acc : List α),
    (acc.map key).Pairwise (· < ·) →
    ((((acc ++ l).map key).Nodup) → ∃ r, l.foldl (fun o x => o.bind (insertBy key x)) (some acc)
      = some r ∧ r.Perm (acc ++ l) ∧ (r.map key).Pairwise (· < ·)) ∧
    (¬ ((acc ++ l).map key).Nodup → l.foldl (fun o x => o.bind (insertBy key x)) (some acc) = none)
  | [], acc, hs => by
    refine ⟨fun _ => ⟨acc, by simp, by simp, hs⟩, fun hnd => ?_⟩
    exfalso; apply hnd
    simpa using List.nodup_iff_pairwise_ne.mpr (hs.imp fun h => Nat.ne_of_lt h)
  | x :: l, acc, hs => by
    have hnone : ∀ l' : List α, l'.foldl (fun o x => o.bind (insertBy key x)) none = none := by
      intro l'; induction l' with
      | nil => rfl
      | cons _ _ ih => simpa using ih
    obtain ⟨hin, hfresh⟩ := insertBy_spec key x acc hs
    by_cases hx : key x ∈ acc.map key
    · have h0 := hin hx
      refine ⟨fun hnd => ?_, fun _ => ?_⟩
      · exfalso
        rw [List.map_append, List.map_cons, List.nodup_append] at hnd
        exact (hnd.2.2 _ hx _ (List.mem_cons_self ..)) rfl
      · simp only [List.foldl_cons, Option.bind_some, h0, hnone]
    · obtain ⟨r, hr, hperm, hsort⟩ := hfresh hx
      have ih := foldl_insertBy key l r hsort
      have hperm' : (r ++ l).Perm (acc ++ x :: l) := by
        have := hperm.append_right l
        simpa using this.trans
          (by simpa using (List.perm_middle (a := x) (l₁ := acc) (l₂ := l)).symm)
      have hnd_iff : ((r ++ l).map key).Nodup ↔ ((acc ++ x :: l).map key).Nodup :=
        (hperm'.map key).nodup_iff
      simp only [List.foldl_cons, Option.bind_some, hr]
      refine ⟨fun hnd => ?_, fun hnd => ?_⟩
      · obtain ⟨r', h1, h2, h3⟩ := ih.1 (hnd_iff.mpr hnd)
        exact ⟨r', h1, h2.trans hperm', h3⟩
      · exact ih.2 (fun h => hnd (hnd_iff.mp h))

/-- The executable form of `sortBy`: a merge sort by key, then the check that the keys strictly
increase (`sortBy_eq_sortByImpl`). -/
def sortByImpl {α : Type} (key : α → Nat) (l : List α) : Option (List α) :=
  let s := l.mergeSort fun a b => decide (key a ≤ key b)
  if increasing (s.map key) then some s else none

@[csimp] theorem sortBy_eq_sortByImpl : @sortBy = @sortByImpl := by
  funext α key l
  have hperm := List.mergeSort_perm l (fun a b => decide (key a ≤ key b))
  have hsorted := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) l
  have hle : ((l.mergeSort fun a b => decide (key a ≤ key b)).map key).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]; exact hsorted.imp (by simp)
  obtain ⟨h1, h2⟩ := foldl_insertBy key l [] (by simp)
  simp only [List.nil_append] at h1 h2
  unfold sortBy sortByImpl
  by_cases hnd : (l.map key).Nodup
  · obtain ⟨r, hr, hrperm, hrsort⟩ := h1 hnd
    have hsnd : ((l.mergeSort fun a b => decide (key a ≤ key b)).map key).Nodup :=
      ((hperm.map key).nodup_iff).mpr hnd
    have hslt : ((l.mergeSort fun a b => decide (key a ≤ key b)).map key).Pairwise (· < ·) :=
      List.Pairwise.imp₂ (fun _ _ h h' => Nat.lt_of_le_of_ne h h') hle
        (List.nodup_iff_pairwise_ne.mp hsnd)
    rw [hr]
    simp only [(increasing_iff_pairwise _).mpr hslt, ↓reduceIte]
    congr 1
    apply List.Perm.eq_of_pairwise (le := fun a b => key a < key b)
    · intro a b _ _ hab hba; omega
    · exact List.pairwise_map.mp hrsort
    · exact List.pairwise_map.mp hslt
    · exact hrperm.trans hperm.symm
  · rw [h2 hnd]
    have hinc : increasing ((l.mergeSort fun a b => decide (key a ≤ key b)).map key) = false := by
      rw [Bool.eq_false_iff]
      intro hinc
      apply hnd
      have := (increasing_iff_pairwise _).mp hinc
      exact ((hperm.map key).nodup_iff).mp (List.nodup_iff_pairwise_ne.mpr (this.imp Nat.ne_of_lt))
    simp only [hinc]
    rfl

/-- §2.1, §2.2: presentation-format SvcParams may appear in any order; the wire format lists them
in increasing key order. `none` when a key appears twice (§2.2: "SvcParamKeys SHALL appear in
increasing numeric order", no key twice). -/
def sortParams (ps : List Param) : Option (List Param) := sortBy Param.key ps

/-- §2.4.3: every key in the `mandatory` list is present (§8), and `no-default-alpn` comes with
`alpn` (§7.1.1). -/
def selfConsistent (ps : List Param) : Bool :=
  let present (k : Nat) : Bool := ps.any fun p => decide (p.key = k)
  let mandatoryPresent : Bool :=
    match ps.find? (fun p => decide (p.key = Key.mandatory)) with
    | some p =>
      match keyList p.value with
      | some ks => ks.all present
      | none => false
    | none => true
  mandatoryPresent && (!present Key.noDefaultAlpn || present Key.alpn)

/-- Presence of each key below 2^16 in `ps`, as a table indexed by key. -/
def keyTable (ps : List Param) : Array Bool :=
  ps.foldl (fun t p => t.setIfInBounds p.key true) (Array.replicate 65536 false)

theorem keyTable_getD (ps : List Param) {k : Nat} (hk : k < 65536) :
    (keyTable ps)[k]?.getD false = ps.any fun p => decide (p.key = k) := by
  have gen : ∀ (l : List Param) (t : Array Bool), t.size = 65536 →
      (l.foldl (fun t p => t.setIfInBounds p.key true) t)[k]?.getD false =
        (t[k]?.getD false || l.any fun p => decide (p.key = k)) := by
    intro l
    induction l with
    | nil => intro t _; simp
    | cons p l ih =>
      intro t ht
      rw [List.foldl_cons, ih _ (by simp [ht])]
      by_cases hp : p.key = k
      · subst hp; simp [ht, hk]
      · simp [hp]
  rw [keyTable, gen ps _ (by simp)]
  simp [hk]

theorem keyTable_present (ps : List Param) (k : Nat) :
    (if k < 65536 then (keyTable ps)[k]?.getD false else ps.any fun p => decide (p.key = k)) =
      ps.any fun p => decide (p.key = k) := by
  split
  · exact keyTable_getD ps (by assumption)
  · rfl

/-- The executable form of `selfConsistent`: key presence is read from `keyTable`, built once, so
the `mandatory` check costs one lookup per listed key (`selfConsistent_eq_selfConsistentImpl`). -/
def selfConsistentImpl (ps : List Param) : Bool :=
  let t := keyTable ps
  let present (k : Nat) : Bool :=
    if k < 65536 then t[k]?.getD false else ps.any fun p => decide (p.key = k)
  let mandatoryPresent : Bool :=
    match ps.find? (fun p => decide (p.key = Key.mandatory)) with
    | some p =>
      match keyList p.value with
      | some ks => ks.all present
      | none => false
    | none => true
  mandatoryPresent && (!present Key.noDefaultAlpn || present Key.alpn)

@[csimp] theorem selfConsistent_eq_selfConsistentImpl :
    @selfConsistent = @selfConsistentImpl := by
  funext ps
  simp only [selfConsistent, selfConsistentImpl, keyTable_present]

/-- §2.2 RDATA: SvcPriority, the uncompressed TargetName, the SvcParams. A raw serializer: the
priority is written mod 65536 and the target as given. -/
def rdata (priority : Nat) (target : Name) (ps : List Param) : Bytes :=
  u16 priority ++ encodeName target ++ encodeParams ps

theorem length_encodeParams_ge (ps : List Param) : 4 * ps.length ≤ (encodeParams ps).length := by
  induction ps with
  | nil => simp [encodeParams]
  | cons p ps ih => simp [encodeParams, encodeParam, length_u16]; omega

theorem decodeParams_encodeParams : ∀ (ps : List Param) (fuel : Nat), ps.length ≤ fuel →
    (∀ p ∈ ps, p.key < 65536 ∧ p.value.length < 65536) →
    decodeParams fuel (encodeParams ps) = some ps
  | [], fuel, _, _ => by cases fuel <;> simp [encodeParams, decodeParams]
  | p :: ps, fuel + 1, hf, hp => by
    have ⟨hk, hv⟩ := hp p (List.mem_cons_self ..)
    have ih := decodeParams_encodeParams ps fuel (by simp at hf; omega)
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hk' : be16 (UInt8.ofNat (p.key / 256)) (UInt8.ofNat p.key) = p.key := by
      simp [be16, UInt8.toNat_ofNat']; omega
    have hv' : be16 (UInt8.ofNat (p.value.length / 256)) (UInt8.ofNat p.value.length) =
        p.value.length := by
      simp [be16, UInt8.toNat_ofNat']; omega
    simp only [encodeParams, encodeParam, u16, List.cons_append, List.nil_append,
      decodeParams, hk', hv', List.length_append, Nat.le_add_right, ite_true,
      List.drop_left, List.take_left, ih, Option.map_some]
  | _ :: _, 0, hf, _ => by simp at hf

/-- SvcParams in wire format decode back to themselves. -/
theorem params_encodeParams (ps : List Param)
    (hp : ∀ p ∈ ps, p.key < 65536 ∧ p.value.length < 65536) :
    params (encodeParams ps) = some ps :=
  decodeParams_encodeParams ps _ (by have := length_encodeParams_ge ps; omega) hp

/-- SvcParams in the wire domain round-trip through `paramsWire`. -/
theorem params_paramsWire (ps : List Param) (w : Bytes) (h : paramsWire ps = some w) :
    params w = some ps := by
  unfold paramsWire at h
  split at h
  · rename_i hv
    cases h
    simp only [Bool.and_eq_true] at hv
    refine params_encodeParams ps fun p hp => ?_
    have := List.all_eq_true.mp hv.1 p hp
    simp only [Param.Valid, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  · cases h

end DnsWire.Svcb

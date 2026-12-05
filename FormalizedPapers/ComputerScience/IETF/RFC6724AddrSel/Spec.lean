/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith
/-!
# RFC 6724 §2-§6: default destination address selection

Written from the RFC text. An address is its 128-bit value, most significant bit first (`Addr`);
an IPv4 address is its 32-bit value (`Addr4`), represented as its IPv4-mapped address (§3.2). The
types enforce both widths. Rules 3, 4 and 7 read facts an implementation learns from the host
(deprecated sources, Mobile IPv6 home and care-of addresses, encapsulating interfaces); they are
fields of `Cand`.
-/

namespace Rfc6724.AddrSel

open scoped Quic

/-- An IPv6 address: its 128-bit value, most significant bit first. -/
abbrev Addr := Fin (2 ^ 128)

/-- An IPv4 address: its 32-bit value. -/
abbrev Addr4 := Fin (2 ^ 32)

/-- §3.2: the IPv4-mapped address `::ffff:v4`. -/
def mapped (v4 : Addr4) : Addr := ⟨0xffff * 2 ^ 32 + v4.val, by have := v4.isLt; omega_nc⟩

/-- An address is IPv4 when it is IPv4-mapped (§3.2). -/
def isIPv4 (a : Addr) : Bool := a.val / 2 ^ 32 == 0xffff

/-- The addresses `isIPv4` accepts are exactly the IPv4-mapped addresses of IPv4 addresses. -/
theorem isIPv4_iff (a : Addr) : isIPv4 a = true ↔ ∃ v4, mapped v4 = a := by
  constructor
  · intro h
    have h : a.val / 2 ^ 32 = 0xffff := by simpa [isIPv4] using h
    exact ⟨⟨a.val % 2 ^ 32, Nat.mod_lt _ (by decide)⟩, Fin.ext (by simp only [mapped]; omega_nc)⟩
  · rintro ⟨v4, rfl⟩
    have := v4.isLt
    simp only [isIPv4, mapped, beq_iff_eq]
    omega_nc

/-- Every IPv4 address maps to an IPv4 address; no input carries into the `0xffff` marker. -/
theorem isIPv4_mapped (v4 : Addr4) : isIPv4 (mapped v4) = true := (isIPv4_iff _).mpr ⟨v4, rfl⟩

/-- A policy table row: prefix, prefix length, precedence and label (§2.1). -/
structure Row where
  /-- The prefix, as an address. -/
  pfx : Addr
  /-- The prefix length in bits, at most 128. -/
  len : Fin 129
  /-- Its precedence. -/
  precedence : Nat
  /-- Its label. -/
  label : Nat
deriving DecidableEq, Repr

/-- The prefix of `r` matches `a`: their first `len` bits agree. -/
def Row.matches (r : Row) (a : Addr) : Bool :=
  a.val / 2 ^ (128 - r.len.val) == r.pfx.val / 2 ^ (128 - r.len.val)

/-- §2.1: the default policy table, in the RFC's order. -/
def policyTable : List Row :=
  [⟨1, 128, 50, 0⟩, ⟨0, 0, 40, 1⟩, ⟨0xffff * 2 ^ 32, 96, 35, 4⟩, ⟨0x2002 * 2 ^ 112, 16, 30, 2⟩,
   ⟨0x2001 * 2 ^ 112, 32, 5, 5⟩, ⟨0xfc00 * 2 ^ 112, 7, 3, 13⟩, ⟨0, 96, 1, 3⟩,
   ⟨0xfec0 * 2 ^ 112, 10, 1, 11⟩, ⟨0x3ffe * 2 ^ 112, 16, 1, 12⟩]

/-- The same rows by decreasing prefix length (`byLength_sub`, `table_sub`, `byLength_sorted`). -/
def byLength : List Row :=
  [⟨1, 128, 50, 0⟩, ⟨0xffff * 2 ^ 32, 96, 35, 4⟩, ⟨0, 96, 1, 3⟩, ⟨0x2001 * 2 ^ 112, 32, 5, 5⟩,
   ⟨0x2002 * 2 ^ 112, 16, 30, 2⟩, ⟨0x3ffe * 2 ^ 112, 16, 1, 12⟩, ⟨0xfec0 * 2 ^ 112, 10, 1, 11⟩,
   ⟨0xfc00 * 2 ^ 112, 7, 3, 13⟩, ⟨0, 0, 40, 1⟩]

theorem byLength_sub : ∀ r ∈ byLength, r ∈ policyTable := by decide

theorem table_sub : ∀ r ∈ policyTable, r ∈ byLength := by decide

theorem byLength_sorted : byLength.Pairwise (fun r s => s.len ≤ r.len) := by decide

/-- The row of `::/0`, which matches every address. -/
def anyRow : Row := ⟨0, 0, 40, 1⟩

/-- The first row of `rows` whose prefix matches `a`. -/
def firstMatch (a : Addr) : List Row → Option Row
  | [] => none
  | r :: rs => if r.matches a then some r else firstMatch a rs

theorem firstMatch_eq (a : Addr) : ∀ rows, firstMatch a rows = rows.find? (·.matches a)
  | [] => rfl
  | r :: rs => by
    simp only [firstMatch, List.find?_cons]
    cases r.matches a <;> simp [firstMatch_eq a rs]

/-- §2.1: longest-matching-prefix lookup, the first match in `byLength` (`lookup_longest`). -/
def lookup (a : Addr) : Row := (firstMatch a byLength).getD anyRow

/-- `Precedence(A)` (§2.1). -/
def precedence (a : Addr) : Nat := (lookup a).precedence

/-- `Label(A)` (§2.1). -/
def label (a : Addr) : Nat := (lookup a).label

theorem lookup_mem (a : Addr) : lookup a ∈ policyTable := by
  unfold lookup
  rw [firstMatch_eq]
  cases h : byLength.find? (·.matches a) with
  | none => decide
  | some r => exact byLength_sub _ (List.mem_of_find?_eq_some h)

theorem lookup_matches (a : Addr) : (lookup a).matches a = true := by
  unfold lookup
  rw [firstMatch_eq]
  cases h : byLength.find? (·.matches a) with
  | none =>
    have : anyRow ∈ byLength := by decide
    have hm := List.find?_eq_none.mp h anyRow this
    have hm : ¬ (a.val / 2 ^ 128 == 0) = true := hm
    rw [beq_iff_eq] at hm
    exact absurd a.isLt (by omega_nc)
  | some r => simpa using List.find?_some h

theorem find_longest {l : List Row} (hs : l.Pairwise (fun r s => s.len ≤ r.len)) (a : Addr)
    {r : Row} (h : l.find? (·.matches a) = some r) :
    ∀ s ∈ l, s.matches a = true → s.len ≤ r.len := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    intro s hs' hm
    rw [List.pairwise_cons] at hs
    by_cases hx : x.matches a = true
    · simp only [List.find?_cons, hx, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact Nat.le_refl _
      · exact hs.1 s hs'
    · simp only [List.find?_cons, hx] at h
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact absurd hm hx
      · exact ih hs.2 h s hs' hm

/-- The lookup returns a matching row of maximal prefix length. -/
theorem lookup_longest (a : Addr) : ∀ s ∈ policyTable, s.matches a = true → s.len ≤ (lookup a).len := by
  intro s hs hm
  unfold lookup
  rw [firstMatch_eq]
  cases h : byLength.find? (·.matches a) with
  | none =>
    have := List.find?_eq_none.mp h s (table_sub _ hs)
    exact absurd hm (by simpa using this)
  | some r => exact find_longest byLength_sorted a h s (table_sub _ hs) hm

/-- §2.1: `lookup` returns a row whose prefix matches and no matching row has a longer prefix. -/
theorem lookup_spec (a : Addr) :
    (lookup a).matches a = true ∧
      ∀ s ∈ policyTable, s.matches a = true → s.len ≤ (lookup a).len :=
  ⟨lookup_matches a, lookup_longest a⟩

/-- Scopes (§3.1, §3.2), valued as the RFC 4291 §2.7 multicast scope field: link-local 2,
site-local 5, global 14. -/
def scope (a : Addr) : Nat :=
  if a.val / 2 ^ 120 = 0xff then a.val / 2 ^ 112 % 16
  else if isIPv4 a then
    if a.val % 2 ^ 32 / 2 ^ 24 = 127 ∨ a.val % 2 ^ 32 / 2 ^ 16 = 0xa9fe then 2 else 14
  else if a.val = 1 then 2
  else if a.val / 2 ^ 118 = 0x3fa then 2
  else if a.val / 2 ^ 118 = 0x3fb then 5
  else 14

/-- The number of leading bits on which two addresses agree. -/
def leadingEq (a b : Addr) : Nat := go 128
where
  /-- The agreement length, searched from `n` bits downward. -/
  go : Nat → Nat
    | 0 => 0
    | n + 1 =>
      if a.val / 2 ^ (128 - (n + 1)) = b.val / 2 ^ (128 - (n + 1)) then n + 1 else go n

/-- `CommonPrefixLen(S, D)` (§2.2 with erratum 6971) for a source whose prefix is `p` bits
long: the leading bits on which the addresses agree, up to `p`. -/
def commonPrefixLen (p : Fin 129) (s d : Addr) : Nat := min (leadingEq s d) p.val

/-- A destination with the facts §6 reads about it. -/
structure Cand where
  /-- The destination address `D`. -/
  dst : Addr
  /-- `Source(D)`; `none` when it is undefined. -/
  src : Option Addr
  /-- The length in bits of `Source(D)`'s prefix (§2.2): the source address without its
  interface identifier. Erratum 6971: 64 for most IPv6 addresses, up to 128 for IPv4-mapped
  ones. -/
  srcPrefix : Fin 129
  /-- `D` is known to be unreachable (rule 1). -/
  unreachable : Bool := false
  /-- `Source(D)` is deprecated (rule 3). -/
  srcDeprecated : Bool := false
  /-- `Source(D)` is a home address (rule 4). -/
  srcHome : Bool := false
  /-- `Source(D)` is a care-of address (rule 4). -/
  srcCareOf : Bool := false
  /-- `D` is reached through an encapsulating transition mechanism (rule 7). -/
  encapsulated : Bool := false
deriving DecidableEq, Repr

/-- Rules 6, 7 and 8. -/
def rules678 (da db : Cand) : Ordering :=
  if precedence da.dst > precedence db.dst then .lt
  else if precedence da.dst < precedence db.dst then .gt
  else if db.encapsulated && !da.encapsulated then .lt
  else if da.encapsulated && !db.encapsulated then .gt
  else if scope da.dst < scope db.dst then .lt
  else if scope da.dst > scope db.dst then .gt
  else .eq

/-- Rules 1 through 9 of §6 for `da` before `db` in the original list: `.lt` prefers `da`,
`.gt` prefers `db`, `.eq` leaves the pair to rule 10. When either source is undefined (rule 1
then found both destinations unusable), the rules that read a source (2-5 and 9) do not
apply. -/
def rules (da db : Cand) : Ordering :=
  let ua := da.unreachable || da.src.isNone
  let ub := db.unreachable || db.src.isNone
  if ub && !ua then .lt
  else if ua && !ub then .gt
  else
    match da.src, db.src with
    | some sa, some sb =>
      let ma := scope da.dst == scope sa
      let mb := scope db.dst == scope sb
      if ma && !mb then .lt
      else if mb && !ma then .gt
      else if db.srcDeprecated && !da.srcDeprecated then .lt
      else if da.srcDeprecated && !db.srcDeprecated then .gt
      else if (da.srcHome && da.srcCareOf) && !(db.srcHome && db.srcCareOf) then .lt
      else if (db.srcHome && db.srcCareOf) && !(da.srcHome && da.srcCareOf) then .gt
      else if (da.srcHome && !da.srcCareOf) && (db.srcCareOf && !db.srcHome) then .lt
      else if (da.srcCareOf && !da.srcHome) && (db.srcHome && !db.srcCareOf) then .gt
      else
        let la := label sa == label da.dst
        let lb := label sb == label db.dst
        if la && !lb then .lt
        else if lb && !la then .gt
        else
          match rules678 da db with
          | .eq =>
            if isIPv4 da.dst == isIPv4 db.dst then
              compare (commonPrefixLen db.srcPrefix sb db.dst)
                (commonPrefixLen da.srcPrefix sa da.dst)
            else .eq
          | o => o
    | _, _ => rules678 da db

/-- Insert a later candidate `c` before the first earlier candidate that `rules` ranks below it,
and after all the earlier candidates otherwise (rule 10 keeps the original order of a tie). -/
def insertDest (c : Cand) : List Cand → List Cand
  | [] => [c]
  | d :: ds => if rules d c = .gt then c :: d :: ds else d :: insertDest c ds

/-- §6 as a sort: one operational reading of it, an insertion sort by `rules`. §6 specifies a
pair-wise comparison, and §1 says its rules "define a partial ordering"; the comparison is not
transitive on every input. Rule 4 ranks a source that is just a home address above one that is
just a care-of address, but ties either with a source that is neither, and rule 9 applies only
within an address family. When the pair-wise results form a cycle, no order satisfies all of them
and the RFC determines none; `sortDest` returns the order its insertions produce, which is this
development's choice (`rule4_cycle` in the examples). When `rules` ranks the list by a key, the
result is sorted by that key, each key's candidates in their original order (`sortDest_sorted`,
`sortDest_stable`). -/
def sortDest (cs : List Cand) : List Cand := cs.foldl (fun acc c => insertDest c acc) []

/-- `insertDest` adds `c` to the list, in some position. -/
theorem insertDest_perm (c : Cand) : ∀ l, (insertDest c l).Perm (c :: l)
  | [] => List.Perm.refl _
  | d :: ds => by
    unfold insertDest
    split
    · exact List.Perm.refl _
    · exact ((insertDest_perm c ds).cons d).trans (List.Perm.swap c d ds)

theorem foldl_insertDest_perm :
    ∀ (cs acc : List Cand), (cs.foldl (fun acc c => insertDest c acc) acc).Perm (acc ++ cs)
  | [], acc => by simp
  | c :: cs, acc =>
    (foldl_insertDest_perm cs (insertDest c acc)).trans
      (((insertDest_perm c acc).append_right cs).trans List.perm_middle.symm)

/-- `sortDest` returns a permutation of its input: no destination is lost or repeated. -/
theorem sortDest_perm (cs : List Cand) : (sortDest cs).Perm cs := by
  simpa [sortDest] using foldl_insertDest_perm cs []

/-! ### Inputs that `rules` ranks

`rules` ranks a list by `key : Cand → Nat` when it compares every candidate with each later one
by `key`: `rules a b = compare (key a) (key b)`, so a lower key is preferred and an equal key is
a tie. The pair-wise results then form no cycle, and `sortDest` returns the list sorted by `key`,
each key's candidates in their original order. -/

section Ranked

variable (key : Cand → Nat)

theorem insertDest_sorted (c : Cand) : ∀ l : List Cand,
    l.Pairwise (fun a b => key a ≤ key b) → (∀ d ∈ l, rules d c = compare (key d) (key c)) →
      (insertDest c l).Pairwise (fun a b => key a ≤ key b)
  | [], _, _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | d :: ds, hs, hc => by
    rw [List.pairwise_cons] at hs
    have hd := hc d List.mem_cons_self
    unfold insertDest
    split
    · rename_i h
      have hcd : key c < key d := Nat.compare_eq_gt.mp (hd.symm.trans h)
      refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons hs.1 hs.2)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_of_lt hcd
      · exact Nat.le_trans (Nat.le_of_lt hcd) (hs.1 x hx)
    · rename_i h
      have hdc : key d ≤ key c :=
        Nat.not_lt.mp fun hlt => h (hd.trans (Nat.compare_eq_gt.mpr hlt))
      refine List.Pairwise.cons (fun x hx => ?_)
        (insertDest_sorted c ds hs.2 fun e he => hc e (List.mem_cons_of_mem _ he))
      rcases List.mem_cons.mp ((insertDest_perm c ds).mem_iff.mp hx) with rfl | hx
      · exact hdc
      · exact hs.1 x hx

theorem filter_key_eq_nil (k : Nat) : ∀ l : List Cand, (∀ x ∈ l, k < key x) →
    l.filter (fun x => key x == k) = []
  | [], _ => rfl
  | x :: xs, h => by
    have hx : ¬ (key x == k) = true := by
      have := h x List.mem_cons_self
      simp only [beq_iff_eq]
      omega_nc
    rw [List.filter_cons_of_neg (p := fun x => key x == k) hx]
    exact filter_key_eq_nil k xs fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem insertDest_filter (c : Cand) (k : Nat) : ∀ l : List Cand,
    l.Pairwise (fun a b => key a ≤ key b) → (∀ d ∈ l, rules d c = compare (key d) (key c)) →
      (insertDest c l).filter (fun x => key x == k) =
        l.filter (fun x => key x == k) ++ [c].filter (fun x => key x == k)
  | [], _, _ => rfl
  | d :: ds, hs, hc => by
    rw [List.pairwise_cons] at hs
    have hd := hc d List.mem_cons_self
    unfold insertDest
    split
    · rename_i h
      have hcd : key c < key d := Nat.compare_eq_gt.mp (hd.symm.trans h)
      by_cases hk : (key c == k) = true
      · have hkc : key c = k := by simpa using hk
        have hnil := filter_key_eq_nil key k (d :: ds) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega_nc
          · have := hs.1 x hx
            omega_nc
        rw [List.filter_cons_of_pos (p := fun x => key x == k) hk, hnil,
          List.filter_cons_of_pos (p := fun x => key x == k) hk]
        rfl
      · rw [List.filter_cons_of_neg (p := fun x => key x == k) hk,
          List.filter_cons_of_neg (p := fun x => key x == k) hk, List.filter_nil, List.append_nil]
    · have ih := insertDest_filter c k ds hs.2 fun e he => hc e (List.mem_cons_of_mem _ he)
      by_cases hk : (key d == k) = true
      · rw [List.filter_cons_of_pos (p := fun x => key x == k) hk,
          List.filter_cons_of_pos (p := fun x => key x == k) hk, ih]
        rfl
      · rw [List.filter_cons_of_neg (p := fun x => key x == k) hk,
          List.filter_cons_of_neg (p := fun x => key x == k) hk, ih]

theorem foldl_insertDest_ranked : ∀ (cs acc : List Cand),
    acc.Pairwise (fun a b => key a ≤ key b) →
    (∀ d ∈ acc, ∀ c ∈ cs, rules d c = compare (key d) (key c)) →
    cs.Pairwise (fun a b => rules a b = compare (key a) (key b)) →
      (cs.foldl (fun acc c => insertDest c acc) acc).Pairwise (fun a b => key a ≤ key b) ∧
        ∀ k, (cs.foldl (fun acc c => insertDest c acc) acc).filter (fun x => key x == k) =
          acc.filter (fun x => key x == k) ++ cs.filter (fun x => key x == k)
  | [], acc, hs, _, _ => ⟨hs, fun _ => (List.append_nil _).symm⟩
  | c :: cs, acc, hs, hx, hp => by
    rw [List.pairwise_cons] at hp
    have hc : ∀ d ∈ acc, rules d c = compare (key d) (key c) :=
      fun d hd => hx d hd c List.mem_cons_self
    have ih := foldl_insertDest_ranked cs (insertDest c acc) (insertDest_sorted key c acc hs hc)
      (fun d hd e he => by
        rcases List.mem_cons.mp ((insertDest_perm c acc).mem_iff.mp hd) with rfl | hd
        · exact hp.1 e he
        · exact hx d hd e (List.mem_cons_of_mem _ he))
      hp.2
    refine ⟨ih.1, fun k => ?_⟩
    rw [List.foldl_cons, ih.2 k, insertDest_filter key c k acc hs hc, List.append_assoc,
      ← List.filter_append]
    rfl

/-- When `rules` ranks `cs` by `key`, `sortDest` sorts `cs` by `key`. -/
theorem sortDest_sorted (cs : List Cand)
    (h : cs.Pairwise (fun a b => rules a b = compare (key a) (key b))) :
    (sortDest cs).Pairwise (fun a b => key a ≤ key b) :=
  (foldl_insertDest_ranked key cs [] List.Pairwise.nil (fun _ h => nomatch h) h).1

/-- Rule 10 when `rules` ranks `cs` by `key`: `sortDest` keeps the candidates of each key in
their original order. -/
theorem sortDest_stable (cs : List Cand)
    (h : cs.Pairwise (fun a b => rules a b = compare (key a) (key b))) (k : Nat) :
    (sortDest cs).filter (fun x => key x == k) = cs.filter (fun x => key x == k) :=
  (foldl_insertDest_ranked key cs [] List.Pairwise.nil (fun _ h => nomatch h) h).2 k

/-- Pair-wise results that form a cycle admit no ranking: when `rules` ties `c` with `n` and `n`
with `h` but prefers `h` to `c`, no key ranks `[c, n, h]`. -/
theorem unranked_of_cycle {c n h : Cand} (hcn : rules c n = .eq) (hnh : rules n h = .eq)
    (hch : rules c h = .gt) :
    ¬ [c, n, h].Pairwise (fun a b => rules a b = compare (key a) (key b)) := by
  intro hp
  rw [List.pairwise_cons, List.pairwise_cons] at hp
  have e1 := Nat.compare_eq_eq.mp ((hp.1 n List.mem_cons_self).symm.trans hcn)
  have e2 := Nat.compare_eq_eq.mp ((hp.2.1 h List.mem_cons_self).symm.trans hnh)
  have e3 :=
    Nat.compare_eq_gt.mp ((hp.1 h (List.mem_cons_of_mem _ List.mem_cons_self)).symm.trans hch)
  omega_nc

end Ranked

end Rfc6724.AddrSel

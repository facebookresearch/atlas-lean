/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Bytes

/-!
# Domain names on the wire (RFC 1035 §2.3.4, §3.1, §4.1.4)

A name is a sequence of labels, each a length octet and that many octets, ended by the root's
zero octet (§3.1). Labels are 63 octets or less and names 255 octets or less (§2.3.4). A length
octet whose top two bits are `11` starts a pointer: with the next octet it gives the 14-bit
offset of "a prior occurance of the same name" (§4.1.4). The bit patterns `10` and `01` are
reserved.

`decodeName` reads "prior" as: below the offset where the current run of labels began. It is a
backward-offset decoder: it does not check that the target starts an earlier occurrence of a name,
so it is weaker than the RFC's "prior occurrence of the same name". The first
run starts at the name itself and each pointer starts a new run at its target, so targets strictly
decrease and decoding terminates. A pointer to the name's own offset, to a later offset, or into
the current run is rejected.
-/

namespace DnsWire

/-- A label's octets. -/
abbrev Label := Bytes

/-- A domain name as its labels, leftmost first; `[]` is the root. -/
abbrev Name := List Label

/-- The octets of the labels with their length octets. -/
def labelsLen (n : Name) : Nat := (n.map fun l => l.length + 1).sum

/-- Octets of the uncompressed encoding: the labels with their length octets, then the root's
zero octet (RFC 1035 §3.1). -/
def wireLen (n : Name) : Nat := labelsLen n + 1

/-- RFC 1035 §2.3.4: 63 octets or less; §3.1: only the root label is empty. -/
def LabelOk (l : Label) : Prop := 0 < l.length ∧ l.length ≤ 63

/-- RFC 1035 §2.3.4 and §3.1: every label valid, and 255 octets or less in all. -/
def NameOk (n : Name) : Prop := (∀ l ∈ n, LabelOk l) ∧ wireLen n ≤ 255

instance instDecidableLabelOk (l : Label) : Decidable (LabelOk l) := inferInstanceAs (Decidable (_ ∧ _))
instance instDecidableNameOk (n : Name) : Decidable (NameOk n) := inferInstanceAs (Decidable (_ ∧ _))

/-- Labels with their length octets, without the root octet. -/
def encodeLabels : Name → Bytes
  | [] => []
  | l :: n => UInt8.ofNat l.length :: (l ++ encodeLabels n)

theorem encodeLabels_eq_flatten : ∀ n : Name,
    encodeLabels n = (n.map fun l => UInt8.ofNat l.length :: l).flatten
  | [] => rfl
  | l :: n => by simp [encodeLabels, encodeLabels_eq_flatten n]

/-- The executable form of `encodeLabels`: one concatenation, no recursion per label. -/
def encodeLabelsImpl (n : Name) : Bytes := (n.map fun l => UInt8.ofNat l.length :: l).flatten

@[csimp] theorem encodeLabels_eq_encodeLabelsImpl : @encodeLabels = @encodeLabelsImpl := by
  funext n
  exact encodeLabels_eq_flatten n

/-- The uncompressed encoding (RFC 1035 §3.1). -/
def encodeName (n : Name) : Bytes := encodeLabels n ++ [0]

/-- A compression pointer to an offset below 2^14 (RFC 1035 §4.1.4). -/
def pointer (t : Nat) : Bytes := [UInt8.ofNat (192 + t / 256), UInt8.ofNat t]

/-- The decoding loop. Pointers must target an offset below `bound`, which starts at the name's
own offset and becomes each pointer's target. `wire` counts the octets of the labels read so far,
`acc` holds them in reverse, and `stop` is the offset after the first pointer. -/
def decodeGo (msg : Bytes) : Nat → Nat → Nat → Nat → List Label → Option Nat → Option (Name × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, pos, bound, wire, acc, stop =>
    match msg[pos]? with
    | none => none
    | some b =>
      if b.toNat = 0 then some (acc.reverse, stop.getD (pos + 1))
      else if b.toNat < 64 then
        if pos + 1 + b.toNat ≤ msg.length ∧ wire + 1 + b.toNat ≤ 254 then
          decodeGo msg fuel (pos + 1 + b.toNat) bound (wire + 1 + b.toNat)
            (((msg.drop (pos + 1)).take b.toNat) :: acc) stop
        else none
      else if 192 ≤ b.toNat then
        match msg[pos + 1]? with
        | none => none
        | some b2 =>
          if (b.toNat - 192) * 256 + b2.toNat < bound then
            decodeGo msg fuel ((b.toNat - 192) * 256 + b2.toNat)
              ((b.toNat - 192) * 256 + b2.toNat) wire acc (some (stop.getD (pos + 2)))
          else none
      else none

/-- The name at offset `start`, and the offset just after its encoding there (where a question's
QTYPE or a record's TYPE begins). The fuel is never the limit (`decodeGo_fuel`). -/
def decodeName (msg : Bytes) (start : Nat) : Option (Name × Nat) :=
  decodeGo msg (msg.length + 129) start start 0 [] none

/-- `decodeGo` over an array: reading an octet or the message length takes constant time and
reading a label takes its length, where a list takes time proportional to the offset. -/
def decodeGoArr (msg : Array UInt8) :
    Nat → Nat → Nat → Nat → List Label → Option Nat → Option (Name × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, pos, bound, wire, acc, stop =>
    match msg[pos]? with
    | none => none
    | some b =>
      if b.toNat = 0 then some (acc.reverse, stop.getD (pos + 1))
      else if b.toNat < 64 then
        if pos + 1 + b.toNat ≤ msg.size ∧ wire + 1 + b.toNat ≤ 254 then
          decodeGoArr msg fuel (pos + 1 + b.toNat) bound (wire + 1 + b.toNat)
            ((msg.extract (pos + 1) (pos + 1 + b.toNat)).toList :: acc) stop
        else none
      else if 192 ≤ b.toNat then
        match msg[pos + 1]? with
        | none => none
        | some b2 =>
          if (b.toNat - 192) * 256 + b2.toNat < bound then
            decodeGoArr msg fuel ((b.toNat - 192) * 256 + b2.toNat)
              ((b.toNat - 192) * 256 + b2.toNat) wire acc (some (stop.getD (pos + 2)))
          else none
      else none

theorem decodeGoArr_eq (msg : Bytes) : ∀ (fuel pos bound wire : Nat) (acc : List Label)
    (stop : Option Nat),
    decodeGoArr msg.toArray fuel pos bound wire acc stop = decodeGo msg fuel pos bound wire acc stop
  | 0, _, _, _, _, _ => by simp [decodeGoArr, decodeGo]
  | fuel + 1, pos, bound, wire, acc, stop => by
    have hext : ∀ n, (msg.toArray.extract (pos + 1) (pos + 1 + n)).toList =
        (msg.drop (pos + 1)).take n := by
      intro n; simp [List.extract]
    simp only [decodeGoArr, decodeGo, List.getElem?_toArray, List.size_toArray, hext,
      decodeGoArr_eq msg fuel]

/-- The executable form of `decodeName`: the message becomes an array once, and the loop then
takes time linear in the message (`decodeName_eq_decodeNameImpl`). -/
def decodeNameImpl (msg : Bytes) (start : Nat) : Option (Name × Nat) :=
  decodeGoArr msg.toArray (msg.length + 129) start start 0 [] none

@[csimp] theorem decodeName_eq_decodeNameImpl : @decodeName = @decodeNameImpl := by
  funext msg start
  simp [decodeName, decodeNameImpl, decodeGoArr_eq]

/-! ## Lengths -/

theorem labelsLen_nil : labelsLen [] = 0 := rfl

theorem labelsLen_cons (l : Label) (n : Name) :
    labelsLen (l :: n) = l.length + 1 + labelsLen n := by
  simp [labelsLen]

theorem labelsLen_append (a b : Name) : labelsLen (a ++ b) = labelsLen a + labelsLen b := by
  simp [labelsLen]

theorem labelsLen_reverse (n : Name) : labelsLen n.reverse = labelsLen n := by
  simp [labelsLen, List.map_reverse, List.sum_reverse]

theorem length_encodeLabels (n : Name) : (encodeLabels n).length = labelsLen n := by
  induction n with
  | nil => rfl
  | cons l n ih => simp [encodeLabels, labelsLen_cons, ih]; omega

theorem length_encodeName (n : Name) : (encodeName n).length = wireLen n := by
  simp [encodeName, wireLen, length_encodeLabels]

theorem two_mul_length_le (n : Name) (h : ∀ l ∈ n, LabelOk l) : 2 * n.length ≤ labelsLen n := by
  induction n with
  | nil => simp [labelsLen]
  | cons l n ih =>
    have hl := (h l (List.mem_cons_self ..)).1
    have := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp [labelsLen_cons]; omega

theorem NameOk.length_le {n : Name} (h : NameOk n) : n.length ≤ 127 := by
  have := two_mul_length_le n h.1; have := h.2; unfold wireLen at *; omega

/-! ## One step of the loop -/

theorem decodeGo_end {msg : Bytes} {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} (h : msg[pos]? = some 0) :
    decodeGo msg (fuel + 1) pos bound wire acc stop = some (acc.reverse, stop.getD (pos + 1)) := by
  simp [decodeGo, h]

theorem decodeGo_label {msg : Bytes} {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} {b : UInt8} (hb : msg[pos]? = some b) (h0 : b.toNat ≠ 0)
    (h64 : b.toNat < 64) (hlen : pos + 1 + b.toNat ≤ msg.length) (hw : wire + 1 + b.toNat ≤ 254) :
    decodeGo msg (fuel + 1) pos bound wire acc stop =
      decodeGo msg fuel (pos + 1 + b.toNat) bound (wire + 1 + b.toNat)
        (((msg.drop (pos + 1)).take b.toNat) :: acc) stop := by
  simp [decodeGo, hb, h0, h64, hlen, hw]

theorem decodeGo_pointer {msg : Bytes} {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} {b b2 : UInt8} (hb : msg[pos]? = some b) (h192 : 192 ≤ b.toNat)
    (hb2 : msg[pos + 1]? = some b2) (ht : (b.toNat - 192) * 256 + b2.toNat < bound) :
    decodeGo msg (fuel + 1) pos bound wire acc stop =
      decodeGo msg fuel ((b.toNat - 192) * 256 + b2.toNat) ((b.toNat - 192) * 256 + b2.toNat)
        wire acc (some (stop.getD (pos + 2))) := by
  have h0 : b.toNat ≠ 0 := by omega
  have h64 : ¬ b.toNat < 64 := by omega
  simp [decodeGo, hb, h0, h64, h192, hb2, ht]

theorem decodeGo_pointer_bad {msg : Bytes} {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} {b b2 : UInt8} (hb : msg[pos]? = some b) (h192 : 192 ≤ b.toNat)
    (hb2 : msg[pos + 1]? = some b2) (ht : ¬ (b.toNat - 192) * 256 + b2.toNat < bound) :
    decodeGo msg (fuel + 1) pos bound wire acc stop = none := by
  have h0 : b.toNat ≠ 0 := by omega
  have h64 : ¬ b.toNat < 64 := by omega
  simp [decodeGo, hb, h0, h64, h192, hb2, ht]

theorem decodeGo_reserved {msg : Bytes} {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} {b : UInt8} (hb : msg[pos]? = some b) (h1 : 64 ≤ b.toNat)
    (h2 : b.toNat < 192) : decodeGo msg (fuel + 1) pos bound wire acc stop = none := by
  have h0 : ¬ b.toNat = 0 := by omega
  have h64 : ¬ b.toNat < 64 := by omega
  have h192 : ¬ 192 ≤ b.toNat := by omega
  simp [decodeGo, hb, h0, h64, h192]

/-! ## Soundness: decoded names satisfy the limits -/

theorem decodeGo_nameOk {msg : Bytes} : ∀ {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} {n : Name} {e : Nat},
    (∀ l ∈ acc, LabelOk l) → labelsLen acc = wire → wire ≤ 254 →
    decodeGo msg fuel pos bound wire acc stop = some (n, e) → NameOk n := by
  intro fuel
  induction fuel with
  | zero => intro pos bound wire acc stop n e _ _ _ h; simp [decodeGo] at h
  | succ fuel ih =>
    intro pos bound wire acc stop n e hacc hw hle h
    unfold decodeGo at h
    split at h
    · simp at h
    · rename_i b _
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun l hl => hacc l (List.mem_reverse.mp hl), ?_⟩
        unfold wireLen; rw [labelsLen_reverse]; omega
      · split at h
        · split at h
          · rename_i hc
            refine ih ?_ ?_ ?_ h
            · intro l hl
              rcases List.mem_cons.mp hl with rfl | hl
              · constructor <;> simp <;> omega
              · exact hacc l hl
            · simp [labelsLen_cons]; omega
            · omega
          · simp at h
        · split at h
          · split at h
            · simp at h
            · split at h
              · exact ih hacc hw hle h
              · simp at h
          · simp at h

theorem decodeName_nameOk {msg : Bytes} {s : Nat} {n : Name} {e : Nat}
    (h : decodeName msg s = some (n, e)) : NameOk n := by
  unfold decodeName at h
  exact decodeGo_nameOk (by simp) labelsLen_nil (by omega) h

/-! ## Completeness: uncompressed and compressed encodings decode -/

theorem decodeGo_labels (msg : Bytes) : ∀ (n : Name) (pos fuel bound wire : Nat)
    (acc : List Label) (stop : Option Nat) (rest : Bytes),
    msg.drop pos = encodeLabels n ++ rest → (∀ l ∈ n, LabelOk l) → wire + labelsLen n ≤ 254 →
    decodeGo msg (fuel + n.length) pos bound wire acc stop =
      decodeGo msg fuel (pos + labelsLen n) bound (wire + labelsLen n) (n.reverse ++ acc) stop
  | [], pos, fuel, bound, wire, acc, stop, rest, _, _, _ => by simp [labelsLen]
  | l :: n, pos, fuel, bound, wire, acc, stop, rest, hd, hn, hw => by
    have hl : LabelOk l := hn l (List.mem_cons_self ..)
    have hn' : ∀ l' ∈ n, LabelOk l' := fun l' h => hn l' (List.mem_cons_of_mem _ h)
    have hlt : (UInt8.ofNat l.length).toNat = l.length := by
      simp only [UInt8.toNat_ofNat']; have := hl.2; omega
    have hlen : (msg.drop pos).length = msg.length - pos := List.length_drop ..
    rw [hd] at hlen
    simp only [encodeLabels, List.cons_append, List.length_cons, List.length_append,
      length_encodeLabels] at hlen
    have hb : msg[pos]? = some (UInt8.ofNat l.length) := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop, encodeLabels] using this
    have hd1 : msg.drop (pos + 1) = l ++ (encodeLabels n ++ rest) := by
      rw [← List.drop_drop, hd]; simp [encodeLabels]
    have htake : (msg.drop (pos + 1)).take l.length = l := by rw [hd1]; simp
    have hd' : msg.drop (pos + 1 + l.length) = encodeLabels n ++ rest := by
      rw [← List.drop_drop, hd1]; simp
    rw [show fuel + (l :: n).length = (fuel + n.length) + 1 by simp; omega]
    rw [decodeGo_label hb (by rw [hlt]; exact Nat.ne_of_gt hl.1) (by rw [hlt]; have := hl.2; omega)
      (by rw [hlt]; omega) (by rw [hlt]; simp [labelsLen_cons] at hw; omega)]
    rw [hlt, htake]
    rw [decodeGo_labels msg n (pos + 1 + l.length) fuel bound (wire + 1 + l.length) (l :: acc) stop
      rest hd' hn' (by simp [labelsLen_cons] at hw; omega)]
    rw [show pos + 1 + l.length + labelsLen n = pos + labelsLen (l :: n) by
        simp [labelsLen_cons]; omega,
      show wire + 1 + l.length + labelsLen n = wire + labelsLen (l :: n) by
        simp [labelsLen_cons]; omega]
    simp

/-- RFC 1035 §3.1: the uncompressed encoding of a valid name decodes to that name and ends right
after its root octet. -/
theorem decodeName_encodeName (msg : Bytes) (s : Nat) (n : Name) (rest : Bytes)
    (h : msg.drop s = encodeName n ++ rest) (hn : NameOk n) :
    decodeName msg s = some (n, s + wireLen n) := by
  have hk := hn.length_le
  have hw := hn.2
  unfold wireLen at hw
  have hlen : (msg.drop s).length = msg.length - s := List.length_drop ..
  rw [h] at hlen
  simp only [encodeName, List.length_append, length_encodeLabels, List.length_cons,
    List.length_nil] at hlen
  unfold decodeName
  rw [show msg.length + 129 = (msg.length + 129 - n.length - 1 + 1) + n.length by omega]
  rw [decodeGo_labels msg n s _ s 0 [] none ([0] ++ rest)
    (by rw [h]; simp [encodeName]) hn.1 (by omega)]
  have h0 : msg[s + labelsLen n]? = some 0 := by
    have := congrArg (·[labelsLen n]?) h
    simp [List.getElem?_drop, encodeName, length_encodeLabels] at this
    simpa using this
  rw [decodeGo_end h0]
  simp [wireLen]
  omega

/-- Accumulators do not change what the loop reads: a run that succeeds from one accumulator
state succeeds from any other whose label octets still fit. -/
theorem decodeGo_frame {msg : Bytes} : ∀ {fuel pos bound w0 : Nat} {a0 : List Label}
    {s0 : Option Nat} {n : Name} {e : Nat}, w0 ≤ 254 →
    decodeGo msg fuel pos bound w0 a0 s0 = some (n, e) →
    ∃ m e0, n = a0.reverse ++ m ∧ e = s0.getD e0 ∧ w0 + labelsLen m ≤ 254 ∧
      ∀ w (a : List Label) (s : Option Nat), w + labelsLen m ≤ 254 →
        decodeGo msg fuel pos bound w a s = some (a.reverse ++ m, s.getD e0) := by
  intro fuel
  induction fuel with
  | zero => intro pos bound w0 a0 s0 n e _ h; simp [decodeGo] at h
  | succ fuel ih =>
    intro pos bound w0 a0 s0 n e hw0 h
    cases hb : msg[pos]? with
    | none => simp [decodeGo, hb] at h
    | some b =>
      by_cases h0 : b.toNat = 0
      · simp [decodeGo, hb, h0] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], pos + 1, by simp, rfl, by simp [labelsLen]; omega, ?_⟩
        intro w a s _
        simp [decodeGo, hb, h0]
      · by_cases h64 : b.toNat < 64
        · by_cases hc : pos + 1 + b.toNat ≤ msg.length ∧ w0 + 1 + b.toNat ≤ 254
          · rw [decodeGo_label hb h0 h64 hc.1 hc.2] at h
            obtain ⟨m, e0, hn, he, hm, hall⟩ := ih (by omega) h
            have hlen : ((msg.drop (pos + 1)).take b.toNat).length = b.toNat := by simp; omega
            refine ⟨((msg.drop (pos + 1)).take b.toNat) :: m, e0, by simp [hn], he, ?_, ?_⟩
            · simp only [labelsLen_cons, hlen]; omega
            · intro w a s hw
              simp only [labelsLen_cons, hlen] at hw
              rw [decodeGo_label hb h0 h64 hc.1 (by omega), hall (w + 1 + b.toNat) _ s (by omega)]
              simp
          · exfalso
            have : decodeGo msg (fuel + 1) pos bound w0 a0 s0 = none := by
              simp only [decodeGo, hb]; rw [ite_eq_right h0, ite_eq_left h64, ite_eq_right hc]
            rw [this] at h; cases h
        · by_cases h192 : 192 ≤ b.toNat
          · cases hb2 : msg[pos + 1]? with
            | none => simp [decodeGo, hb, h0, h64, h192, hb2] at h
            | some b2 =>
              by_cases ht : (b.toNat - 192) * 256 + b2.toNat < bound
              · rw [decodeGo_pointer hb h192 hb2 ht] at h
                obtain ⟨m, e0, hn, he, hm, hall⟩ := ih hw0 h
                refine ⟨m, pos + 2, hn, ?_, hm, ?_⟩
                · rw [he]; cases s0 <;> simp
                · intro w a s hw
                  rw [decodeGo_pointer hb h192 hb2 ht, hall w a _ hw]
                  cases s <;> simp
              · simp [decodeGo, hb, h0, h64, h192, hb2, ht] at h
          · simp [decodeGo, hb, h0, h64, h192] at h

/-- Fuel is never the limit: a run that succeeds with some fuel succeeds with the same result
given `(254 - wire) / 2 + bound + 1`, because each label adds at least two octets and each
pointer lowers `bound`. -/
theorem decodeGo_fuel {msg : Bytes} : ∀ {fuel pos bound wire : Nat} {acc : List Label}
    {stop : Option Nat} {r : Name × Nat}, wire ≤ 254 →
    decodeGo msg fuel pos bound wire acc stop = some r →
    ∀ fuel', (254 - wire) / 2 + bound + 1 ≤ fuel' →
      decodeGo msg fuel' pos bound wire acc stop = some r := by
  intro fuel
  induction fuel with
  | zero => intro pos bound wire acc stop r _ h; simp [decodeGo] at h
  | succ fuel ih =>
    intro pos bound wire acc stop r hw h fuel' hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    cases hb : msg[pos]? with
    | none => simp [decodeGo, hb] at h
    | some b =>
      by_cases h0 : b.toNat = 0
      · simp only [decodeGo, hb] at h ⊢; rw [ite_eq_left h0] at h ⊢; exact h
      · by_cases h64 : b.toNat < 64
        · by_cases hc : pos + 1 + b.toNat ≤ msg.length ∧ wire + 1 + b.toNat ≤ 254
          · rw [decodeGo_label hb h0 h64 hc.1 hc.2] at h
            rw [decodeGo_label hb h0 h64 hc.1 hc.2]
            exact ih (by omega) h f' (by omega)
          · exfalso
            have : decodeGo msg (fuel + 1) pos bound wire acc stop = none := by
              simp only [decodeGo, hb]; rw [ite_eq_right h0, ite_eq_left h64, ite_eq_right hc]
            rw [this] at h; cases h
        · by_cases h192 : 192 ≤ b.toNat
          · cases hb2 : msg[pos + 1]? with
            | none => simp [decodeGo, hb, h0, h64, h192, hb2] at h
            | some b2 =>
              by_cases ht : (b.toNat - 192) * 256 + b2.toNat < bound
              · rw [decodeGo_pointer hb h192 hb2 ht] at h
                rw [decodeGo_pointer hb h192 hb2 ht]
                exact ih hw h f' (by omega)
              · simp [decodeGo, hb, h0, h64, h192, hb2, ht] at h
          · simp [decodeGo, hb, h0, h64, h192] at h

/-- The fixed fuel of `decodeName` loses nothing. -/
theorem decodeName_of_decodeGo {msg : Bytes} {s fuel : Nat} {r : Name × Nat}
    (hs : s ≤ msg.length) (h : decodeGo msg fuel s s 0 [] none = some r) :
    decodeName msg s = some r :=
  decodeGo_fuel (by omega) h _ (by omega)

/-- RFC 1035 §4.1.4: labels followed by a pointer to a prior occurrence of a name decode to those
labels followed by that name, and the encoding at `s` ends after the pointer. -/
theorem decodeName_pointer (msg : Bytes) (s t : Nat) (n1 n2 : Name) (e2 : Nat) (rest : Bytes)
    (h : msg.drop s = encodeLabels n1 ++ pointer t ++ rest) (hts : t < s) (ht : t < 16384)
    (hn1 : ∀ l ∈ n1, LabelOk l) (hw : wireLen (n1 ++ n2) ≤ 255)
    (h2 : decodeName msg t = some (n2, e2)) :
    decodeName msg s = some (n1 ++ n2, s + labelsLen n1 + 2) := by
  have hk := two_mul_length_le n1 hn1
  unfold wireLen at hw; rw [labelsLen_append] at hw
  have hlen : (msg.drop s).length = msg.length - s := List.length_drop ..
  rw [h] at hlen
  simp only [List.length_append, length_encodeLabels, pointer, List.length_cons,
    List.length_nil] at hlen
  unfold decodeName
  rw [show msg.length + 129 = (msg.length + 129 - n1.length - 1 + 1) + n1.length by omega]
  rw [decodeGo_labels msg n1 s _ s 0 [] none (pointer t ++ rest) (by rw [h]; simp) hn1
    (by omega)]
  have hd : msg.drop (s + labelsLen n1) = pointer t ++ rest := by
    rw [← List.drop_drop, h]; simp [length_encodeLabels]
  have hb : msg[s + labelsLen n1]? = some (UInt8.ofNat (192 + t / 256)) := by
    have := congrArg (·[0]?) hd; simpa [List.getElem?_drop, pointer] using this
  have hb2 : msg[s + labelsLen n1 + 1]? = some (UInt8.ofNat t) := by
    have := congrArg (·[1]?) hd; simpa [List.getElem?_drop, pointer] using this
  have hv : (UInt8.ofNat (192 + t / 256)).toNat = 192 + t / 256 := by
    simp only [UInt8.toNat_ofNat']; omega
  have hv2 : (UInt8.ofNat t).toNat = t % 256 := by simp [UInt8.toNat_ofNat']
  have htv : ((UInt8.ofNat (192 + t / 256)).toNat - 192) * 256 + (UInt8.ofNat t).toNat = t := by
    rw [hv, hv2]; omega
  rw [decodeGo_pointer hb (by rw [hv]; omega) hb2 (by rw [htv]; omega), htv]
  unfold decodeName at h2
  obtain ⟨m, e0, hm, -, -, hall⟩ := decodeGo_frame (by omega) h2
  simp only [List.reverse_nil, List.nil_append] at hm
  subst hm
  have := hall (labelsLen n1) n1.reverse (some (s + labelsLen n1 + 2)) (by omega)
  have := decodeGo_fuel (by omega) this (msg.length + 129 - n1.length - 1) (by omega)
  simpa using this

/-- RFC 1035 §4.1.4: a pointer to the name's own offset or a later one is not a pointer to a prior
occurrence; it is rejected, so compression loops cannot form. -/
theorem decodeName_not_prior (msg : Bytes) (s t : Nat) (rest : Bytes)
    (h : msg.drop s = pointer t ++ rest) (hst : s ≤ t) (ht : t < 16384) :
    decodeName msg s = none := by
  have hb : msg[s]? = some (UInt8.ofNat (192 + t / 256)) := by
    have := congrArg (·[0]?) h; simpa [List.getElem?_drop, pointer] using this
  have hb2 : msg[s + 1]? = some (UInt8.ofNat t) := by
    have := congrArg (·[1]?) h; simpa [List.getElem?_drop, pointer] using this
  have hv : (UInt8.ofNat (192 + t / 256)).toNat = 192 + t / 256 := by
    simp only [UInt8.toNat_ofNat']; omega
  have hv2 : (UInt8.ofNat t).toNat = t % 256 := by simp [UInt8.toNat_ofNat']
  unfold decodeName
  rw [show msg.length + 129 = (msg.length + 128) + 1 by omega]
  exact decodeGo_pointer_bad hb (by rw [hv]; omega) hb2 (by rw [hv, hv2]; omega)

/-- RFC 1035 §4.1.4: the length-octet patterns `01` and `10` are reserved. -/
theorem decodeName_reserved (msg : Bytes) (s : Nat) (b : UInt8) (hb : msg[s]? = some b)
    (h1 : 64 ≤ b.toNat) (h2 : b.toNat < 192) : decodeName msg s = none := by
  unfold decodeName
  rw [show msg.length + 129 = (msg.length + 128) + 1 by omega]
  exact decodeGo_reserved hb h1 h2

/-! ## Comparison and text -/

/-- RFC 1035 §2.3.3 and RFC 4343 §3: names compare without regard to ASCII case. -/
def nameEqCI (a b : Name) : Bool := decide (a.map (·.map lower) = b.map (·.map lower))

/-- Labels joined by `.` without escapes. RFC 1035 §5.1 escapes a `.` inside a label as `\.`;
without escapes this text is ambiguous (`dotted_not_injective`). -/
def dotted : Name → Bytes
  | [] => []
  | l :: n => l ++ (if n.isEmpty then [] else 46 :: dotted n)

theorem dotted_eq_intercalate : ∀ n : Name, dotted n = [46].intercalate n
  | [] => rfl
  | [l] => by simp [dotted]
  | l :: l' :: n => by
    have e : dotted (l :: l' :: n) = l ++ 46 :: dotted (l' :: n) := by simp [dotted]
    rw [e, dotted_eq_intercalate (l' :: n), List.intercalate_cons_cons]
    simp

/-- The executable form of `dotted`: the labels joined by core's tail-recursive `intercalate`. -/
def dottedImpl (n : Name) : Bytes := [46].intercalate n

@[csimp] theorem dotted_eq_dottedImpl : @dotted = @dottedImpl := by
  funext n
  exact dotted_eq_intercalate n

theorem length_dotted (n : Name) (h : n ≠ []) : (dotted n).length + 2 = wireLen n := by
  induction n with
  | nil => exact absurd rfl h
  | cons l n ih =>
    cases n with
    | nil => simp [dotted, wireLen, labelsLen]
    | cons l' n' =>
      have := ih (by simp)
      have e : dotted (l :: l' :: n') = l ++ 46 :: dotted (l' :: n') := by simp [dotted]
      rw [e]
      simp only [List.length_append, List.length_cons, wireLen, labelsLen_cons] at this ⊢
      omega

theorem dotted_not_injective : dotted [b!"a.b"] = dotted [b!"a", b!"b"] := by decide

end DnsWire

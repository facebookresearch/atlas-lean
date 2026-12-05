/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Frame

/-! # Proxygen's capsule parser against RFC 9297 §3.2-3.3 -/

set_option autoImplicit false

namespace ProxygenH3

theorem capsules_eq (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) (bs : List UInt8)
    (hb : bs ≠ []) : Spec.capsules known valid bs =
    match Spec.varint bs with
    | none => none
    | some (t, n) =>
      match Spec.varint (bs.drop n) with
      | none => none
      | some (l, k) =>
        if (bs.drop (n + k)).length < l then none
        else if known t && !valid t ((bs.drop (n + k)).take l) then none
        else (Spec.capsules known valid ((bs.drop (n + k)).drop l)).map ((t, l) :: ·) := by
  rw [Spec.capsules, dite_eq_right hb]
  split <;> rename_i h <;> simp only [h] <;> rfl

private theorem dqi8 {bs : List UInt8} {v n : Nat} (h : Spec.varint bs = some (v, n)) :
    Model.decodeQuicInteger bs 8 = some (UInt64.ofNat v, n) := by
  rw [decodeQuicInteger_eq, h]; have := varint_length h; dsimp only; rw [ite_eq_right (by omega)]

private theorem ofNat_toNat62 {v : Nat} (h : v < 2 ^ 62) : (UInt64.ofNat v).toNat = v := by
  rw [UInt64.toNat_ofNat']; omega

/-- Proxygen reports every capsule header of a well-formed stream through `onCapsule`, unknown
types included, in order, without error, when the stream arrives from the start of a capsule in
one buffer. -/
theorem loop_complete (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) (bs : List UInt8)
    (hs : List (Nat × Nat)) (h : Spec.capsules known valid bs = some hs) (fuel : Nat)
    (hf : 2 * bs.length + 1 ≤ fuel) (t l : Nat) :
    (Model.loop known valid fuel .headerType t l bs).err = none ∧
    (Model.loop known valid fuel .headerType t l bs).rest = [] ∧
    (Model.loop known valid fuel .headerType t l bs).events = hs.map fun p => .capsule p.1 p.2 := by
  induction hlen : bs.length using Nat.strongRecOn generalizing bs hs fuel t l with
  | ind len ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hb : bs = []
    · subst hb
      rw [Spec.capsules] at h; cases h
      simp [Model.loop]
    rw [capsules_eq known valid bs hb] at h
    cases hv : Spec.varint bs with
    | none => rw [hv] at h; cases h
    | some p =>
      obtain ⟨ty, n⟩ := p
      rw [hv] at h; dsimp only at h
      have hl1 := varint_length hv
      cases hv2 : Spec.varint (bs.drop n) with
      | none => rw [hv2] at h; cases h
      | some q =>
        obtain ⟨len', k⟩ := q
        rw [hv2] at h; dsimp only at h
        have hl2 := varint_length hv2
        simp only [List.length_drop] at hl2
        by_cases hshort : (bs.drop (n + k)).length < len'
        · rw [ite_eq_left hshort] at h; cases h
        rw [ite_eq_right hshort] at h
        by_cases hinv : (known ty && !valid ty ((bs.drop (n + k)).take len')) = true
        · rw [ite_eq_left hinv] at h; cases h
        rw [ite_eq_right hinv] at h
        cases hr : Spec.capsules known valid ((bs.drop (n + k)).drop len') with
        | none => rw [hr] at h; cases h
        | some hs' =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hty := varint_lt hv
          have hlen' := varint_lt hv2
          have hrl : ((bs.drop (n + k)).drop len').length < len := by
            simp only [List.length_drop]; omega
          simp only [Model.loop, hb, ite_false]
          rw [dqi8 hv]; dsimp only
          rw [ofNat_toNat62 hty, dqi8 hv2]; dsimp only
          rw [ofNat_toNat62 hlen', List.drop_drop]
          by_cases hk : known ty = true
          · have hval : valid ty ((bs.drop (n + k)).take len') = true := by
              simp [hk] at hinv; exact hinv
            simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false]
            rw [ite_eq_right hshort]
            simp only [hval, Bool.not_true, Bool.false_eq_true, ite_false]
            obtain ⟨i1, i2, i3⟩ := ih _ hrl _ hs' hr f (by omega) ty len' rfl
            simp only [List.drop_drop] at i1 i2 i3 ⊢
            exact ⟨i1, i2, by simp [i3]⟩
          · have hk' : known ty = false := by simpa using hk
            simp only [hk', Bool.not_false, ite_true]
            -- the skip state consumes the value, then parsing resumes at the next header
            obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
            by_cases hz : bs.drop (n + k) = []
            · have h0 : len' = 0 := by rw [hz] at hshort; simp at hshort; omega
              subst h0
              rw [hz] at hr; rw [Spec.capsules] at hr; simp at hr; subst hr
              simp [Model.loop, hz]
            · simp only [Model.loop, hz, ite_false]
              have hmin : min len' (bs.drop (n + k)).length = len' := by omega
              rw [hmin, Nat.sub_self, ite_eq_left rfl]
              obtain ⟨i1, i2, i3⟩ := ih _ hrl _ hs' hr f' (by omega) ty 0 rfl
              simp only [List.drop_drop] at i1 i2 i3 ⊢
              exact ⟨i1, i2, by simp [i3]⟩

/-- One call with the whole well-formed stream and `eom` reports each capsule header the RFC's
sequence lists, unknown types included, in order, and raises no error. -/
theorem onIngress_complete (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) (bs : List UInt8)
    (hs : List (Nat × Nat)) (h : Spec.capsules known valid bs = some hs) :
    (Model.onIngress known valid .init bs true).2 = hs.map (fun p => .capsule p.1 p.2) ∧
    (Model.onIngress known valid .init bs true).1.err = none := by
  obtain ⟨i1, -, i3⟩ := loop_complete known valid bs hs h (2 * bs.length + 2) (by omega) (2 ^ 64 - 1) 0
  simp only [Model.onIngress, Model.CState.init, List.nil_append]
  rw [i1]; exact ⟨i3, rfl⟩

end ProxygenH3

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.SmallestSubfield

open MathlibExt.FieldTheory

-- In characteristic zero the prime-kernel alternative is impossible, and the
-- equivalence sends a fraction with a negative denominator to the stated value.
example : RingHom.ker (Int.castRingHom ℚ) = ⊥ ∧
    ∃ e : ℚ ≃+* (⊥ : Subfield ℚ), (e ((3 : ℚ) / (-2)) : ℚ) = -3 / 2 := by
  rcases (smallestSubfield ℚ).2.1 with ⟨hk, e, he⟩ | ⟨p, hp, hk, _, _⟩
  · exact ⟨hk, e, by simpa [div_eq_mul_inv] using he 3 (-2) (by decide)⟩
  · have hz : (p : ℤ) ∈ RingHom.ker (Int.castRingHom ℚ) :=
      hk.symm ▸ Ideal.mem_span_singleton_self (p : ℤ)
    have hz' : ((p : ℤ) : ℚ) = 0 := hz
    exact (hp.ne_zero (by exact_mod_cast hz')).elim

section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- In positive characteristic the least subfield is exactly the integer image,
-- and the isomorphism agrees with reduction of a negative integer representative.
example : let F := ZMod 5
    RingHom.ker (Int.castRingHom F) = Ideal.span {(5 : ℤ)} ∧
    ((⊥ : Subfield F) : Set F) = Set.range (Int.castRingHom F) ∧
    ∃ e : F ≃+* (⊥ : Subfield F), (e ((-7 : ℤ) : F) : F) = ((-7 : ℤ) : F) := by
  dsimp only
  have hfive : (5 : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod 5)) := by
    change ((5 : ℤ) : ZMod 5) = 0
    exact (CharP.intCast_eq_zero_iff (ZMod 5) 5 (5 : ℤ)).mpr (dvd_refl (5 : ℤ))
  rcases (smallestSubfield (ZMod 5)).2.1 with ⟨hk, _⟩ | ⟨p, _, hk, hr, e, he⟩
  · rw [hk, Ideal.mem_bot] at hfive
    exact (by decide : (5 : ℤ) ≠ 0) hfive |>.elim
  · have hp5 : (p : ℤ) ∣ (5 : ℤ) := by
      rwa [hk, Ideal.mem_span_singleton] at hfive
    have hz : (p : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod 5)) :=
      hk.symm ▸ Ideal.mem_span_singleton_self (p : ℤ)
    have h5p : (5 : ℤ) ∣ (p : ℤ) :=
      (CharP.intCast_eq_zero_iff (ZMod 5) 5 (p : ℤ)).mp hz
    have hp : p = 5 := Nat.dvd_antisymm (by exact_mod_cast hp5) (by exact_mod_cast h5p)
    subst p
    exact ⟨hk, hr, e, he (-7)⟩

end

-- The least subfield is the only one of either prime-field type.
example (F : Type*) [Field F] : ∃! S : Subfield F,
    Nonempty (ℚ ≃+* S) ∨ ∃ p : ℕ, p.Prime ∧ Nonempty (ZMod p ≃+* S) := by
  have h := (smallestSubfield F).2.2
  exact ⟨⊥, (h ⊥).mpr rfl, fun S hs ↦ (h S).mp hs⟩

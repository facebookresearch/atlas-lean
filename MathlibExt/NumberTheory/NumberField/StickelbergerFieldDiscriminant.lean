/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Ring

/-!
# Stickelberger's discriminant congruence

The even and odd parts of the determinant of the embedding matrix are algebraic integers.
Galois automorphisms preserve the unordered pair of these two parts, so their sum and
product descend to ordinary integers.

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Proposition 2.40(b), p. 37,
  <https://www.jmilne.org/math/CourseNotes/ANT.pdf>.
-/

namespace NumberField

open Module Algebra Equiv

private lemma int_of_fixed (x : AlgebraicClosure ℚ) (hi : IsIntegral ℤ x)
    (hf : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ x = x) :
    ∃ z : ℤ, (z : AlgebraicClosure ℚ) = x := by
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr hf
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi)
  exact ⟨z, by rw [← hz]; simp⟩

/-- **Stickelberger's discriminant congruence.** The absolute field discriminant of every
number field is congruent to zero or one modulo four.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Proposition 2.40(b), p. 37,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. -/
public theorem discr_mod_four_zero_or_one (K : Type*) [Field K] [NumberField K] :
    discr K % 4 = 0 ∨ discr K % 4 = 1 := by
  classical
  let E := AlgebraicClosure ℚ
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b := integralBasis K
  let e : I ≃ (K →ₐ[ℚ] E) := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    (AlgHom.card ℚ K E).symm)
  let M := embeddingsMatrixReindex ℚ E b e
  have hij (i j : I) : M i j = e j (b i) := rfl
  have hi (i j : I) : IsIntegral ℤ (M i j) := by
    rw [hij]; dsimp only [b]; rw [integralBasis_apply]
    exact ((RingOfIntegers.basis K i).isIntegral_coe).map ((e j).restrictScalars ℤ)
  have hint (s : ℤˣ) : IsIntegral ℤ (M.detp s) :=
    IsIntegral.sum _ fun σ _ ↦ IsIntegral.prod _ fun i _ ↦ hi i (σ i)
  have hmap (σ : E ≃ₐ[ℚ] E) : ∃ t : ℤˣ, ∀ s : ℤˣ, σ (M.detp s) = M.detp (s*t) := by
    let f : I ≃ I := e.trans (((AlgEquiv.refl : K ≃ₐ[ℚ] K).arrowCongr σ).trans e.symm)
    refine ⟨Equiv.Perm.sign f, fun s ↦ ?_⟩
    have hM : M.map σ.toRingEquiv.toRingHom = M.submatrix (Equiv.refl I) f := by
      ext i j; change σ ((e j) (b i)) = (e (f j)) (b i)
      simp [f, AlgEquiv.arrowCongr]
    change σ.toRingEquiv.toRingHom (M.detp s) = _
    rw [← Matrix.detp_map s M σ.toRingEquiv.toRingHom, hM, Matrix.detp_submatrix_equiv_equiv]
    simp [show Equiv.refl I = (1 : Equiv.Perm I) by rfl]
  have H (σ : E ≃ₐ[ℚ] E) :
      σ (M.detp 1 + M.detp (-1)) = M.detp 1 + M.detp (-1) ∧
      σ (M.detp 1 * M.detp (-1)) = M.detp 1 * M.detp (-1) := by
    obtain ⟨t,ht⟩ := hmap σ
    rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [map_add, map_mul, ht, add_comm, mul_comm]
  obtain ⟨z,hz⟩ := int_of_fixed _ ((hint _).add (hint _)) (fun σ ↦ (H σ).1)
  obtain ⟨w,hw⟩ := int_of_fixed _ ((hint _).mul (hint _)) (fun σ ↦ (H σ).2)
  have hD : (discr K : E) = M.det ^ 2 := by
    have hd := discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E (b : I → K) e
    rw [← coe_discr K] at hd; simpa using hd
  have hZ : discr K = z^2-4*w := by
    apply Int.cast_injective (α := E); push_cast
    rw [hD, Matrix.det_eq_detp_sub_detp, hz, hw]; ring
  rw [hZ]; have := Int.sq_emod_four z; omega

end NumberField

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TensorDerivation

/-!
# Commutators of infinitesimal tensor operators

Operators in distinct tensor factors commute through the native
factorwise tensor map. The commutator of the factor sums is therefore
the factor sum of the commutator. This is an integral identity: it
requires no division by a tensor length or rational coefficients.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.TensorDerivation

variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

/-- Composition in one tensor slot is the native composition in that slot. -/
theorem partial_comp (D E : A →ₗ[k] A) (n : ℕ) (i : Fin n) :
    (partial D n i).comp (partial E n i) = partial (D.comp E) n i := by
  dsimp only [partial]
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- The slotwise tensor map is additive, hence preserves subtraction in its chosen slot. -/
theorem partial_sub (D E : A →ₗ[k] A) (n : ℕ) (i : Fin n) :
    partial (D - E) n i = partial D n i - partial E n i := by
  have h := partial_add (D - E) E n i
  rw [sub_add_cancel] at h
  apply (eq_sub_iff_add_eq).mpr
  exact h.symm

/-- Infinitesimal operators in different tensor factors commute. -/
theorem partial_commute_of_ne (D E : A →ₗ[k] A) (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (partial D n i).comp (partial E n j) = (partial E n j).comp (partial D n i) := by
  dsimp only [partial]
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext l
  by_cases hi : l = i
  · subst l; simp [hij]
  · by_cases hj : l = j
    · subst l; simp [Ne.symm hij]
    · simp [hi, hj]

/-- Off-diagonal commutators cancel, and the remaining diagonal is the native slot commutator. -/
theorem partial_sum_commutator (D E : A →ₗ[k] A) (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, (partial D n i).comp (partial E n j) -
      (partial E n j).comp (partial D n i)) =
        partial (D.comp E - E.comp D) n i := by
  rw [Finset.sum_eq_single i]
  · rw [partial_comp, partial_comp, ← partial_sub]
  · intro j hj hji
    rw [partial_commute_of_ne D E n i j (Ne.symm hji), sub_self]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The full tensor-factor sum preserves the native linear-map commutator. -/
theorem sum_commutator (D E : A →ₗ[k] A) (n : ℕ) :
    (sum D n).comp (sum E n) - (sum E n).comp (sum D n) =
      sum (D.comp E - E.comp D) n := by
  have hsecond : (sum E n).comp (sum D n) =
      ∑ i : Fin n, ∑ j : Fin n, (partial E n j).comp (partial D n i) := by
    simp only [sum, LinearMap.comp_sum, LinearMap.sum_comp]
    exact Finset.sum_comm
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ((partial D n i).comp (partial E n j) - (partial E n j).comp (partial D n i)) := by
      rw [hsecond]
      simp only [sum, LinearMap.comp_sum, LinearMap.sum_comp, Finset.sum_sub_distrib]
    _ = ∑ i : Fin n, partial (D.comp E - E.comp D) n i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact partial_sum_commutator D E n i
    _ = _ := rfl

/-- The regular-word operator preserves commutators through the existing tensor-word identification. -/
theorem level_commutator (D E : A →ₗ[k] A) (n : ℕ) :
    (level D n).comp (level E n) - (level E n).comp (level D n) =
      level (D.comp E - E.comp D) n := by
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k A n).injective
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, level_coordinates]
  exact DFunLike.congr_fun (sum_commutator D E (n + 1)) _

end ModuleCat.Algebra.Hochschild.Cartan.TensorDerivation

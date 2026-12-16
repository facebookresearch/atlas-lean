/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# The minimal polynomial after extension of scalars

Extending the field of a finite-dimensional vector space preserves the minimal polynomial of an
operator: its coefficients are embedded in the new field, and its degree does not drop.

## Main results

* `LinearMap.minpoly_baseChange`: computing the minimal polynomial commutes with extension of
  the scalar field.
-/

public section

open Module Polynomial TensorProduct

namespace LinearMap

/-- **The minimal polynomial after extension of scalars.** Let $T$ act linearly on a
finite-dimensional vector space $V$ over $K$, and let $L$ be a field extension of $K$. The
minimal polynomial over $L$ of the induced operator on $L\otimes_K V$ is obtained by applying
the embedding $K\to L$ to each coefficient of the minimal polynomial of $T$ over $K$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 27, p. 153](https://linear.axler.net/LADR4e.pdf#page=167), for complexification of
a finite-dimensional real vector space. The extension to arbitrary field extensions is derived
here. -/
theorem minpoly_baseChange {K V : Type*} (L : Type*) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) :
    minpoly L (T.baseChange L) = (minpoly K T).map (algebraMap K L) := by
  let p := minpoly K T
  have hp : p.Monic := minpoly.monic (isIntegral T)
  have hAnn : aeval (T.baseChange L) (p.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (End.baseChangeHom K L V T) (minpoly K T) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  refine minpoly.eq_of_linearIndependent L _ (hp.map _) hAnn p.natDegree ?_ ?_
  · rw [hp.degree_map, degree_eq_natDegree hp.ne_zero]
  · let j := TensorProduct.isBaseChange K V L
    have he (f : End K V) : j.endHom f = f.baseChange L :=
      j.algHom_ext _ _ fun v ↦ j.endHom_comp_apply f v
    let e : (L ⊗[K] End K V) ≃ₗ[L] End L (L ⊗[K] V) := j.end.equiv
    have hi : LinearIndependent L (fun i : Fin p.natDegree ↦ (1 : L) ⊗ₜ[K] (T ^ (i : ℕ))) :=
      Module.Flat.linearIndependent_one_tmul (linearIndependent_pow (K := K) T)
    have hePow (i : Fin p.natDegree) : e (1 ⊗ₜ[K] (T ^ (i : ℕ))) = (T.baseChange L) ^ (i : ℕ) := by
      change j.end.equiv _ = _
      rw [IsBaseChange.equiv_tmul, one_smul, he, baseChange_pow]
    have hi' := LinearIndependent.map' (R := L) (M := L ⊗[K] End K V)
      (M' := End L (L ⊗[K] V)) hi e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    simpa only [LinearEquiv.coe_coe, hePow, Function.comp_def] using hi'

end LinearMap

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.IntegralSize
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Tactic

open CategoryTheory Limits AlgebraicTopology IntegralCohomologySize AddCommGrpCat

noncomputable section

-- On the discrete naturals, arbitrary integer sequences evaluate the point generators of
-- H₀. Produce the quotient onto the free group with one generator for each point; this
-- also tests the n=0 convention for the incoming cochain differential.
private abbrev X := TopCat.of ℕ
private abbrev G := AddCommGrpCat.of (ℕ →₀ ℤ)
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev cohom (n : ℕ) := (singularCohomologyFunctor Z n).obj (Opposite.op X)

private lemma not_fg_homology_zero : ¬Module.Finite ℤ (singularIntegralHomology 0 X) := by
  let U := singularIntegralCoefficients.{0}
  let e := singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat U X
  let f (i : ℕ) := (uliftZMultiplesAddEquiv G).symm (Finsupp.single i 1)
  let q : singularIntegralHomology 0 X ⟶ G := e.hom ≫ Sigma.desc f
  have single (i : ℕ) : Finsupp.single i 1 ∈ q.hom.toIntLinearMap.range := by
    refine ⟨e.inv (Sigma.ι (fun _ : ℕ ↦ U) i (ULift.up (1 : ℤ))), ?_⟩
    change q (e.inv _) = _
    have h : Sigma.ι (fun _ : ℕ ↦ U) i ≫ e.inv ≫ q = f i := by simp [q]
    refine (ConcreteCategory.congr_hom h (ULift.up 1)).trans ?_
    change (uliftZMultiplesHom _ _) _ = _
    exact one_zsmul (Finsupp.single i (1 : ℤ))
  have onto : Function.Surjective q.hom.toIntLinearMap := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Finsupp.basisSingleOne (ι := ℕ) (R := ℤ)).span_eq]
    apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; exact single i
  intro h
  have : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.of_surjective q.hom.toIntLinearMap onto
  have hfin := Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℤ))
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) hfin

example : ¬Countable (cohom 0) ∨ ¬Countable (cohom 1) := by
  by_cases h : Countable (cohom 0)
  · exact .inr (fun _ ↦ not_fg_homology_zero (finite_homology_of_adjacent_countable X 0))
  · exact .inl h

-- There is a one-degree conclusion even without knowing anything about Hⁿ.
example (Y : TopCat.{0}) (n : ℕ)
    (h : Infinite (AddCommGroup.torsion (singularIntegralHomology n Y))) :
    ¬Countable ((singularCohomologyFunctor Z (n + 1)).obj (Opposite.op Y)) :=
  fun _ ↦ not_finite_iff_infinite.mpr h (finite_torsion_of_succ_countable Y n)

end

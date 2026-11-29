/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSet

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Modular Pointwise

/-- The unfolded integral, with the original binders. -/
theorem exactSource {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : (-1 : SL(2, ℤ)) ∈ Γ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℍ → E)
    (hf : IntegrableOn f (gammaFundamentalSet Γ)) :
    ∫ τ in gammaFundamentalSet Γ, f τ =
      ∑ᶠ q : SL(2, ℤ) ⧸ Γ, ∫ τ in ModularGroup.fd,
        f ((Quotient.out q)⁻¹ • τ) :=
  integral_gammaFundamentalSet_eq_finsum_integral_fd hΓ f hf

/-- For the full group, the fundamental set is a single translate of `𝒟`,
and the unfolding collapses to one term: the `-1` hypothesis matters
because `-1` acts trivially on `ℍ`, so if `-1 ∉ Γ` then `a` and `-a`
represent distinct cosets whose tiles coincide, overlapping on the
whole positive-measure tile rather than only on the null boundary.
Requiring `-1 ∈ Γ` identifies those two cosets, so the tiles are
almost-everywhere disjoint. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) (hf : IntegrableOn f (gammaFundamentalSet ⊤)) :
    ∫ τ in gammaFundamentalSet ⊤, f τ =
      ∑ᶠ q : SL(2, ℤ) ⧸ (⊤ : Subgroup SL(2, ℤ)),
        ∫ τ in ModularGroup.fd, f ((Quotient.out q)⁻¹ • τ) :=
  integral_gammaFundamentalSet_eq_finsum_integral_fd (Subgroup.mem_top _) f hf

-- The translates of `𝒟` cover `ℍ`, and `S • 𝒟` meets `𝒟` only in a null set.
example : ⋃ g : SL(2, ℤ), g • (ModularGroup.fd : Set ℍ) = Set.univ := ModularGroup.iUnion_smul_fd

example : AEDisjoint volume (ModularGroup.S • (ModularGroup.fd : Set ℍ)) ModularGroup.fd := by
  refine ModularGroup.aedisjoint_smul_fd ?_ ?_
  · intro h
    have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp [ModularGroup.S] at this
  · intro h
    have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
    simp [ModularGroup.S] at this

-- The hyperbolic measure is invariant under `SL(2, ℤ)` and under its subgroups, which act by
-- measurable maps; Mathlib infers the measurability and the subgroup instances.
example : SMulInvariantMeasure SL(2, ℤ) ℍ volume := inferInstance
example (Γ : Subgroup SL(2, ℤ)) : SMulInvariantMeasure Γ ℍ volume := inferInstance
example : MeasurableConstSMul SL(2, ℤ) ℍ := inferInstance
example (Γ : Subgroup SL(2, ℤ)) : MeasurableConstSMul Γ ℍ := inferInstance

-- The generic theorems give the measure-preserving action.
example (γ : SL(2, ℤ)) : MeasurePreserving (fun w : ℍ => γ • w) volume volume :=
  measurePreserving_smul γ volume
example (γ : SL(2, ℤ)) (s : Set ℍ) : volume (γ • s) = volume s := measure_smul volume γ s

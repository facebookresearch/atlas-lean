/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.DeRhamFiltration

/-!
# Tests for the filtration of `D_dR(V)`

The filtration of `D_dR(V)` lies in `D_dR(V)` and decreases, it makes `D_dR(V)` a filtered vector
space over `B_dR^{G_K} = K`, and `gr^i D_dR(V)` embeds in `(ℂ_p(i) ⊗ V)^{G_K}`.
-/

open MathlibExt.AlgebraicGeometry.HodgeTateComparison PadicComplexInt Representation
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

local notation "𝔹" => BDeRham 𝓞_ℂ_[p] p

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- `Fil^j D_dR(V)` consists of the elements of `D_dR(V)` in `Fil^j B_dR ⊗ V`, and lies in
`Fil^i D_dR(V)` for `i ≤ j`. -/
example (ρ : Representation ℚ_[p] (Galois p) V) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] {i j : ℤ} (hij : i ≤ j) {x : 𝔹 ⊗[ℚ_[p]] V}
    (hx : x ∈ ρ.deRhamFiltration K j) :
    x ∈ ρ.periods (galoisBDeRham p) K.fixingSubgroup ∧ x ∈ filBDeRhamTensor p V j ∧
      x ∈ ρ.deRhamFiltration K i :=
  ⟨((mem_deRhamFiltration ρ K).1 hx).1, ((mem_deRhamFiltration ρ K).1 hx).2,
    deRhamFiltration_antitone ρ K hij hx⟩

/-- `D_dR(V)` is a filtered vector space over `B_dR^{G_K} = K` whose steps are the
`Fil^i D_dR(V)`. -/
example (ρ : Representation ℚ_[p] (Galois p) V) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] (i : ℤ) (x : ρ.periods (galoisBDeRham p) K.fixingSubgroup) :
    letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField
    x ∈ (ρ.deRhamDecreasingFiltration K).Fil i ↔ (x : 𝔹 ⊗[ℚ_[p]] V) ∈ ρ.deRhamFiltration K i :=
  mem_deRhamDecreasingFiltration ρ K

/-- `gr^i D_dR(V)` embeds in `(ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`, the class of `x` going to
`(θᵢ ⊗ V)(x)`. -/
example (ρ : Representation ℚ_[p] (Galois p) V) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] (i : ℤ)
    (x : letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
      (ρ.deRhamDecreasingFiltration K).Fil i) :
    Function.Injective (deRhamGradedToTwistPeriods ρ K i) ∧
      (deRhamGradedToTwistPeriods ρ K i (ρ.periodsGrMk _ _ _ _ _ x) : ℂ_[p] ⊗[ℚ_[p]] V) =
        filBDeRhamTensorTheta p V i ⟨_, coe_mem_filBDeRhamTensor ρ K x⟩ :=
  ⟨deRhamGradedToTwistPeriods_injective ρ K i, rfl⟩

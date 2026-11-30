/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Perfectoid.DeRhamPeriodRingFiltration

/-!
# Tests for the filtration of `B_dR`

`t = log [ε]` is a uniformizer of `B_dR^+` on which `σ` acts by `χ(σ)`; `t^i ∈ Fil^j B_dR`
exactly for `j ≤ i`; `Fil^0 B_dR = B_dR^+`, the filtration is multiplicative, exhaustive and
separated, and its steps form the filtered `ℚ_p`-vector space `B_dR`; `gr^i B_dR ≅ ℂ_p(i)`
intertwines the actions; `B_dR^H` is a field and `B_dR^{G_K} ≅ K`; and the kernel of
`θ(t^{-i} ·) ⊗ V` on `Fil^i B_dR ⊗ V` is `Fil^{i+1} B_dR ⊗ V`.
-/

open MathlibExt.AlgebraicGeometry.HodgeTateComparison PadicComplexInt
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

local notation "𝔹⁺" => BDeRhamPlus 𝓞_ℂ_[p] p
local notation "𝔹" => BDeRham 𝓞_ℂ_[p] p
local notation "𝕥" => logTeichmuller p (untilt_epsilon p)

/-- `t = log [ε]` is a uniformizer of `B_dR^+`, and `σ(t) = χ(σ) t`. -/
example (σ : Galois p) :
    Irreducible 𝕥 ∧ galoisBDeRhamPlus p σ 𝕥 = cyclotomicScalar p σ • 𝕥 :=
  ⟨irreducible_logTeichmuller_epsilon p, galoisBDeRhamPlus_logTeichmuller_epsilon p σ⟩

/-- `Fil^j B_dR = t^j B_dR^+` contains `t^i` exactly when `j ≤ i`. -/
example (i j : ℤ) : algebraMap 𝔹⁺ 𝔹 𝕥 ^ i ∈ filBDeRham p j ↔ j ≤ i := by
  simpa using units_mul_zpow_mem_filBDeRham_iff p 1 (n := i) (i := j)

/-- `Fil^0 B_dR = B_dR^+`, `Fil^{i+j} B_dR = Fil^i B_dR · Fil^j B_dR`, and the filtration is
exhaustive and separated. -/
example (i j : ℤ) :
    filBDeRham p 0 = 1 ∧ filBDeRham p (i + j) = filBDeRham p i * filBDeRham p j ∧
      ⨆ i, filBDeRham p i = ⊤ ∧ ⨅ i, filBDeRham p i = ⊥ :=
  ⟨filBDeRham_zero p, filBDeRham_add p i j, iSup_filBDeRham p, iInf_filBDeRham p⟩

/-- `gr^i B_dR ≅ ℂ_p(i)`: the class of `x ∈ Fil^i B_dR` goes to `θ(t^{-i} x)`, and `σ x` goes to
`χ(σ)ⁱ σ(θ(t^{-i} x))`. -/
example (i : ℤ) (σ : Galois p) (x : (filBDeRham p i).restrictScalars ℚ_[p]) :
    grBDeRhamEquiv p i (Submodule.Quotient.mk (filBDeRhamRepresentation p i σ x)) =
      cyclotomicScalar p σ ^ i •
        completionGalois p σ (grBDeRhamEquiv p i (Submodule.Quotient.mk x)) := by
  rw [grBDeRhamEquiv_mk, grBDeRhamEquiv_mk, filBDeRhamTheta_filBDeRhamRepresentation]

/-- `Fil^i B_dR` is the step `i` of the filtered `ℚ_p`-vector space `B_dR`, and every element of
`B_dR` lies in some step. -/
example (i : ℤ) (x : 𝔹) :
    (bDeRhamFiltration p).Fil i = (filBDeRham p i).restrictScalars ℚ_[p] ∧
      ∃ j, x ∈ (bDeRhamFiltration p).Fil j :=
  ⟨bDeRhamFiltration_fil p i, (bDeRhamFiltration p).exists_mem_fil x⟩

/-- `B_dR^H` is a field for every subgroup `H` of `Gal(ℚ̄_p/ℚ_p)`. -/
example (H : Subgroup Gal(PadicAlgCl p/ℚ_[p])) :
    IsField (Representation.fixedSubalgebra 𝔹 (galoisBDeRham p) H) :=
  isField_fixedSubalgebra_galoisBDeRham p H

/-- `B_dR^{G_K} ≅ K` through `K ⊆ ℚ̄_p ⊆ B_dR^+ ⊆ B_dR`, for `K` finite over `ℚ_p`. -/
example (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] (y : K) :
    (deRhamFixedSubalgebraEquiv p K y : 𝔹) = algebraMap 𝔹⁺ 𝔹 (padicAlgClToBDeRhamPlus p y) :=
  coe_deRhamFixedSubalgebraEquiv p K y

/-- The kernel of `θ(t^{-i} ·) ⊗ V` on `Fil^i B_dR ⊗ V` is `Fil^{i+1} B_dR ⊗ V`. -/
example {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (i : ℤ) (z : filBDeRhamTensor p V i) :
    filBDeRhamTensorTheta p V i z = 0 ↔ (z : 𝔹 ⊗[ℚ_[p]] V) ∈ filBDeRhamTensor p V (i + 1) :=
  filBDeRhamTensorTheta_eq_zero_iff p V z

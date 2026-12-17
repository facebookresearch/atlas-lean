/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from `ZInQKernel/Contrib/OneProof/DeRhamHTMult/Graded.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`1cb9b236c5cae24eeef94ed844b6ddd27b38da9e`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Filtration
public import MathlibExt.RingTheory.Perfectoid.DeRhamPeriodRingFiltration

/-!
# The filtration of `D_dR(V)`

Let `K` be finite over `ℚ_p` inside `ℚ̄_p`, `G_K = Gal(ℚ̄_p/K)` and `ρ` a `ℚ_p`-linear
representation of `G = Gal(ℚ̄_p/ℚ_p)` on `V`, with `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}`
(`Representation.periods`), a module over `B_dR^{G_K} = K`
(`PadicComplexInt.deRhamFixedSubalgebraEquiv`). For the filtration `Fil^i B_dR = t^i B_dR^+` of
`B_dR` (`PadicComplexInt.filBDeRham`), following J.-M. Fontaine, *Représentations p-adiques
semi-stables*, Astérisque 223 (1994), Exposé III, §3.7 pp. 141–142, we define

* `Fil^i D_dR(V) = (Fil^i B_dR ⊗_{ℚ_p} V)^{G_K}` (`Representation.deRhamFiltration`), the
  subspaces of `D_dR(V)` over `B_dR^{G_K} = K` of the invariants lying in the image of
  `Fil^i B_dR ⊗_{ℚ_p} V ⊆ B_dR ⊗_{ℚ_p} V` (`PadicComplexInt.filBDeRhamTensor`);
* the filtered vector space `D_dR(V)` over the field `B_dR^{G_K}`
  (`Representation.deRhamDecreasingFiltration`): the `Fil^i D_dR(V)` form a decreasing,
  separated and exhaustive filtration of `D_dR(V)` (`DecreasingFiltration`);
* `gr^i D_dR(V) = Fil^i D_dR(V) / Fil^{i+1} D_dR(V)` (`Representation.deRhamGraded`),

and show that `gr^i B_dR ≅ ℂ_p(i)` (`PadicComplexInt.grBDeRhamEquiv`) induces, for each `i`, an
injective `ℚ_p`-linear map `gr^i D_dR(V) → (ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`
(`Representation.deRhamGradedToTwistPeriods`): Fontaine's inclusion `gr D_dR(V) ⊆ D_HT(V)`
(*op. cit.*, §3.7 p. 142), degree by degree.

## Implementation notes

The filtration of `D_dR(V)` is the general construction `Representation.periodsFiltration`
(`Representation.periodsDecreasingFiltration`) for the filtration
`PadicComplexInt.bDeRhamFiltration` of `B_dR`, and its graded pieces are `DecreasingFiltration.gr`.
`Representation.deRhamGraded` is a definition, with the instances of
`Representation.instAddCommGroupGr`, `Representation.instModuleGr` and
`Representation.instModuleFieldGr`, so that instance search does not unfold it to a quotient of
submodules over the large ring `B_dR^{G_K}`.
As in `MathlibExt.RepresentationTheory.AdmissibleRepresentation`, the actions are abstract group
actions: no topology on `G` is involved.
-/

@[expose] public noncomputable section

open MathlibExt.AlgebraicGeometry.HodgeTateComparison
open scoped TensorProduct

/-! ### The filtration of `D_dR(V)` -/

namespace Representation

open PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] (Galois p) V) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

local notation "𝔹" => BDeRham 𝓞_ℂ_[p] p

/-- **The filtration of `D_dR(V)`** (Fontaine, *Représentations p-adiques semi-stables*,
Astérisque 223, Exposé III, §3.7 p. 141): for a representation `ρ` of `Gal(ℚ̄_p/ℚ_p)` on `V`, `K`
finite over `ℚ_p` inside `ℚ̄_p` and `i ∈ ℤ`, `Fil^i D_dR(V) = (Fil^i B_dR ⊗_{ℚ_p} V)^{G_K}`: the
elements of `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}` lying in the image of `Fil^i B_dR ⊗_{ℚ_p} V`
(`Representation.periodsFiltration` for the filtration `PadicComplexInt.bDeRhamFiltration`), a
subspace over `B_dR^{G_K} = K` (`PadicComplexInt.deRhamFixedSubalgebraEquiv`). -/
abbrev deRhamFiltration (i : ℤ) :
    Submodule (fixedSubalgebra 𝔹 (galoisBDeRham p) K.fixingSubgroup) (𝔹 ⊗[ℚ_[p]] V) :=
  ρ.periodsFiltration (galoisBDeRham p) K.fixingSubgroup (bDeRhamFiltration p)
    (fixedSubalgebra_mul_mem_filBDeRham p K) i

/-- **`D_dR(V)` as a filtered vector space** (Fontaine, *Représentations p-adiques semi-stables*,
Astérisque 223, Exposé III, §3.4 p. 140 and §3.7 p. 141): for a representation `ρ` of
`Gal(ℚ̄_p/ℚ_p)` on `V` and `K` finite over `ℚ_p` inside `ℚ̄_p`, the subspaces `Fil^i D_dR(V)`
(`Representation.deRhamFiltration`) form a decreasing, separated and exhaustive filtration of
`D_dR(V)` over the field `B_dR^{G_K} = K` (`Representation.periodsDecreasingFiltration`,
`PadicComplexInt.isField_fixedSubalgebra_galoisBDeRham`). -/
abbrev deRhamDecreasingFiltration :=
  ρ.periodsDecreasingFiltration (galoisBDeRham p) K.fixingSubgroup
    (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup) (bDeRhamFiltration p)
    (fixedSubalgebra_mul_mem_filBDeRham p K)

/-- **`gr^i D_dR(V) = Fil^i D_dR(V) / Fil^{i+1} D_dR(V)`**, for a representation `ρ` of
`Gal(ℚ̄_p/ℚ_p)` on `V` and `K` finite over `ℚ_p` inside `ℚ̄_p`: the graded piece
`DecreasingFiltration.gr` of the filtered vector space `D_dR(V)` over `B_dR^{G_K} = K`. -/
def deRhamGraded (i : ℤ) : Type _ :=
  letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField
  (ρ.deRhamDecreasingFiltration K).gr i

/-- `gr^i D_dR(V)` is an additive group (`Representation.instAddCommGroupGr`), for `K` finite over
`ℚ_p` inside `ℚ̄_p`. -/
instance (i : ℤ) : AddCommGroup (ρ.deRhamGraded K i) :=
  instAddCommGroupGr _ _ _ _ _ _ i

/-- `gr^i D_dR(V)` is a vector space over `B_dR^{G_K} = K` (`Representation.instModuleGr`), for `K`
finite over `ℚ_p` inside `ℚ̄_p`. -/
instance (i : ℤ) :
    Module (fixedSubalgebra 𝔹 (galoisBDeRham p) K.fixingSubgroup) (ρ.deRhamGraded K i) :=
  instModuleGr _ _ _ _ _ _ i

/-- `gr^i D_dR(V)` is a `ℚ_[p]`-vector space (`Representation.instModuleFieldGr`), for `K` finite
over `ℚ_p` inside `ℚ̄_p`. -/
instance (i : ℤ) : Module ℚ_[p] (ρ.deRhamGraded K i) :=
  instModuleFieldGr _ _ _ _ _ _ i

/-- For `K` finite over `ℚ_p` inside `ℚ̄_p`, `x ∈ Fil^i D_dR(V)` if and only if `x ∈ D_dR(V)` and
`x` lies in the image of `Fil^i B_dR ⊗_{ℚ_p} V`. -/
theorem mem_deRhamFiltration {i : ℤ} {x : 𝔹 ⊗[ℚ_[p]] V} :
    x ∈ ρ.deRhamFiltration K i ↔
      x ∈ ρ.periods (galoisBDeRham p) K.fixingSubgroup ∧ x ∈ filBDeRhamTensor p V i :=
  Iff.rfl

/-- For `K` finite over `ℚ_p` inside `ℚ̄_p`, `x ∈ D_dR(V)` lies in the step `i` of the filtered
vector space `D_dR(V)` if and only if `x ∈ Fil^i D_dR(V)`. -/
theorem mem_deRhamDecreasingFiltration {i : ℤ}
    {x : ρ.periods (galoisBDeRham p) K.fixingSubgroup} :
    letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField
    x ∈ (ρ.deRhamDecreasingFiltration K).Fil i ↔ (x : 𝔹 ⊗[ℚ_[p]] V) ∈ ρ.deRhamFiltration K i :=
  Iff.rfl

/-- For `K` finite over `ℚ_p` inside `ℚ̄_p`, `Fil^i D_dR(V) ⊆ D_dR(V)`. -/
theorem deRhamFiltration_le_periods (i : ℤ) :
    ρ.deRhamFiltration K i ≤ ρ.periods (galoisBDeRham p) K.fixingSubgroup :=
  ρ.periodsFiltration_le_periods _ _ _ _ i

/-- **The filtration of `D_dR(V)` is decreasing**, for `K` finite over `ℚ_p` inside `ℚ̄_p`. -/
theorem deRhamFiltration_antitone : Antitone (ρ.deRhamFiltration K) :=
  ρ.periodsFiltration_antitone _ _ _ _

omit [FiniteDimensional ℚ_[p] K] in
/-- For `x ∈ D_dR(V)` lying in `Fil^i B_dR ⊗ V`, `(θᵢ ⊗ V)(x)` lies in
`(ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`: if `x` is the image of `y ∈ Fil^i B_dR ⊗ V`, then `y` is fixed by
`σ|_{Fil^i} ⊗ ρ(σ)` for `σ ∈ G_K`, and `θᵢ ⊗ V` intertwines this action with that on
`ℂ_p(i) ⊗ V`. -/
theorem filBDeRhamTensorTheta_mem_twistPeriods {i : ℤ} {x : 𝔹 ⊗[ℚ_[p]] V}
    (hx : x ∈ ρ.periods (galoisBDeRham p) K.fixingSubgroup)
    (hx' : x ∈ filBDeRhamTensor p V i) :
    filBDeRhamTensorTheta p V i ⟨x, hx'⟩ ∈ ρ.twistPeriods K i := by
  obtain ⟨y, hy⟩ := (filBDeRhamTensorEquiv p V i).surjective ⟨x, hx'⟩
  rw [← hy, filBDeRhamTensorTheta_filBDeRhamTensorEquiv, mem_twistPeriods]
  intro σ hσ
  have hfix : TensorProduct.map (filBDeRhamRepresentation p i σ) (ρ σ) y = y := by
    refine rTensor_filBDeRham_injective p V i ?_
    rw [← map_rTensor_filBDeRham, ← coe_filBDeRhamTensorEquiv, hy]
    exact mem_periods.1 hx σ hσ
  rw [← rTensor_filBDeRhamTheta_map, hfix]

/-- An element of the step `i` of the filtered vector space `D_dR(V)` lies in
`Fil^i B_dR ⊗_{ℚ_p} V`, for `K` finite over `ℚ_p` inside `ℚ̄_p`. -/
theorem coe_mem_filBDeRhamTensor {i : ℤ}
    (x : letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
      (ρ.deRhamDecreasingFiltration K).Fil i) :
    ((x : ρ.periods (galoisBDeRham p) K.fixingSubgroup) : 𝔹 ⊗[ℚ_[p]] V) ∈
      filBDeRhamTensor p V i :=
  x.2.2

/-- **The map `Fil^i D_dR(V) → (ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`** induced by `θᵢ : Fil^i B_dR → ℂ_p(i)`,
`x ↦ θ(t^{-i} x)`, for `K` finite over `ℚ_p` inside `ℚ̄_p`: the restriction of `θᵢ ⊗ V`
(`PadicComplexInt.filBDeRhamTensorTheta`) to the step `i` of the filtered vector space
`D_dR(V)`. -/
def deRhamFiltrationToTwistPeriods (i : ℤ) :
    (letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
      (ρ.deRhamDecreasingFiltration K).Fil i) →ₗ[ℚ_[p]] ρ.twistPeriods K i where
  toFun x := ⟨filBDeRhamTensorTheta p V i ⟨_, coe_mem_filBDeRhamTensor ρ K x⟩,
    filBDeRhamTensorTheta_mem_twistPeriods ρ K x.1.2 (coe_mem_filBDeRhamTensor ρ K x)⟩
  map_add' x y := Subtype.ext (map_add (filBDeRhamTensorTheta p V i)
    ⟨_, coe_mem_filBDeRhamTensor ρ K x⟩ ⟨_, coe_mem_filBDeRhamTensor ρ K y⟩)
  map_smul' c x := Subtype.ext (map_smul (filBDeRhamTensorTheta p V i) c
    ⟨_, coe_mem_filBDeRhamTensor ρ K x⟩)

/-- `deRhamFiltrationToTwistPeriods ρ K i x` is `(θᵢ ⊗ V)(x)`, for `K` finite over `ℚ_p`. -/
theorem coe_deRhamFiltrationToTwistPeriods (i : ℤ)
    (x : letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
      (ρ.deRhamDecreasingFiltration K).Fil i) :
    (deRhamFiltrationToTwistPeriods ρ K i x : ℂ_[p] ⊗[ℚ_[p]] V) =
      filBDeRhamTensorTheta p V i ⟨_, coe_mem_filBDeRhamTensor ρ K x⟩ :=
  rfl

/-- **The kernel of `Fil^i D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}` is `Fil^{i+1} D_dR(V)`**, for `K` finite
over `ℚ_p` inside `ℚ̄_p`. -/
theorem deRhamFiltrationToTwistPeriods_eq_zero_iff {i : ℤ}
    (x : letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
      (ρ.deRhamDecreasingFiltration K).Fil i) :
    deRhamFiltrationToTwistPeriods ρ K i x = 0 ↔
      (x : ρ.periods (galoisBDeRham p) K.fixingSubgroup) ∈
        (letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
          (ρ.deRhamDecreasingFiltration K).Fil (i + 1)) := by
  rw [← Subtype.coe_inj, coe_deRhamFiltrationToTwistPeriods, ZeroMemClass.coe_zero,
    filBDeRhamTensorTheta_eq_zero_iff]
  exact ⟨fun h => ⟨x.1.2, h⟩, fun h => h.2⟩

/-- **The inclusion `gr^i D_dR(V) → (ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`** (Fontaine, *Représentations
p-adiques semi-stables*, Astérisque 223, Exposé III, §3.7 p. 142), for `K` finite over `ℚ_p` inside
`ℚ̄_p`: the `ℚ_[p]`-linear map induced by `Fil^i D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}`,
`x ↦ (θᵢ ⊗ V)(x)`, whose kernel is `Fil^{i+1} D_dR(V)` (`Representation.periodsGrLift`). It is
injective (`Representation.deRhamGradedToTwistPeriods_injective`). -/
def deRhamGradedToTwistPeriods (i : ℤ) : ρ.deRhamGraded K i →ₗ[ℚ_[p]] ρ.twistPeriods K i :=
  ρ.periodsGrLift _ _ _ _ _ (deRhamFiltrationToTwistPeriods ρ K i)
    fun x hx => (deRhamFiltrationToTwistPeriods_eq_zero_iff ρ K x).2 hx

/-- The map `gr^i D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}` sends the class of `x ∈ Fil^i D_dR(V)` to
`(θᵢ ⊗ V)(x)`, for `K` finite over `ℚ_p` inside `ℚ̄_p`. -/
@[simp]
theorem deRhamGradedToTwistPeriods_mk (i : ℤ)
    (x : letI := (isField_fixedSubalgebra_galoisBDeRham p K.fixingSubgroup).toField;
      (ρ.deRhamDecreasingFiltration K).Fil i) :
    deRhamGradedToTwistPeriods ρ K i (ρ.periodsGrMk _ _ _ _ _ x) =
      deRhamFiltrationToTwistPeriods ρ K i x :=
  rfl

/-- **`gr^i D_dR(V)` embeds in `(ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`**, for `K` finite over `ℚ_p` inside
`ℚ̄_p`: the map `Representation.deRhamGradedToTwistPeriods` is injective. -/
theorem deRhamGradedToTwistPeriods_injective (i : ℤ) :
    Function.Injective (deRhamGradedToTwistPeriods ρ K i) :=
  periodsGrLift_injective _ _ fun x => (deRhamFiltrationToTwistPeriods_eq_zero_iff ρ K x).1

end Representation

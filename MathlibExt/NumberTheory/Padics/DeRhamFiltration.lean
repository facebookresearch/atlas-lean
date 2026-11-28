/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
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
* `gr^i D_dR(V) = Fil^i D_dR(V) / Fil^{i+1} D_dR(V)` (`Representation.deRhamGraded`),

and show that `gr^i B_dR ≅ ℂ_p(i)` (`PadicComplexInt.grBDeRhamEquiv`) induces an injective map
`gr^i D_dR(V) → (ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}` (`Representation.deRhamGradedToTwistPeriods`), the
inclusion `gr D_dR(V) ⊆ D_HT(V)` of Fontaine, *op. cit.*, §3.7 p. 142, degree by degree.

## Implementation notes

The filtration of `D_dR(V)` and its graded pieces are the general constructions
`Representation.periodsFiltration` and `Representation.periodsGraded` for the filtration of
`B_dR`. As in `MathlibExt.RepresentationTheory.AdmissibleRepresentation`, the actions are abstract
group actions: no topology on `G` is involved.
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
(`Representation.periodsFiltration` for the filtration `PadicComplexInt.filBDeRham`), a subspace
over `B_dR^{G_K} = K` (`PadicComplexInt.deRhamFixedSubalgebraEquiv`). -/
abbrev deRhamFiltration (i : ℤ) :
    Submodule (fixedSubalgebra 𝔹 (galoisBDeRham p) K.fixingSubgroup) (𝔹 ⊗[ℚ_[p]] V) :=
  ρ.periodsFiltration (galoisBDeRham p) K.fixingSubgroup
    (fun i => (filBDeRham p i).restrictScalars ℚ_[p]) (fixedSubalgebra_mul_mem_filBDeRham p K) i

/-- **`gr^i D_dR(V) = Fil^i D_dR(V) / Fil^{i+1} D_dR(V)`**, for `K` finite over `ℚ_p` inside
`ℚ̄_p`: a vector space over `B_dR^{G_K} = K` (`Representation.periodsGraded`). -/
abbrev deRhamGraded (i : ℤ) : Type _ :=
  ρ.periodsGraded (galoisBDeRham p) K.fixingSubgroup
    (fun i => (filBDeRham p i).restrictScalars ℚ_[p]) (fixedSubalgebra_mul_mem_filBDeRham p K) i

/-- `x ∈ Fil^i D_dR(V)` if and only if `x ∈ D_dR(V)` and `x` lies in the image of
`Fil^i B_dR ⊗_{ℚ_p} V`. -/
theorem mem_deRhamFiltration {i : ℤ} {x : 𝔹 ⊗[ℚ_[p]] V} :
    x ∈ ρ.deRhamFiltration K i ↔
      x ∈ ρ.periods (galoisBDeRham p) K.fixingSubgroup ∧ x ∈ filBDeRhamTensor p V i :=
  Iff.rfl

/-- `Fil^i D_dR(V) ⊆ D_dR(V)`. -/
theorem deRhamFiltration_le_periods (i : ℤ) :
    ρ.deRhamFiltration K i ≤ ρ.periods (galoisBDeRham p) K.fixingSubgroup :=
  ρ.periodsFiltration_le_periods _ _ _ _ i

/-- **The filtration of `D_dR(V)` is decreasing.** -/
theorem deRhamFiltration_antitone : Antitone (ρ.deRhamFiltration K) :=
  ρ.periodsFiltration_antitone _ _ _ _ (restrictScalars_filBDeRham_antitone p)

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

/-- **The map `Fil^i D_dR(V) → (ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`** induced by `θᵢ : Fil^i B_dR → ℂ_p(i)`,
`x ↦ θ(t^{-i} x)`: the restriction of `θᵢ ⊗ V` (`PadicComplexInt.filBDeRhamTensorTheta`). -/
def deRhamFiltrationToTwistPeriods (i : ℤ) :
    ρ.deRhamFiltration K i →ₗ[ℚ_[p]] ρ.twistPeriods K i where
  toFun x := ⟨filBDeRhamTensorTheta p V i ⟨x, x.2.2⟩,
    filBDeRhamTensorTheta_mem_twistPeriods ρ K x.2.1 x.2.2⟩
  map_add' x y := Subtype.ext (map_add (filBDeRhamTensorTheta p V i) ⟨_, x.2.2⟩ ⟨_, y.2.2⟩)
  map_smul' c x := Subtype.ext (map_smul (filBDeRhamTensorTheta p V i) c ⟨_, x.2.2⟩)

/-- `deRhamFiltrationToTwistPeriods ρ K i x` is `(θᵢ ⊗ V)(x)`. -/
theorem coe_deRhamFiltrationToTwistPeriods (i : ℤ) (x : ρ.deRhamFiltration K i) :
    (deRhamFiltrationToTwistPeriods ρ K i x : ℂ_[p] ⊗[ℚ_[p]] V) =
      filBDeRhamTensorTheta p V i ⟨x, x.2.2⟩ :=
  rfl

/-- **The kernel of `Fil^i D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}` is `Fil^{i+1} D_dR(V)`.** -/
theorem deRhamFiltrationToTwistPeriods_eq_zero_iff {i : ℤ} (x : ρ.deRhamFiltration K i) :
    deRhamFiltrationToTwistPeriods ρ K i x = 0 ↔
      (x : 𝔹 ⊗[ℚ_[p]] V) ∈ ρ.deRhamFiltration K (i + 1) := by
  rw [← Subtype.coe_inj, coe_deRhamFiltrationToTwistPeriods, ZeroMemClass.coe_zero,
    filBDeRhamTensorTheta_eq_zero_iff]
  exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩

/-- **The inclusion `gr^i D_dR(V) → (ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`** (Fontaine, *Représentations
p-adiques semi-stables*, Astérisque 223, Exposé III, §3.7 p. 142): the `ℚ_[p]`-linear map induced by
`Fil^i D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}`, `x ↦ (θᵢ ⊗ V)(x)`, whose kernel is `Fil^{i+1} D_dR(V)`. It is
injective (`Representation.deRhamGradedToTwistPeriods_injective`). -/
def deRhamGradedToTwistPeriods (i : ℤ) : ρ.deRhamGraded K i →ₗ[ℚ_[p]] ρ.twistPeriods K i :=
  ρ.periodsGradedLift _ _ _ _ (deRhamFiltrationToTwistPeriods ρ K i)
    fun x hx => (deRhamFiltrationToTwistPeriods_eq_zero_iff ρ K x).2 hx

/-- The map `gr^i D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}` sends the class of `x ∈ Fil^i D_dR(V)` to
`(θᵢ ⊗ V)(x)`. -/
@[simp]
theorem deRhamGradedToTwistPeriods_periodsGradedMk (i : ℤ) (x : ρ.deRhamFiltration K i) :
    deRhamGradedToTwistPeriods ρ K i (ρ.periodsGradedMk _ _ _ _ i x) =
      deRhamFiltrationToTwistPeriods ρ K i x :=
  rfl

/-- **`gr^i D_dR(V)` embeds in `(ℂ_p(i) ⊗_{ℚ_p} V)^{G_K}`**: the map
`Representation.deRhamGradedToTwistPeriods` is injective. -/
theorem deRhamGradedToTwistPeriods_injective (i : ℤ) :
    Function.Injective (deRhamGradedToTwistPeriods ρ K i) :=
  periodsGradedLift_injective _ _ fun x => (deRhamFiltrationToTwistPeriods_eq_zero_iff ρ K x).1

end Representation

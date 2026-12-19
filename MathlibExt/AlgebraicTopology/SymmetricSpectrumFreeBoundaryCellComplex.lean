/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumLevelEvaluation
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# A two-step history of free boundary attachments as a relative cell complex over `Fin 3`

The free boundary generator `F_n(∂Δ[m]₊ ⟶ Δ[m]₊)` at spectrum level `n` is the free spectrum
functor applied to the boundary inclusion (`freeBoundaryGenerator`). For two labelled batches of
generators with coproduct maps `φ₁`, `φ₂` (`batchMap`) and attaching maps `g₁`, `g₂`, the chosen
pushouts give the history `X₀ --inl₁--> X₁ --inl₂--> X₂` (`stage₁`, `stage₂`) with connecting map
`inl₁ ≫ inl₂` (`connecting`). The final leg of each cell factors through its generator and the
right leg of its pushout (`cellLeg₁_eq`, `cellLeg₂_eq`).

This history is a Mathlib `RelativeCellComplex` of shape `Fin 3` (`twoStepCellComplex`), with:

* basic cells indexed by `ι₁ ⊕ ι₂` through the two label maps (`cellLabelN`, `cellLabelM`);
* underlying transfinite composition `ofComposableArrows (mk₂ inl₁ inl₂)`, whose root arrow is the
  connecting map (`twoStepCellComplex_root`);
* attachment clauses at `0` and `1` built from the same chosen pushouts and literal coproduct cofans
  (`attach₁`, `attach₂`, with `π = Sum.inl` and `π = Sum.inr`), transported along the identity
  arrow isomorphism that matches the successor in `Fin 3`.

Colimits of symmetric spectra are those of `SymmetricSpectrumLevelEvaluation`. The generator
endpoints are `boundarySource` and `boundaryTarget` below. No new colimit or replacement is
chosen. This is a finite
complex, not a transfinite construction, and no model structure is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits MathlibExt.SpectraSource Simplicial
open HomotopicalAlgebra

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

/-- The source `F_n(∂Δ[m]₊)` of a free boundary generator
(Hovey–Shipley–Smith, *Symmetric spectra*, Definition 3.3.2). -/
abbrev boundarySource (n m : ℕ) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj
    ((SSet.boundary m : (Δ[m] : SSet.{0}).Subcomplex) : SSet.{0})

/-- The target `F_n(Δ[m]₊)` of a free boundary generator
(Hovey–Shipley–Smith, *Symmetric spectra*, Definition 3.3.2). -/
abbrev boundaryTarget (n m : ℕ) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj (Δ[m] : SSet.{0})

/-- The literal free generator `F_n(∂Δ[m]₊ ⟶ Δ[m]₊)` at spectrum level `n`. -/
abbrev freeBoundaryGenerator (n m : ℕ) :
    (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj
        ((SSet.boundary m : (Δ[m] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶
      (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj (Δ[m] : SSet.{0}) :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).map (SSet.boundary m).ι

/-- The coproduct map is compatible with both literal injections. -/
theorem sigma_ι_map {ι : Type} (n m : ι → ℕ) (i : ι) :
    Sigma.ι (fun i => boundarySource (n i) (m i)) i ≫
        _root_.CategoryTheory.Limits.Sigma.map (fun i => freeBoundaryGenerator (n i) (m i)) =
      freeBoundaryGenerator (n i) (m i) ≫ Sigma.ι (fun i => boundaryTarget (n i) (m i)) i := by
  simp

variable {ι₁ ι₂ : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ)

/-- The coproduct map of a batch of free boundary generators. -/
abbrev batchMap {ι : Type} (n m : ι → ℕ) :
    (∐ fun i => boundarySource (n i) (m i)) ⟶ ∐ fun i => boundaryTarget (n i) (m i) :=
  _root_.CategoryTheory.Limits.Sigma.map fun i => freeBoundaryGenerator (n i) (m i)

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ fun i => boundarySource (n₁ i) (m₁ i)) ⟶ X₀)

/-- The first stage `X₁ = pushout g₁ φ₁`. -/
abbrev stage₁ : SymmetricSpectrum := pushout g₁ (batchMap n₁ m₁)

variable (g₂ : (∐ fun i => boundarySource (n₂ i) (m₂ i)) ⟶ stage₁ n₁ m₁ g₁)

/-- The second stage `X₂ = pushout g₂ φ₂`. -/
abbrev stage₂ : SymmetricSpectrum := pushout g₂ (batchMap n₂ m₂)

/-- The connecting stage map `X₀ ⟶ X₂`. -/
abbrev connecting : X₀ ⟶ stage₂ n₁ m₁ n₂ m₂ g₁ g₂ :=
  pushout.inl g₁ (batchMap n₁ m₁) ≫ pushout.inl g₂ (batchMap n₂ m₂)

/-- The final leg of a cell `b` of batch `2`. -/
theorem cellLeg₂_eq (b : ι₂) :
    Sigma.ι (fun i => boundarySource (n₂ i) (m₂ i)) b ≫ g₂ ≫ pushout.inl g₂ (batchMap n₂ m₂) =
      freeBoundaryGenerator (n₂ b) (m₂ b) ≫ Sigma.ι (fun i => boundaryTarget (n₂ i) (m₂ i)) b ≫
        pushout.inr g₂ (batchMap n₂ m₂) := by
  rw [pushout.condition, ← Category.assoc, ← Category.assoc, sigma_ι_map]

/-- The final leg of a cell `a` of batch `1`, through the connecting leg `inl₂`. -/
theorem cellLeg₁_eq (a : ι₁) :
    Sigma.ι (fun i => boundarySource (n₁ i) (m₁ i)) a ≫ g₁ ≫ connecting n₁ m₁ n₂ m₂ g₁ g₂ =
      freeBoundaryGenerator (n₁ a) (m₁ a) ≫ Sigma.ι (fun i => boundaryTarget (n₁ i) (m₁ i)) a ≫
        pushout.inr g₁ (batchMap n₁ m₁) ≫ pushout.inl g₂ (batchMap n₂ m₂) := by
  rw [connecting, ← Category.assoc g₁, pushout.condition, ← Category.assoc, ← Category.assoc,
    sigma_ι_map]
  simp only [Category.assoc]

/-- The level and dimension labels of all cells of both batches. -/
abbrev cellLabelN : ι₁ ⊕ ι₂ → ℕ := Sum.elim n₁ n₂
abbrev cellLabelM : ι₁ ⊕ ι₂ → ℕ := Sum.elim m₁ m₂

/-- The family of basic cells: the free boundary generators of both batches. -/
abbrev cellFamily (_ : Fin 3) (s : ι₁ ⊕ ι₂) :
    boundarySource (cellLabelN n₁ n₂ s) (cellLabelM m₁ m₂ s) ⟶
      boundaryTarget (cellLabelN n₁ n₂ s) (cellLabelM m₁ m₂ s) :=
  freeBoundaryGenerator (cellLabelN n₁ n₂ s) (cellLabelM m₁ m₂ s)

/-- The first attachment clause: the chosen pushout of batch `1`, with the literal cofans. -/
def attach₁ (j : Fin 3) :
    AttachCells.{0} (cellFamily n₁ m₁ n₂ m₂ j) (pushout.inl g₁ (batchMap n₁ m₁)) where
  ι := ι₁
  π := Sum.inl
  cofan₁ := Cofan.mk (∐ fun i => boundarySource (n₁ i) (m₁ i)) (Sigma.ι _)
  cofan₂ := Cofan.mk (∐ fun i => boundaryTarget (n₁ i) (m₁ i)) (Sigma.ι _)
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := batchMap n₁ m₁
  hm i := sigma_ι_map n₁ m₁ i
  g₁ := g₁
  g₂ := pushout.inr g₁ (batchMap n₁ m₁)
  isPushout := IsPushout.of_hasPushout _ _

/-- The second attachment clause: the chosen pushout of batch `2`, with the literal cofans. -/
def attach₂ (j : Fin 3) :
    AttachCells.{0} (cellFamily n₁ m₁ n₂ m₂ j) (pushout.inl g₂ (batchMap n₂ m₂)) where
  ι := ι₂
  π := Sum.inr
  cofan₁ := Cofan.mk (∐ fun i => boundarySource (n₂ i) (m₂ i)) (Sigma.ι _)
  cofan₂ := Cofan.mk (∐ fun i => boundaryTarget (n₂ i) (m₂ i)) (Sigma.ι _)
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := batchMap n₂ m₂
  hm i := sigma_ι_map n₂ m₂ i
  g₁ := g₂
  g₂ := pushout.inr g₂ (batchMap n₂ m₂)
  isPushout := IsPushout.of_hasPushout _ _

/-- The chosen history as composable arrows. -/
abbrev historyArrows : ComposableArrows SymmetricSpectrum 2 :=
  ComposableArrows.mk₂ (pushout.inl g₁ (batchMap n₁ m₁)) (pushout.inl g₂ (batchMap n₂ m₂))

/-- Matching a step `j ≤ k` with the successor step when `Order.succ j = k`. -/
def succArrowIso {C : Type*} [Category C] (F : Fin 3 ⥤ C) {j k : Fin 3} (hjk : j ≤ k)
    (h : Order.succ j = k) :
    Arrow.mk (F.map (homOfLE hjk)) ≅ Arrow.mk (F.map (homOfLE (Order.le_succ j))) := by
  subst h
  exact Iso.refl _

/-- **The two-successor history as a relative cell complex over `Fin 3`.** -/
def twoStepCellComplex :
    RelativeCellComplex.{0} (cellFamily n₁ m₁ n₂ m₂) (historyArrows n₁ m₁ n₂ m₂ g₁ g₂).hom where
  toTransfiniteCompositionOfShape := .ofComposableArrows _
  attachCells j hj := by
    match j with
    | ⟨0, h0⟩ =>
      exact (attach₁ n₁ m₁ n₂ m₂ g₁ _).ofArrowIso
        (Iso.refl _ ≪≫ succArrowIso (historyArrows n₁ m₁ n₂ m₂ g₁ g₂)
          (j := ⟨0, h0⟩) (k := ⟨1, by omega⟩) (Nat.zero_le 1) rfl)
    | ⟨1, h1⟩ =>
      exact (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ _).ofArrowIso
        (Iso.refl _ ≪≫ succArrowIso (historyArrows n₁ m₁ n₂ m₂ g₁ g₂)
          (j := ⟨1, h1⟩) (k := ⟨2, by omega⟩) (Nat.le_succ 1) rfl)
    | ⟨2, h2⟩ => exact (hj fun b _ => Nat.le_of_lt_succ b.isLt).elim
    | ⟨k + 3, hk⟩ => exact absurd hk (by omega)

/-- The root arrow of the complex is the connecting map of the history. -/
theorem twoStepCellComplex_root :
    (historyArrows n₁ m₁ n₂ m₂ g₁ g₂).hom = connecting n₁ m₁ n₂ m₂ g₁ g₂ :=
  rfl

end MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

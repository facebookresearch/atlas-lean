/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.MapFunctorOppositeE
public import MathlibExt.Algebra.Homology.SpectralObject.UnopSuccessor

/-!
# Exact coefficient compatibility of the full opposite spectral-object chart

The original E-window presentations identify the exact coefficient comparison
with the opposite interval-homology chart. Cancelling the actual presentation
isomorphisms gives the full opposite-chart coefficient square on each page.
The full square retains the original spectral-object sequence maps, recipe
and successor-homology comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uI uP

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type uI} [Preorder I] {P : Type uP}
  {c : ℤ → ComplexShape P} {r₀ : ℤ}
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Exact coefficient transport preserves the original homology. -/
local instance chart_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Opposite coefficient transport preserves finite limits by duality. -/
local instance chartOp_preservesFiniteLimits : PreservesFiniteLimits T.op :=
  preservesFiniteLimits_op T

/-- Opposite coefficient transport preserves finite colimits by duality. -/
local instance chartOp_preservesFiniteColimits : PreservesFiniteColimits T.op :=
  preservesFiniteColimits_op T

/-- The same opposite exact coefficient functor preserves homology. -/
local instance chartOp_preservesHomology : T.op.PreservesHomology :=
  ((Functor.exact_tfae T.op).out 4 3).mp ⟨inferInstance, inferInstance⟩

variable (data : SpectralSequenceDataCore I c r₀)
  (X : SpectralObject C I) [X.HasSpectralSequence data]

/-- Exact transport of the opposite page chart agrees with the chart of the
mapped object and the opposite original coefficient comparison. All maps use
the original E-window presentations. -/
theorem mapSpectralObject_opPageChart (r : ℤ) (hr : r₀ ≤ r) (pq : P) :
    ((T.op.mapSpectralObjectSpectralSequencePageIso X.op data.op r hr).hom.f pq ≫
        (opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom) ≫
          ((T.mapSpectralObjectSpectralSequencePageIso X data r hr).hom.f pq).op =
      T.op.map (opSpectralSequencePageXIso data X r hr pq).hom := by
  let i₀ := data.i₀ r pq hr
  let i₁ := data.i₁ pq
  let i₂ := data.i₂ pq
  let i₃ := data.i₃ r pq hr
  let n := data.deg pq
  let f₁ : i₀ ⟶ i₁ := homOfLE (data.le₀₁ r pq hr)
  let f₂ : i₁ ⟶ i₂ := homOfLE (data.le₁₂ pq)
  let f₃ : i₂ ⟶ i₃ := homOfLE (data.le₂₃ r pq hr)
  let h₁ : n - 1 + 1 = n := by omega
  let h₂ : n + 1 = n + 1 := rfl
  let pX := X.spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃
    rfl rfl rfl rfl (n - 1) n (n + 1) rfl h₁ h₂
  let pY := (T.mapSpectralObject X).spectralSequencePageXIso data r hr pq i₀ i₁ i₂ i₃
    rfl rfl rfl rfl (n - 1) n (n + 1) rfl h₁ h₂
  let pX' := X.op.spectralSequencePageXIso data.op r hr pq
    (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
    rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  let pY' := (T.mapSpectralObject X).op.spectralSequencePageXIso data.op r hr pq
    (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
    rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  let eX := opEIso f₁ f₂ f₃ (n - 1) n (n + 1) h₁ h₂ X
  let eY := opEIso f₁ f₂ f₃ (n - 1) n (n + 1) h₁ h₂ (T.mapSpectralObject X)
  let a := (T.mapSpectralObjectSpectralSequencePageIso X data r hr).hom.f pq
  let b := (T.op.mapSpectralObjectSpectralSequencePageIso X.op data.op r hr).hom.f pq
  let k := mapFunctorEIso X T f₁ f₂ f₃ (n - 1) n (n + 1) h₁ h₂
  let k' := mapFunctorEIso X.op T.op
    ((orderDualEquivalence I).inverse.map f₃.op)
    ((orderDualEquivalence I).inverse.map f₂.op)
    ((orderDualEquivalence I).inverse.map f₁.op)
    (-(n + 1)) (-n) (-(n - 1)) (by omega) (by omega)
  have ha : a ≫ pY.hom = T.map pX.hom ≫ k.inv :=
    T.mapSpectralObjectSpectralSequencePageIso_presented X data r hr pq
      i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl h₁ h₂
  have hb : b ≫ pY'.hom = T.op.map pX'.hom ≫ k'.inv :=
    T.op.mapSpectralObjectSpectralSequencePageIso_presented X.op data.op r hr pq
      (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
      rfl rfl rfl rfl (-(n + 1)) (-n) (-(n - 1)) rfl (by omega) (by omega)
  have hx : (opSpectralSequencePageXIso data X r hr pq).hom ≫ pX.inv.op =
      pX'.hom ≫ eX.hom :=
    opSpectralSequencePageXIso_presented data X r hr pq
      i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl h₁ h₂
  have hy : (opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom ≫ pY.inv.op =
      pY'.hom ≫ eY.hom :=
    opSpectralSequencePageXIso_presented data (T.mapSpectralObject X) r hr pq
      i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl h₁ h₂
  have ha' : T.map pX.inv ≫ a = k.inv ≫ pY.inv := by
    apply (cancel_mono pY.hom).1
    calc
      (T.map pX.inv ≫ a) ≫ pY.hom = T.map pX.inv ≫ (a ≫ pY.hom) := Category.assoc _ _ _
      _ = T.map pX.inv ≫ (T.map pX.hom ≫ k.inv) := by rw [ha]
      _ = k.inv := by
        rw [← Category.assoc, ← T.map_comp, pX.inv_hom_id, T.map_id, Category.id_comp]
      _ = (k.inv ≫ pY.inv) ≫ pY.hom := by
        rw [Category.assoc, pY.inv_hom_id, Category.comp_id]
  have hk : k'.inv ≫ (eY.hom ≫ k.inv.op) = T.op.map eX.hom := by
    rw [← mapFunctorEIso_op_comparison T f₁ f₂ f₃ (n - 1) n (n + 1) h₁ h₂ X,
      Iso.inv_hom_id_assoc]
  apply (cancel_mono (T.op.map pX.inv.op)).1
  change (((b ≫ (opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom) ≫
      a.op) ≫ T.op.map pX.inv.op) =
    T.op.map (opSpectralSequencePageXIso data X r hr pq).hom ≫ T.op.map pX.inv.op
  calc
    (((b ≫ (opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom) ≫
        a.op) ≫ T.op.map pX.inv.op) =
      b ≫ ((opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom ≫
        ((T.map pX.inv ≫ a).op)) := by simp only [Category.assoc, op_comp]
    _ = b ≫ ((opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom ≫
        (pY.inv.op ≫ k.inv.op)) := by rw [ha', op_comp]
    _ = (b ≫ pY'.hom) ≫ (eY.hom ≫ k.inv.op) := by
      simpa only [Category.assoc] using congrArg (fun f => b ≫ f ≫ k.inv.op) hy
    _ = (T.op.map pX'.hom ≫ k'.inv) ≫ (eY.hom ≫ k.inv.op) := by rw [hb]
    _ = T.op.map pX'.hom ≫ T.op.map eX.hom := by rw [Category.assoc, hk]
    _ = T.op.map ((opSpectralSequencePageXIso data X r hr pq).hom ≫ pX.inv.op) := by
      rw [← T.op.map_comp, ← hx]
    _ = T.op.map (opSpectralSequencePageXIso data X r hr pq).hom ≫ T.op.map pX.inv.op :=
      T.op.map_comp _ _

/-- The actual full opposite chart commutes with exact coefficient transport.
Both sides are composites of the original full sequence maps and retain their
native successor-homology equations. -/
theorem mapSpectralObject_opFullChart :
    ((T.op.mapSpectralObjectSpectralSequenceIso X.op data.op).hom ≫
        (opSpectralSequenceIso data (T.mapSpectralObject X)).hom) ≫
          SpectralSequence.opMap ((T.mapSpectralObjectSpectralSequenceIso X data).hom) =
      T.op.mapSpectralSequenceHom ((opSpectralSequenceIso data X).hom) ≫
        (Functor.mapSpectralSequenceOpIso T (X.spectralSequence data)).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext pq
  change ((T.op.mapSpectralObjectSpectralSequencePageIso X.op data.op r hr).hom.f pq ≫
      (opSpectralSequencePageXIso data (T.mapSpectralObject X) r hr pq).hom) ≫
        ((T.mapSpectralObjectSpectralSequencePageIso X data r hr).hom.f pq).op =
    T.op.map (opSpectralSequencePageXIso data X r hr pq).hom ≫ 𝟙 _
  rw [Category.comp_id]
  exact mapSpectralObject_opPageChart T data X r hr pq

end CategoryTheory.Abelian.SpectralObject

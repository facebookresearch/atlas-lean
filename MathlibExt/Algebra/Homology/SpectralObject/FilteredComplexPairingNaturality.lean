/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing
public import MathlibExt.CategoryTheory.Monoidal.PairingDescentCoherence
public import MathlibExt.Algebra.Homology.SpectralSequencePairingNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# Target naturality of genuine filtered multiplication

Postcomposing an actual tensor-chain multiplication by a map of filtered output complexes
preserves its filtration condition. The finite-cut lifts and interval quotient products
commute with that map. These conclusions follow from the global multiplication and the
chain-map naturality square; no interval product or product-compatibility law is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  (F G H H' : EInt ⥤ CochainComplex C ℤ)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- A filtered output map preserves the actual filtration condition of a global multiplication. -/
theorem MultiplicationPreservesFiltration.postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H') :
    MultiplicationPreservesFiltration F G H' (μ ≫ γ.app ⊤) := by
  intro a b
  let h := homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)
  have hf := finiteMultiply_comp F G H hH μ hμ a b
  have hn := γ.naturality h
  change (HomologicalComplex.tensorHom
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ≫
      (μ ≫ γ.app ⊤)) ≫ cokernel.π (H'.map h) = 0
  have hfpost := congrArg (fun f => f ≫ γ.app ⊤ ≫ cokernel.π (H'.map h)) hf
  have hnpost := congrArg (fun f => finiteMultiply F G H hH μ hμ a b ≫
    f ≫ cokernel.π (H'.map h)) hn
  calc
    _ = finiteMultiply F G H hH μ hμ a b ≫ H.map h ≫
        γ.app ⊤ ≫ cokernel.π (H'.map h) := by
      simpa only [Category.assoc] using hfpost.symm
    _ = finiteMultiply F G H hH μ hμ a b ≫ γ.app ((a + b : ℤ) : EInt) ≫
        H'.map h ≫ cokernel.π (H'.map h) := by
      simpa only [Category.assoc] using hnpost
    _ = 0 := by
      simp only [Category.assoc, cokernel.condition, CategoryTheory.Limits.comp_zero]

/-- Finite-cut multiplication lifts commute with an actual filtered output transformation. -/
@[reassoc]
theorem finiteMultiply_postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H') (a b : ℤ) :
    finiteMultiply F G H hH μ hμ a b ≫ γ.app ((a + b : ℤ) : EInt) =
      finiteMultiply F G H' hH' (μ ≫ γ.app ⊤)
        (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ) a b := by
  let h := homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)
  let _ : Mono (H'.map h) := hH' h
  apply (cancel_mono (H'.map h)).1
  have hn := γ.naturality h
  rw [Category.assoc, ← hn, ← Category.assoc,
    finiteMultiply_comp F G H hH μ hμ a b]
  exact (Category.assoc _ _ _).trans
    (finiteMultiply_comp F G H' hH' (μ ≫ γ.app ⊤)
      (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ) a b).symm

/-- Raw products commute with the canonical interval quotient map of a filtered output map. -/
@[reassoc]
theorem rawIntervalMultiply_postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H')
    (b d s t : ℤ) (hst : s ≤ t) (hupper : b + d ≤ t) :
    rawIntervalMultiply F G H hH μ hμ b d s t hst hupper ≫
      (NatTrans.app (intervalQuotientNatTrans γ)
        (ComposableArrows.mk₁ (homOfLE
          (Iff.mpr WithBotTop.coe_le_coe hst : (s : EInt) ≤ (t : EInt))))) =
      rawIntervalMultiply F G H' hH' (μ ≫ γ.app ⊤)
        (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ) b d s t hst hupper := by
  let u := homOfLE (show ((b + d : ℤ) : EInt) ≤ (t : EInt) by simpa using hupper)
  let S := ComposableArrows.mk₁
    (homOfLE (show (s : EInt) ≤ (t : EInt) by simpa using hst))
  have hq := intervalQuotientNatTrans_π γ S
  have hn := γ.naturality u
  have hf := finiteMultiply_postcompose F G H H' hH hH' μ hμ γ b d
  have hqpost := congrArg (fun f => finiteMultiply F G H hH μ hμ b d ≫ H.map u ≫ f) hq
  have hnpost := congrArg (fun f => finiteMultiply F G H hH μ hμ b d ≫
    f ≫ intervalComplexπ H' s t hst) hn
  have hfpost := congrArg (fun f => f ≫ H'.map u ≫ intervalComplexπ H' s t hst) hf
  calc
    _ = finiteMultiply F G H hH μ hμ b d ≫ H.map u ≫
        γ.app (t : EInt) ≫ intervalComplexπ H' s t hst := by
      simpa only [rawIntervalMultiply, intervalComplexπ, S, u, Category.assoc] using hqpost
    _ = finiteMultiply F G H hH μ hμ b d ≫ γ.app ((b + d : ℤ) : EInt) ≫
        H'.map u ≫ intervalComplexπ H' s t hst := by
      simpa only [Category.assoc] using hnpost
    _ = finiteMultiply F G H' hH' (μ ≫ γ.app ⊤)
        (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ) b d ≫
        H'.map u ≫ intervalComplexπ H' s t hst := by
      simpa only [Category.assoc] using hfpost
    _ = _ := rfl

/-- Degree components of raw interval products commute with the actual output quotient map. -/
@[reassoc]
theorem rawIntervalComponent_postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H')
    (b d s t : ℤ) (hst : s ≤ t) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    rawIntervalComponent F G H hH μ hμ b d s t hst hupper n m k hnm ≫
      (NatTrans.app (intervalQuotientNatTrans γ)
        (ComposableArrows.mk₁ (homOfLE
          (Iff.mpr WithBotTop.coe_le_coe hst : (s : EInt) ≤ (t : EInt))))).f k =
    rawIntervalComponent F G H' hH' (μ ≫ γ.app ⊤)
      (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ) b d s t hst hupper
        n m k hnm := by
  have h := HomologicalComplex.congr_hom
    (rawIntervalMultiply_postcompose F G H H' hH hH' μ hμ γ b d s t hst hupper) k
  dsimp only [rawIntervalComponent]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun f => HomologicalComplex.ιTensorObj
      (F.obj (b : EInt)) (G.obj (d : EInt)) n m k hnm ≫ f) h)

section Descent

variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]


private instance tensorLeft_preservesEpimorphisms (A : C) :
    (tensorLeft A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorLeft A)

private instance tensorRight_preservesEpimorphisms (A : C) :
    (tensorRight A).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorRight A)

/-- Quotient-degree products commute with the output map, derived by the actual epic
representative projections rather than assumed product compatibility. -/
@[reassoc]
theorem intervalComponentProduct_postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H')
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    intervalComponentProduct F G H hH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫ (NatTrans.app (intervalQuotientNatTrans γ)
        (ComposableArrows.mk₁ (homOfLE
          (Iff.mpr WithBotTop.coe_le_coe hst : (s : EInt) ≤ (t : EInt))))).f k =
    intervalComponentProduct F G H' hH' (μ ≫ γ.app ⊤)
      (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ) a b c d s t
        hab hcd hst hleft hright hupper n m k hnm := by
  let _ := intervalComponent_π_tensor_epi F G a b c d hab hcd n m
  apply (cancel_epi ((intervalComplexπ F a b hab).f n ⊗ₘ
    (intervalComplexπ G c d hcd).f m)).1
  rw [← Category.assoc, intervalComponentProduct_π F G H hH μ hμ]
  rw [intervalComponentProduct_π F G H' hH' (μ ≫ γ.app ⊤)]
  exact rawIntervalComponent_postcompose F G H H' hH hH' μ hμ γ b d s t hst hupper n m k hnm

/-- Constructed cycle products commute with the actual filtered output map. -/
@[reassoc]
theorem intervalCyclesProduct_postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H')
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    intervalCyclesProduct F G H hH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        HomologicalComplex.cyclesMap (NatTrans.app (intervalQuotientNatTrans γ)
        (ComposableArrows.mk₁ (homOfLE
          (Iff.mpr WithBotTop.coe_le_coe hst : (s : EInt) ≤ (t : EInt))))) k =
    intervalCyclesProduct F G H' hH' (μ ≫ γ.app ⊤)
      (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ)
        a b c d s t hab hcd hst hleft hright hupper n m k hnm := by
  apply (cancel_mono ((intervalComplex H' s t hst).iCycles k)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, intervalCyclesProduct_i F G H hH μ hμ,
    intervalCyclesProduct_i F G H' hH' (μ ≫ γ.app ⊤)]
  rw [Category.assoc, intervalComponentProduct_postcompose
    F G H H' hH hH' μ hμ γ a b c d s t hab hcd hst hleft hright hupper n m k hnm]

/-- Constructed interval homology products commute with the actual filtered output map. -/
@[reassoc]
theorem intervalHomologyProduct_postcompose
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H')
    (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)
    (n m k : ℤ) (hnm : n + m = k) :
    intervalHomologyProduct F G H hH μ hμ a b c d s t
      hab hcd hst hleft hright hupper n m k hnm ≫
        HomologicalComplex.homologyMap (NatTrans.app (intervalQuotientNatTrans γ)
        (ComposableArrows.mk₁ (homOfLE
          (Iff.mpr WithBotTop.coe_le_coe hst : (s : EInt) ≤ (t : EInt))))) k =
    intervalHomologyProduct F G H' hH' (μ ≫ γ.app ⊤)
      (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ)
        a b c d s t hab hcd hst hleft hright hupper n m k hnm := by
  let _ : Epi ((intervalComplex F a b hab).homologyπ n ⊗ₘ
      (intervalComplex G c d hcd).homologyπ m) :=
    epi_tensorHom_of_preservesEpimorphisms
  apply (cancel_epi ((intervalComplex F a b hab).homologyπ n ⊗ₘ
    (intervalComplex G c d hcd).homologyπ m)).1
  rw [← Category.assoc, intervalHomologyProduct_π F G H hH μ hμ,
    intervalHomologyProduct_π F G H' hH' (μ ≫ γ.app ⊤)]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, intervalCyclesProduct_postcompose
      F G H H' hH hH' μ hμ γ a b c d s t hab hcd hst hleft hright hupper n m k hnm]

/-- Postcomposing a genuine global multiplication gives compatible constructed interval
pairings. Product compatibility is a conclusion of the actual filtered chain map. -/
theorem intervalPairing_postcompose_compatible
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) (γ : H ⟶ H') :
    (intervalPairingOfFilteredMultiplication F G H hF hG hH μ hμ).IsCompatible
      (intervalPairingOfFilteredMultiplication F G H' hF hG hH' (μ ≫ γ.app ⊤)
        (MultiplicationPreservesFiltration.postcompose F G H H' hH μ hμ γ))
      (𝟙 _) (𝟙 _) (ofMonicComplexDiagramMap hH hH' γ) := by
  intro n m k a b c d s t hnm hab hcd hst hleft hright hupper
  simp only [IntervalPairing.IsCompatible, Hom.intervalComponent,
    id_hom, NatTrans.id_app, id_tensorHom_id, Category.id_comp,
    intervalPairingOfFilteredMultiplication_pair, ofMonicComplexDiagramMap_hom_app]
  exact (intervalHomologyProduct_postcompose F G H H' hH hH' μ hμ γ
    a b c d s t hab hcd hst hleft hright hupper n m k hnm).symm

end Descent

end CategoryTheory.Abelian.SpectralObject

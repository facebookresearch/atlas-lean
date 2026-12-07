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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Cohomology
public import MathlibExt.Algebra.Homology.FilteredDGPairing.PageEdges

/-!
# Relative DG products and their native page edges

The constructed quotient-component product of a filtered DG pairing is
itself a degreewise DG pairing on the three interval complexes. Its
Leibniz equation is the equation already obtained by tensor-cokernel
descent from the total cochain map.

The cycle product and cohomology product of that relative DG pairing
agree literally with the existing interval products. The cycle
comparison is detected by the output kernel inclusion, and the
cohomology comparison by the tensor of the two class projections.
Thus the native page representative square can be read as a square of
relative DG cohomology products. No new quotient or spectral-sequence
construction is introduced.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]
  (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
  (a b c d s t : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
  (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t)

/-- Output-degree transport for the existing quotient-component product. -/
theorem relativeComponent_transport (n m k : ℤ) (hnm : n + m = k) :
    intervalComponentProduct F G H hH D.toTensorMap D.preservesFiltration
      a b c d s t hab hcd hst hleft hright hupper n m k hnm =
    intervalComponentProduct F G H hH D.toTensorMap D.preservesFiltration
      a b c d s t hab hcd hst hleft hright hupper n m (n + m) rfl ≫
      ((intervalComplex H s t hst).XIsoOfEq hnm).hom := by
  subst k
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.comp_id]

/-- The existing interval-component product gives DG data on the three quotient complexes. -/
def relativePairing : Degreewise (intervalComplex F a b hab) (intervalComplex G c d hcd)
    (intervalComplex H s t hst) where
  pair n m := intervalComponentProduct F G H hH D.toTensorMap D.preservesFiltration
    a b c d s t hab hcd hst hleft hright hupper n m (n + m) rfl
  leibniz n m := by
    have he := intervalComponentProduct_leibniz F G H hH D.toTensorMap D.preservesFiltration
      a b c d s t hab hcd hst hleft hright hupper n m (n + m) rfl
    rw [D.relativeComponent_transport hH a b c d s t hab hcd hst hleft hright hupper
        (n + 1) m (n + m + 1) (by omega),
      D.relativeComponent_transport hH a b c d s t hab hcd hst hleft hright hupper
        n (m + 1) (n + m + 1) (by omega)] at he
    simpa only [Category.assoc] using he

/-- The relative DG pairing retains the exact original quotient-component map. -/
@[simp]
theorem relativePairing_pairAt (n m k : ℤ) (hnm : n + m = k) :
    (D.relativePairing hH a b c d s t hab hcd hst hleft hright hupper).pairAt n m k hnm =
      intervalComponentProduct F G H hH D.toTensorMap D.preservesFiltration
        a b c d s t hab hcd hst hleft hright hupper n m k hnm := by
  subst k
  rw [Degreewise.pairAt_sum]
  rfl

/-- The relative DG cycle product is the existing interval cycle lift. -/
theorem relativePairing_cycleProductAt (n m k : ℤ) (hnm : n + m = k) :
    (D.relativePairing hH a b c d s t hab hcd hst hleft hright hupper).cycleProductAt n m k hnm =
      intervalCyclesProduct F G H hH D.toTensorMap D.preservesFiltration
        a b c d s t hab hcd hst hleft hright hupper n m k hnm := by
  apply (cancel_mono ((intervalComplex H s t hst).iCycles k)).1
  rw [Degreewise.cycleProductAt_i, relativePairing_pairAt, intervalCyclesProduct_i]

/-- The relative DG cohomology product is the existing interval cohomology product. -/
theorem relativePairing_homologyProductAt (n m k : ℤ) (hnm : n + m = k) :
    (D.relativePairing hH a b c d s t hab hcd hst hleft hright hupper).homologyProductAt n m k hnm =
      intervalHomologyProduct F G H hH D.toTensorMap D.preservesFiltration
        a b c d s t hab hcd hst hleft hright hupper n m k hnm := by
  apply HomologicalComplex.tensor_homologyπ_hom_ext (intervalComplex F a b hab) (n - 1) n
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n - 1) n by
      change (n - 1) + 1 = n
      omega)) (intervalComplex G c d hcd) (m - 1) m
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (m - 1) m by
      change (m - 1) + 1 = m
      omega))
  rw [Degreewise.homologyProductAt_π, relativePairing_cycleProductAt,
    intervalHomologyProduct_π]

end HomologicalComplex.DGCochainPairing.Filtered

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

/-- The native page product commutes with the relative DG cohomology representative maps. -/
@[reassoc]
theorem nativePage_relativeProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (r : ℤ) (hr : 1 ≤ r) (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b s : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hs : s = -t.1)
    (hnm : n + m = k) (hab : a + b = s) :
    (PairingEdges.intervalToPageAt (ofMonicComplexDiagram F hF) r hr pq n a hn ha ⊗ₘ
      PairingEdges.intervalToPageAt (ofMonicComplexDiagram G hG) r hr pq' m b hm hb) ≫
        (D.intervalPairing hF hG hH).pagePairTo r hr pq pq' t ht =
      (D.relativePairing hH (a - r) a (b - r) b (s - r) s
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).homologyProductAt
          n m k hnm ≫
        PairingEdges.intervalToPageAt (ofMonicComplexDiagram H hH) r hr t k s hk hs := by
  rw [PairingEdges.intervalToPageAt_pair, intervalPairing_pair,
    relativePairing_homologyProductAt]

end HomologicalComplex.DGCochainPairing.Filtered

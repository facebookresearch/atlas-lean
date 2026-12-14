/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Ordinary sheaf coefficients in the actual compact-support Ind category

The ordinary-to-Ind realization is the restricted Yoneda presheaf on the
original compact-support category. Its ind-object property is a separate
source construction. The lift uses the native Ind equivalence, keeping
every ordinary sheaf morphism. Tensor is the sheafification of the actual
pointwise module tensor, rather than an unspecified sheaf operation.

Given a compact-sheaf source, sheafification, and compactness of the ordinary tensor on
compact generators, the Ind tensor extends those generators along the pair of Yoneda
embeddings using the product of the small filtered presentations of the two Ind objects.

## References

* Masaki Kashiwara and Pierre Schapira, *Ind-sheaves*, Astérisque 271 (2001),
  Definition 4.2.1 (p. 55), defines internal tensor by taking the filtered colimit
  of the tensors of pairs of generators.
* Andrea D’Agnolo and Masaki Kashiwara, *Riemann-Hilbert correspondence for holonomic
  D-modules*, Publications Mathématiques de l’IHÉS 123 (2016), pp. 69–197,
  §2.2 (pp. 75–78) and Definition 3.3.1 (p. 90).
* The transport from presheaf comma categories uses the same equivalences as
  `hasPointwiseLeftKanExtension_ind_yoneda` in
  `MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageSource`.

Native sheafification, tensor and Ind equivalences are from
Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679
(Apache2.0; Markus Himmel, Joël Riou and the Mathlib contributors).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open TopologicalSpace
open CompactSupportIndSheaves

section

variable (k : Type) [Field k] (X : TopCat.{0})

/-- Restricted Yoneda uses actual maps from every original compact sheaf. -/
def ordinaryRealization : OrdinarySheaf k X ⥤ (CompactSheaf k X)ᵒᵖ ⥤ Type :=
  yoneda ⋙
    (Functor.whiskeringLeft (CompactSheaf k X)ᵒᵖ (OrdinarySheaf k X)ᵒᵖ Type).obj
      (IsCompactSupported k X).ι.op

/-- The sole construction input is the Ind property of that prescribed presheaf. -/
structure OrdinaryIndSource : Prop where
  isInd : ∀ F : OrdinarySheaf k X, IsIndObject ((ordinaryRealization k X).obj F)

/-- The actual ordinary-sheaf embedding in the native compact-support Ind category. -/
def ordinaryToInd (S : OrdinaryIndSource k X) : OrdinarySheaf k X ⥤ IndSheaf k X :=
  ObjectProperty.lift (IsIndObject (C := CompactSheaf k X))
    (ordinaryRealization k X) S.isInd ⋙ (Ind.equivalence (CompactSheaf k X)).inverse

/-- All original compact-generator maps, viewed as ordinary sheaf maps. -/
def compactAsOrdinary : CompactSheaf k X ⥤ OrdinarySheaf k X :=
  (IsCompactSupported k X).ι

/-- **Additivity of the compact inclusion.** The inclusion of compactly supported sheaves of
$k$-modules into ordinary sheaves preserves the sum of morphisms. -/
theorem compactAsOrdinary_additive : (compactAsOrdinary k X).Additive := ⟨rfl⟩

variable [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]

/-- Ordinary tensor is fixed by the actual pointwise module tensor and sheafification. -/
def ordinaryTensor : OrdinarySheaf k X × OrdinarySheaf k X ⥤ OrdinarySheaf k X :=
  ((TopCat.Sheaf.forget (ModuleCat.{0} k) X).prod
    (TopCat.Sheaf.forget (ModuleCat.{0} k) X)) ⋙
    tensor ((TopologicalSpace.Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)

/-- **Vanishing of tensor stalks.** For sheaves of `k`-modules on `X` admitting
sheafification, the stalk of their ordinary tensor vanishes exactly when the stalk
of their pointwise presheaf tensor vanishes at the same point. -/
theorem ordinaryTensor_stalk_isZero_iff (F G : OrdinarySheaf k X) (x : X) :
    IsZero (((ordinaryTensor k X).obj (F, G)).presheaf.stalk x) ↔
      IsZero (TopCat.Presheaf.stalk (F.presheaf ⊗ G.presheaf :
        (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) x) := by
  let P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k := F.presheaf ⊗ G.presheaf
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map
    (toSheafify (Opens.grothendieckTopology X) P)
  have : IsIso f :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) P
  exact ⟨fun h ↦ h.of_iso (asIso f), fun h ↦ h.of_iso (asIso f).symm⟩

/-- Compactness refers to that same ordinary tensor, on every pair of compact generators. -/
structure CompactTensorSource : Prop where
  compact : ∀ F G : CompactSheaf k X,
    IsCompactSupported k X ((ordinaryTensor k X).obj (F.obj, G.obj))

/-- Tensor of compact generators retains the native tensor on objects and maps. -/
def compactTensor (S : CompactTensorSource k X) :
    CompactSheaf k X × CompactSheaf k X ⥤ CompactSheaf k X where
  obj FG := ⟨(ordinaryTensor k X).obj (FG.1.obj, FG.2.obj), S.compact FG.1 FG.2⟩
  map fg := ObjectProperty.homMk ((ordinaryTensor k X).map (fg.1.hom, fg.2.hom))
  map_id FG := by
    apply ObjectProperty.hom_ext
    exact (ordinaryTensor k X).map_id (FG.1.obj, FG.2.obj)
  map_comp {F G H} fg gh := by
    apply ObjectProperty.hom_ext
    exact (ordinaryTensor k X).map_comp
      (X := (F.1.obj, F.2.obj)) (Y := (G.1.obj, G.2.obj)) (Z := (H.1.obj, H.2.obj))
      (fg.1.hom, fg.2.hom) (gh.1.hom, gh.2.hom)

/-- The exact generator bifunctor whose native Kan extension defines Ind tensor. -/
def tensorGenerators (S : CompactTensorSource k X) :
    CompactSheaf k X × CompactSheaf k X ⥤ IndSheaf k X :=
  compactTensor k X S ⋙ Ind.yoneda

/-- The two native compact-Yoneda embeddings. -/
def compactYonedaPair :
    CompactSheaf k X × CompactSheaf k X ⥤ IndSheaf k X × IndSheaf k X :=
  (Ind.yoneda : CompactSheaf k X ⥤ IndSheaf k X).prod
    (Ind.yoneda : CompactSheaf k X ⥤ IndSheaf k X)

/-- Existence concerns only the prescribed compact-Yoneda tensor extension. -/
structure IndTensorSource (S : CompactTensorSource k X) : Prop where
  hasKan : (compactYonedaPair k X).HasLeftKanExtension
    (tensorGenerators k X S)

/-- Ind tensor is the actual compact-Yoneda left Kan extension. -/
def indTensor (S : CompactTensorSource k X) (D : IndTensorSource k X S) :
    IndSheaf k X × IndSheaf k X ⥤ IndSheaf k X :=
  letI := D.hasKan
  (compactYonedaPair k X).leftKanExtension
    (tensorGenerators k X S)

/-- Its native unit fixes the compact-generator normalization on every tensor map. -/
def tensorGeneratorUnit (S : CompactTensorSource k X) (D : IndTensorSource k X S) :
    tensorGenerators k X S ⟶
      compactYonedaPair k X ⋙ indTensor k X S D :=
  letI := D.hasKan
  (compactYonedaPair k X).leftKanExtensionUnit
    (tensorGenerators k X S)

end

/-- Let `k` be a field and `X` a topological space with `CompactSheafSource k X` and
sheafification of presheaves of `k`-modules on `X`. If the ordinary tensor `ordinaryTensor k X`
of any two compact generators is again compactly supported (the hypothesis `S`), then the
generator bifunctor `tensorGenerators k X S` admits a left Kan extension along the pair of
compact Yoneda embeddings `compactYonedaPair k X`. -/
theorem actual_ind_tensor_source (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) : IndTensorSource k X S := by
  have h : (compactYonedaPair k X).HasPointwiseLeftKanExtension (tensorGenerators k X S) := by
    rintro ⟨A, B⟩
    let Y : CompactSheaf k X ⥤ IndSheaf k X := Ind.yoneda
    -- The inclusion into presheaves identifies each Yoneda comma category with the
    -- one containing the chosen filtered presentation.
    let e (Z : IndSheaf k X) :=
      (CostructuredArrow.post Y (Ind.inclusion (CompactSheaf k X)) Z).asEquivalence.trans
        (CostructuredArrow.mapNatIso Ind.yonedaCompInclusion)
    let lift (Z : IndSheaf k X) := Z.presentation.toCostructuredArrow ⋙ (e Z).inverse
    let hLift (Z : IndSheaf k X) : (lift Z).Final := by
      dsimp only [lift]
      infer_instance
    let q := (CostructuredArrow.prodEquivalence Y Y A B).inverse
    let F := ((lift A).prod (lift B)) ⋙ q
    let hF : F.Final := by
      dsimp only [F, q]
      infer_instance
    change HasColimit (CostructuredArrow.proj (Y.prod Y) (A, B) ⋙ tensorGenerators k X S)
    exact Functor.Final.hasColimit_of_comp F
  exact ⟨inferInstance⟩

end MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels

/-
Released under Apache 2.0 license.

The finite-truncation proof is adapted from AxiomMath/Stacks,
`StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean`,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Computing the bounded-below right-derived functor by acyclic complexes

A bounded-below complex whose terms compute the right-derived functor as
single objects computes that functor as a complex. The comparison is the
actual native unit. The proof first handles a finite interval by its
degreewise-split truncation triangles, then uses a tail above each tested
cohomological degree. Both the plain and the derived tails have the required
lower bound.

The single-object condition here is stated explicitly in terms of the actual
unit. For a left-exact functor it is converted to the usual vanishing of
positive right-derived functors by the singleton comparison; the composite
Grothendieck construction uses that usual vanishing condition.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Category Limits Pretriangulated HomologicalComplex ComplexShape

namespace RightDerivedFunctorPlusAcyclicComplex

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

private abbrev hObj (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) :
    HomotopyCategory.Plus C :=
  (HomotopyCategory.Plus.quotient C).obj ⟨K, hK⟩

private abbrev Φ := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
private abbrev RΦ := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
private abbrev α : Φ F ⟶ RΦ F := F.rightDerivedFunctorPlusUnith

private abbrev SingleComputes (A : C) : Prop :=
  IsIso ((α F).app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))

private lemma isZero_stupidTrunc_of_isZero (K : CochainComplex C ℤ)
    {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (ComplexShape.up ℤ))
    [e.IsRelIff] (i : ℤ) (hi : IsZero (K.X i)) :
    IsZero ((K.stupidTrunc e).X i) := by
  by_cases h : ∃ j, e.f j = i
  · obtain ⟨j, hj⟩ := h
    exact hi.of_iso (K.stupidTruncXIso e hj)
  · exact K.isZero_stupidTrunc_X e i (by simpa using h)

private def truncationShortComplex (K : CochainComplex C ℤ) (n : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (K.ιStupidTrunc (embeddingUpIntGE (n + 1)))
    (K.πStupidTrunc (embeddingUpIntLE n)) (by
      ext i
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      by_cases hi : ∃ j : ℕ, (embeddingUpIntGE (n + 1)).f j = i
      · obtain ⟨j, hj⟩ := hi
        refine (K.isZero_stupidTrunc_X (embeddingUpIntLE n) i ?_).eq_of_tgt _ _
        rw [notMem_range_embeddingUpIntLE_iff, ← hj, embeddingUpIntGE_f]
        omega
      · exact (K.isZero_stupidTrunc_X (embeddingUpIntGE (n + 1)) i
          (by simpa using hi)).eq_of_src _ _)

private def truncationSplitting (K : CochainComplex C ℤ) (n i : ℤ) :
    ((truncationShortComplex K n).map (HomologicalComplex.eval C _ i)).Splitting := by
  by_cases h : n < i
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _
      (K.isIso_ιStupidTrunc_f (embeddingUpIntGE (n + 1))
        (i := (i - (n + 1)).toNat) (by rw [embeddingUpIntGE_f]; omega))
      (K.isZero_stupidTrunc_X (embeddingUpIntLE n) i
        (by rw [notMem_range_embeddingUpIntLE_iff]; omega))
  · exact ShortComplex.Splitting.ofIsZeroOfIsIso _
      (K.isZero_stupidTrunc_X (embeddingUpIntGE (n + 1)) i
        (by rw [notMem_range_embeddingUpIntGE_iff]; omega))
      (K.isIso_πStupidTrunc_f (embeddingUpIntLE n) (i := (n - i).toNat)
        (by rw [embeddingUpIntLE_f]; omega))

private def truncationTriangle (K : CochainComplex C ℤ) (n : ℤ) :
    Triangle (HomotopyCategory C (ComplexShape.up ℤ)) :=
  CochainComplex.trianglehOfDegreewiseSplit
    (truncationShortComplex K n) (truncationSplitting K n)

private lemma truncationTriangle_distinguished (K : CochainComplex C ℤ) (n : ℤ) :
    truncationTriangle K n ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ)) :=
  (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2
    ⟨_, _, ⟨Iso.refl _⟩⟩

private lemma plus_tail (K : CochainComplex C ℤ) (n : ℤ) :
    CochainComplex.plus C (K.stupidTrunc (embeddingUpIntGE n)) :=
  ⟨n, inferInstance⟩

private lemma plus_head (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) (n : ℤ) :
    CochainComplex.plus C (K.stupidTrunc (embeddingUpIntLE n)) := by
  obtain ⟨b, hb⟩ := hK
  refine ⟨b, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦ ?_⟩
  exact isZero_stupidTrunc_of_isZero K _ i
    ((CochainComplex.isStrictlyGE_iff K b).1 hb i hi)

private abbrev tailObj (K : CochainComplex C ℤ) (n : ℤ) : HomotopyCategory.Plus C :=
  hObj (K.stupidTrunc (embeddingUpIntGE (n + 1))) (plus_tail K (n + 1))

private abbrev headObj (K : CochainComplex C ℤ) (n : ℤ)
    (hK : CochainComplex.plus C K) : HomotopyCategory.Plus C :=
  hObj (K.stupidTrunc (embeddingUpIntLE n)) (plus_head K hK n)

private def truncationTrianglePlus (K : CochainComplex C ℤ) (n : ℤ)
    (hK : CochainComplex.plus C K) : Triangle (HomotopyCategory.Plus C) :=
  Triangle.mk
    (ObjectProperty.homMk (X := tailObj K n) (Y := hObj K hK)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (K.ιStupidTrunc (embeddingUpIntGE (n + 1)))))
    (ObjectProperty.homMk (X := hObj K hK) (Y := headObj K n hK)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (K.πStupidTrunc (embeddingUpIntLE n))))
    (ObjectProperty.homMk (X := headObj K n hK) (Y := (tailObj K n)⟦(1 : ℤ)⟧)
      ((truncationTriangle K n).mor₃ ≫
        ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (tailObj K n)))

private lemma truncationTrianglePlus_distinguished (K : CochainComplex C ℤ)
    (n : ℤ) (hK : CochainComplex.plus C K) :
    truncationTrianglePlus K n hK ∈ distTriang (HomotopyCategory.Plus C) := by
  rw [← Functor.map_distinguished_iff (HomotopyCategory.Plus.ι C)]
  refine isomorphic_distinguished _ (truncationTriangle_distinguished K n) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · simp
  · simp
  · dsimp [truncationTrianglePlus]
    simp only [Functor.map_id, Category.comp_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id_app_assoc]

private def unitTriangleMap (T : Triangle (HomotopyCategory.Plus C)) :
    (Φ F).mapTriangle.obj T ⟶ (RΦ F).mapTriangle.obj T where
  hom₁ := (α F).app T.obj₁
  hom₂ := (α F).app T.obj₂
  hom₃ := (α F).app T.obj₃
  comm₁ := by simp
  comm₂ := by simp
  comm₃ := by
    simp [NatTrans.shift_app_comm, ← dsimp% (α F).naturality_assoc,
      -NatTrans.naturality_assoc]

private lemma unit_isIso_middle (T : Triangle (HomotopyCategory.Plus C))
    (hT : T ∈ distTriang (HomotopyCategory.Plus C))
    (h₁ : IsIso ((α F).app T.obj₁)) (h₃ : IsIso ((α F).app T.obj₃)) :
    IsIso ((α F).app T.obj₂) :=
  isIso₂_of_isIso₁₃ (unitTriangleMap F T) ((Φ F).map_distinguished T hT)
    ((RΦ F).map_distinguished T hT) h₁ h₃

private lemma unit_isIso_under_functor {E : Type*} [Category* E]
    (H : DerivedCategory.Plus D ⥤ E) (T : Triangle (HomotopyCategory.Plus C))
    (h₁ : IsIso (H.map ((Φ F).mapTriangle.obj T).mor₂))
    (h₂ : IsIso (H.map ((RΦ F).mapTriangle.obj T).mor₂))
    (h₃ : IsIso (H.map ((α F).app T.obj₃))) :
    IsIso (H.map ((α F).app T.obj₂)) := by
  have key : H.map ((Φ F).mapTriangle.obj T).mor₂ ≫
      H.map (unitTriangleMap F T).hom₃ =
      H.map (unitTriangleMap F T).hom₂ ≫ H.map ((RΦ F).mapTriangle.obj T).mor₂ := by
    rw [← H.map_comp, ← H.map_comp, (unitTriangleMap F T).comm₂]
  letI : IsIso (H.map (unitTriangleMap F T).hom₃) := h₃
  letI : IsIso (H.map ((Φ F).mapTriangle.obj T).mor₂) := h₁
  letI : IsIso (H.map ((RΦ F).mapTriangle.obj T).mor₂) := h₂
  have hcomp : IsIso (H.map (unitTriangleMap F T).hom₂ ≫
      H.map ((RΦ F).mapTriangle.obj T).mor₂) := by
    rw [← key]
    infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (H.map ((RΦ F).mapTriangle.obj T).mor₂) h₂ hcomp

private lemma unit_isIso_of_isZero (K : HomotopyCategory.Plus C) (hK : IsZero K) :
    IsIso ((α F).app K) :=
  ⟨0, ((Φ F).map_isZero hK).eq_of_src _ _, ((RΦ F).map_isZero hK).eq_of_src _ _⟩

private lemma singleComputes_zero (A : C) (hA : IsZero A) : SingleComputes F A :=
  unit_isIso_of_isZero F _ ((HomotopyCategory.Plus.singleFunctor C 0).map_isZero hA)

private lemma singleComputes_of_iso {A B : C} (e : A ≅ B) (hA : SingleComputes F A) :
    SingleComputes F B :=
  (NatTrans.isIso_app_iff_of_iso (α F)
    ((HomotopyCategory.Plus.singleFunctor C 0).mapIso e)).1 hA

private lemma unit_isIso_single (A : C) (hA : SingleComputes F A) (n : ℤ) :
    IsIso ((α F).app ((HomotopyCategory.Plus.singleFunctor C n).obj A)) := by
  rw [← NatTrans.isIso_app_iff_of_iso (α F)
    (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-n) n 0 (by simp)).app A)]
  rw [NatTrans.app_shift (α F) (-n) ((HomotopyCategory.Plus.singleFunctor C 0).obj A)]
  letI := hA
  infer_instance

private lemma singleComputes_truncation (K : CochainComplex C ℤ)
    (hK : ∀ n, SingleComputes F (K.X n)) {ι : Type*} {c : ComplexShape ι}
    (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff] (n : ℤ) :
    SingleComputes F ((K.stupidTrunc e).X n) := by
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact singleComputes_of_iso F (K.stupidTruncXIso e hi).symm (hK n)
  · exact singleComputes_zero F _ (K.isZero_stupidTrunc_X e n (by simpa using hn))

private lemma unit_isIso_one_term (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K) (a : ℤ)
    (hz : ∀ i, i ≠ a → IsZero (K.X i)) (ha : SingleComputes F (K.X a)) :
    IsIso ((α F).app (hObj K hK)) := by
  letI : K.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff K a).2
    (fun i hi ↦ hz i (by omega))
  letI : K.IsStrictlyLE a := (CochainComplex.isStrictlyLE_iff K a).2
    (fun i hi ↦ hz i (by omega))
  obtain ⟨A, ⟨e⟩⟩ := K.exists_iso_single a
  let ea : K.X a ≅ A := (HomologicalComplex.eval C _ a).mapIso e ≪≫
    HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) a A a rfl
  have hA := singleComputes_of_iso F ea ha
  let eh : hObj K hK ≅ (HomotopyCategory.Plus.singleFunctor C a).obj A :=
    (HomotopyCategory.Plus.ι C).preimageIso
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapIso e ≪≫
        eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj C a A) ≪≫
        ((HomotopyCategory.Plus.singleFunctorCompιIso C a).app A).symm)
  exact (NatTrans.isIso_app_iff_of_iso (α F) eh).2 (unit_isIso_single F A hA a)

private lemma unit_isIso_finite_aux (m : ℕ) :
    ∀ (a : ℤ) (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K),
      (∀ i, (i < a ∨ a + m < i) → IsZero (K.X i)) →
      (∀ i, SingleComputes F (K.X i)) → IsIso ((α F).app (hObj K hK)) := by
  induction m with
  | zero =>
    intro a K hK hz hc
    exact unit_isIso_one_term F K hK a (fun i hi ↦ hz i (by omega)) (hc a)
  | succ m ih =>
    intro a K hK hz hc
    have h₁ : IsIso ((α F).app (tailObj K a)) := by
      refine ih (a + 1) _ (plus_tail K (a + 1)) (fun i hi ↦ ?_)
        (fun i ↦ singleComputes_truncation F K hc _ i)
      rcases hi with hi | hi
      · exact CochainComplex.isZero_of_isStrictlyGE _ (a + 1) i hi
      · exact isZero_stupidTrunc_of_isZero K _ i (hz i (Or.inr (by omega)))
    have h₃ : IsIso ((α F).app (headObj K a hK)) := by
      refine unit_isIso_one_term F _ (plus_head K hK a) a (fun i hi ↦ ?_)
        (singleComputes_truncation F K hc _ a)
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact isZero_stupidTrunc_of_isZero K _ i (hz i (Or.inl hi))
      · exact CochainComplex.isZero_of_isStrictlyLE _ a i hi
    exact unit_isIso_middle F (truncationTrianglePlus K a hK)
      (truncationTrianglePlus_distinguished K a hK) h₁ h₃

private lemma unit_isIso_finite (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K) (a b : ℤ)
    (hz : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hc : ∀ i, SingleComputes F (K.X i)) : IsIso ((α F).app (hObj K hK)) :=
  unit_isIso_finite_aux F (b - a).toNat a K hK (fun i hi ↦ hz i (by omega)) hc

private lemma plain_tail_isGE (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K) (a : ℤ) [K.IsStrictlyGE a] :
    ((Φ F).obj (hObj K hK)).IsGE a := by
  let N := F.mapCochainComplexPlus.obj (⟨K, hK⟩ : CochainComplex.Plus C)
  letI : (DerivedCategory.Plus.Q.obj N).IsGE a := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj N.obj).IsGE a
    dsimp [N, Functor.mapCochainComplexPlus]
    infer_instance
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    ((DerivedCategory.Plus.Qh.mapIso
      (F.quotientCompMapHomotopyCategoryPlusIso.app ⟨K, hK⟩)) ≪≫
        (DerivedCategory.Plus.quotientCompQhIso D).app N).symm a

private lemma derived_tail_isGE (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K) (a : ℤ) [K.IsStrictlyGE a] :
    ((RΦ F).obj (hObj K hK)).IsGE a := by
  letI : (DerivedCategory.Plus.Q.obj (⟨K, hK⟩ : CochainComplex.Plus C)).IsGE a := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj K).IsGE a
    infer_instance
  letI : (DerivedCategory.Plus.Qh.obj (hObj K hK)).IsGE a :=
    DerivedCategory.Plus.TStructure.t.isGE_of_iso
      ((DerivedCategory.Plus.quotientCompQhIso C).app ⟨K, hK⟩).symm a
  exact F.rightDerivedFunctorPlus_obj_isGE _ a

private lemma homology_mor₂_isIso (T : Triangle (DerivedCategory.Plus D))
    (hT : T ∈ distTriang (DerivedCategory.Plus D)) (i : ℤ)
    [T.obj₁.IsGE (i + 1 + 1)] :
    IsIso ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) := by
  have hz₀ := DerivedCategory.Plus.isZero_homology_of_isGE T.obj₁ (i + 1 + 1) i (by omega)
  have hz₁ := DerivedCategory.Plus.isZero_homology_of_isGE T.obj₁ (i + 1 + 1) (i + 1) (by omega)
  letI : Mono ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) :=
    ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_mono_shift_map_mor₂_iff
      T hT i).2 (hz₀.eq_of_src _ _)
  letI : Epi ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) :=
    ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_epi_shift_map_mor₂_iff
      T hT i (i + 1) rfl).2 (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private theorem unit_isIso_boundedBelow (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K) (hc : ∀ i, SingleComputes F (K.X i)) :
    IsIso ((α F).app (hObj K hK)) := by
  obtain ⟨b, hb⟩ := hK
  refine (DerivedCategory.Plus.isIso_iff _).2 fun i ↦ ?_
  let T := truncationTrianglePlus K (i + 1) hK
  have hT : T ∈ distTriang (HomotopyCategory.Plus C) :=
    truncationTrianglePlus_distinguished K (i + 1) hK
  letI : ((Φ F).mapTriangle.obj T).obj₁.IsGE (i + 1 + 1) :=
    plain_tail_isGE F _ (plus_tail K (i + 1 + 1)) (i + 1 + 1)
  letI : ((RΦ F).mapTriangle.obj T).obj₁.IsGE (i + 1 + 1) :=
    derived_tail_isGE F _ (plus_tail K (i + 1 + 1)) (i + 1 + 1)
  have h₁ : IsIso ((DerivedCategory.Plus.homologyFunctor D i).map
      ((Φ F).mapTriangle.obj T).mor₂) :=
    homology_mor₂_isIso _ ((Φ F).map_distinguished T hT) i
  have h₂ : IsIso ((DerivedCategory.Plus.homologyFunctor D i).map
      ((RΦ F).mapTriangle.obj T).mor₂) :=
    homology_mor₂_isIso _ ((RΦ F).map_distinguished T hT) i
  letI : IsIso ((α F).app T.obj₃) := by
    refine unit_isIso_finite F _ (plus_head K hK (i + 1)) b (i + 1)
      (fun n hn ↦ ?_) (fun n ↦ singleComputes_truncation F K hc _ n)
    rcases hn with hn | hn
    · exact isZero_stupidTrunc_of_isZero K _ n
        ((CochainComplex.isStrictlyGE_iff K b).1 hb n hn)
    · exact CochainComplex.isZero_of_isStrictlyLE _ (i + 1) n hn
  exact unit_isIso_under_functor F (DerivedCategory.Plus.homologyFunctor D i) T h₁ h₂
    (by infer_instance)

private def singleQuotientIso (A : C) :
    hObj ((CochainComplex.singleFunctor C 0).obj A) ⟨0, inferInstance⟩ ≅
      (HomotopyCategory.Plus.singleFunctor C 0).obj A :=
  (HomotopyCategory.Plus.ι C).preimageIso
    (eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj C 0 A) ≪≫
      ((HomotopyCategory.Plus.singleFunctorCompιIso C 0).app A).symm)

private def singleDerivedIso (A : C) :
    DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A) ≅
      (DerivedCategory.Plus.singleFunctor C 0).obj A :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QhCompιIsoιCompQh C).app _ ≪≫
      DerivedCategory.Qh.mapIso ((HomotopyCategory.Plus.singleFunctorCompιIso C 0).app A) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQh C 0).app A).symm ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso C 0).app A).symm)

private lemma plain_single_isLE (A : C) :
    ((Φ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)).IsLE 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj A
  let hK : CochainComplex.plus C K := ⟨0, inferInstance⟩
  let N := F.mapCochainComplexPlus.obj (⟨K, hK⟩ : CochainComplex.Plus C)
  letI : (DerivedCategory.Plus.Q.obj N).IsLE 0 := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
    change (DerivedCategory.Q.obj N.obj).IsLE 0
    dsimp [N, K, Functor.mapCochainComplexPlus]
    infer_instance
  let e : (Φ F).obj (hObj K hK) ≅ DerivedCategory.Plus.Q.obj N :=
    DerivedCategory.Plus.Qh.mapIso
      (F.quotientCompMapHomotopyCategoryPlusIso.app ⟨K, hK⟩) ≪≫
        (DerivedCategory.Plus.quotientCompQhIso D).app N
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
    (e.symm ≪≫ (Φ F).mapIso (singleQuotientIso A)) 0

private lemma plain_single_isGE (A : C) :
    ((Φ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)).IsGE 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj A
  let hK : CochainComplex.plus C K := ⟨0, inferInstance⟩
  letI := plain_tail_isGE F K hK 0
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    ((Φ F).mapIso (singleQuotientIso A)) 0

private lemma derived_single_isGE (A : C) :
    ((RΦ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)).IsGE 0 := by
  letI := F.rightDerivedFunctorPlus_obj_isGE
    ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    (F.rightDerivedFunctorPlus.mapIso (singleDerivedIso A).symm) 0

end RightDerivedFunctorPlusAcyclicComplex

open RightDerivedFunctorPlusAcyclicComplex

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- A bounded-below complex computes the native right-derived functor if
each of its terms computes that functor as a single object. The conclusion
is invertibility of the actual native unit at the whole complex. -/
theorem isIso_rightDerivedFunctorPlusUnith_of_single_computes
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K)
    (hacyclic : ∀ n, IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj (K.X n)))) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient C).obj ⟨K, hK⟩)) :=
  unit_isIso_boundedBelow F K hK hacyclic

/-- For a left-exact functor, ordinary positive-derived vanishing makes
the actual unit invertible on a single object. Degree zero uses the actual
unit/kernel comparison, rather than an assumed compatibility of two isos. -/
theorem isIso_rightDerivedFunctorPlusUnith_single_of_acyclic [PreservesFiniteLimits F]
    (A : C) (hA : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj A)) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) := by
  refine (DerivedCategory.Plus.isIso_iff _).2 fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    exact F.isIso_rightDerivedFunctorPlusUnit_single_homology_zero A
  · rcases lt_or_gt_of_ne hi with hi | hi
    · letI := plain_single_isGE F A
      letI := derived_single_isGE F A
      have hs := DerivedCategory.Plus.isZero_homology_of_isGE
        ((Φ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) 0 i hi
      have ht := DerivedCategory.Plus.isZero_homology_of_isGE
        ((RΦ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) 0 i hi
      exact ⟨0, hs.eq_of_src _ _, ht.eq_of_src _ _⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) :=
        ⟨(i - 1).toNat, by omega⟩
      letI := plain_single_isLE F A
      have hs := DerivedCategory.Plus.isZero_homology_of_isLE
        ((Φ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) 0 (n + 1) (by omega)
      have ht : IsZero ((DerivedCategory.Plus.homologyFunctor D (n + 1 : ℕ)).obj
          ((RΦ F).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj A))) :=
        (hA n).of_iso
          ((DerivedCategory.Plus.homologyFunctor D (n + 1 : ℕ)).mapIso
            (F.rightDerivedFunctorPlus.mapIso (singleDerivedIso A)) ≪≫
              (F.rightDerivedFunctorPlusSingleIso (n + 1)).app A)
      exact ⟨0, hs.eq_of_src _ _, ht.eq_of_src _ _⟩

/-- Leray's acyclic-complex comparison under the standard positive-derived
vanishing condition, with no whole-complex comparison supplied as a premise. -/
theorem isIso_rightDerivedFunctorPlusUnith_of_acyclic [PreservesFiniteLimits F]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K)
    (hacyclic : ∀ i : ℤ, ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (K.X i))) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient C).obj ⟨K, hK⟩)) :=
  F.isIso_rightDerivedFunctorPlusUnith_of_single_computes K hK
    (fun i ↦ F.isIso_rightDerivedFunctorPlusUnith_single_of_acyclic (K.X i) (hacyclic i))

end CategoryTheory.Functor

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

import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitude
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic.NormNum

/-!
# Upper amplitude with a genuinely unbounded-below injective complex

The rational abelian group is injective. Put it in every integer degree,
use zero differentials in nonpositive degrees, and use alternating identity
and zero maps in positive degrees. The positive tail is exact with nonzero
injective terms, while every nonpositive cohomology object is nonzero. Thus
there is no lower cohomological bound and no upper bound on the actual terms.
The identity functor has uniform ordinary cohomological
dimension at most zero, proved from native injective resolutions.

The unbounded complex theorem retains upper bound zero. An independently
formed raw cycle class is multiplied by three under the actual cochain map.
The bounded-below corollary also applies to the native single object in degree
minus two. These are abelian-group examples, not a claimed cohomological-
dimension estimate for an étale site.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.RightDerivedUpperAmplitude

private abbrev C := AddCommGrpCat.{0}
private abbrev Q : C := AddCommGrpCat.of ℚ
private abbrev F : C ⥤ C := 𝟭 C

private instance : HasDerivedCategory C := HasDerivedCategory.standard C

private abbrev step (i : ℤ) : Q ⟶ Q :=
  if 0 < i ∧ i % 2 = 1 then 𝟙 Q else 0

private abbrev I : CochainComplex C ℤ :=
  CochainComplex.of (fun _ => Q) step (by
    intro i
    by_cases hi : 0 < i ∧ i % 2 = 1
    · have hn : ¬ (0 < i + 1 ∧ (i + 1) % 2 = 1) := by omega
      simp only [step, if_pos hi, if_neg hn, CategoryTheory.Limits.comp_zero]
    · simp only [step, if_neg hi, CategoryTheory.Limits.zero_comp])

private instance (i : ℤ) : Injective (I.X i) := by
  change Injective Q
  infer_instance

private lemma upper : I.IsLE 0 := by
  apply (CochainComplex.isLE_iff I 0).2
  intro i hi
  rw [HomologicalComplex.exactAt_iff' I (i - 1) i (i + 1) (by simp) (by simp)]
  let S := I.sc' (i - 1) i (i + 1)
  have hf : S.f = step (i - 1) := by
    change I.d (i - 1) i = step (i - 1)
    have hp : (i - 1) + 1 = i := by omega
    have he := congrArg
      (fun j : ℤ => CochainComplex.of.d (fun _ => Q) step (i - 1) j) hp
    exact he.symm.trans (CochainComplex.of_d (fun _ => Q) step (i - 1))
  have hg : S.g = step i := CochainComplex.of_d (fun _ => Q) step i
  by_cases hodd : 0 < i ∧ i % 2 = 1
  · have hp : ¬ (0 < i - 1 ∧ (i - 1) % 2 = 1) := by omega
    have hfg : S.f = 0 := hf.trans (if_neg hp)
    have hgi : S.g = 𝟙 Q := hg.trans (if_pos hodd)
    letI : Mono S.g := by
      rw [hgi]
      exact inferInstanceAs (Mono (𝟙 (AddCommGrpCat.of ℚ)))
    exact (ShortComplex.exact_iff_mono S hfg).2 inferInstance
  · have hp : 0 < i - 1 ∧ (i - 1) % 2 = 1 := by omega
    have hfi : S.f = 𝟙 Q := hf.trans (if_pos hp)
    have hgz : S.g = 0 := hg.trans (if_neg hodd)
    letI : Epi S.f := by
      rw [hfi]
      exact inferInstanceAs (Epi (𝟙 (AddCommGrpCat.of ℚ)))
    exact (ShortComplex.exact_iff_epi S hgz).2 inferInstance

private lemma identity_vanishesAbove : FunctorFamily.VanishesAbove F.rightDerived 0 := by
  intro p hp X
  cases p with
  | zero => omega
  | succ p =>
      let R := injectiveResolution X
      have hR : IsZero (R.cocomplex.homology (p + 1)) :=
        (R.cocomplex_exactAt_succ p).isZero_homology
      let e : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).homology
          (p + 1) ≅ R.cocomplex.homology (p + 1) :=
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) (p + 1)).mapIso
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℕ)).app R.cocomplex)
      exact (hR.of_iso e).of_iso (R.isoRightDerivedObj F (p + 1))

private def rawCycle (i : ℤ) (hi : i ≤ 0) : I.X i ⟶ I.cycles i :=
  I.liftCycles (𝟙 (I.X i)) ((ComplexShape.up ℤ).next i) rfl
    (by simp [I, CochainComplex.of.d, step, not_lt.mpr hi])

private lemma rawCycle_i (i : ℤ) (hi : i ≤ 0) :
    rawCycle i hi ≫ I.iCycles i = 𝟙 (I.X i) :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

private def rawClass (i : ℤ) (hi : i ≤ 0) : I.X i ⟶ I.homology i :=
  rawCycle i hi ≫ I.homologyπ i

private def zeroData (i : ℤ) (hi : i ≤ 0) : (I.sc i).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros (I.sc i)
    (by
      change I.d ((ComplexShape.up ℤ).prev i) i = 0
      have hp : (ComplexShape.up ℤ).prev i = i - 1 := by simp
      rw [hp]
      have hd : I.d (i - 1) ((i - 1) + 1) = step (i - 1) :=
        CochainComplex.of_d (fun _ => Q) step (i - 1)
      have hnext : (i - 1) + 1 = i := by omega
      rw [hnext] at hd
      rw [hd]
      exact if_neg (by rintro ⟨h, _⟩; omega))
    (by
      change I.d i ((ComplexShape.up ℤ).next i) = 0
      simp [I, CochainComplex.of.d, step, not_lt.mpr hi])

private def chart (i : ℤ) (hi : i ≤ 0) : I.homology i ≅ I.X i :=
  (zeroData i hi).homologyIso

private lemma rawCycle_eq (i : ℤ) (hi : i ≤ 0) :
    rawCycle i hi = (zeroData i hi).cyclesIso.inv := by
  apply (cancel_mono (I.iCycles i)).1
  have h := (zeroData i hi).cyclesIso_inv_comp_iCycles
  change (zeroData i hi).cyclesIso.inv ≫ I.iCycles i = 𝟙 (I.X i) at h
  exact (rawCycle_i i hi).trans h.symm

private lemma rawClass_chart (i : ℤ) (hi : i ≤ 0) :
    rawClass i hi ≫ (chart i hi).hom = 𝟙 (I.X i) := by
  have h := (zeroData i hi).π_comp_homologyIso_inv
  change (zeroData i hi).π ≫ (chart i hi).inv =
    (zeroData i hi).cyclesIso.inv ≫ I.homologyπ i at h
  have hcycle : rawClass i hi = (zeroData i hi).cyclesIso.inv ≫ I.homologyπ i :=
    congrArg (fun f : I.X i ⟶ I.cycles i => f ≫ I.homologyπ i) (rawCycle_eq i hi)
  have hc : (zeroData i hi).cyclesIso.inv ≫ I.homologyπ i =
      𝟙 (I.X i) ≫ (chart i hi).inv := h.symm
  have hraw : rawClass i hi = 𝟙 (I.X i) ≫ (chart i hi).inv := hcycle.trans hc
  exact (congrArg (fun f : I.X i ⟶ I.homology i => f ≫ (chart i hi).hom) hraw).trans
    (by simp only [Category.id_comp, Iso.inv_hom_id])

private lemma rational_nonzero : ¬ IsZero Q := by
  intro hQ
  have hid : (𝟙 Q) = 0 := hQ.eq_of_src _ _
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hid
  change (1 : ℚ) = 0 at hv
  exact one_ne_zero hv

private lemma homology_nonzero (i : ℤ) (hi : i ≤ 0) : ¬ IsZero (I.homology i) := by
  intro h
  exact rational_nonzero ((chart i hi).isZero_iff.mp h)

private lemma not_bounded_below (a : ℤ) : ¬ I.IsGE a := by
  intro h
  letI := h
  let i : ℤ := min (a - 1) 0
  have hi : i < a := by dsimp only [i]; omega
  have hz := I.isZero_of_isGE a i hi
  exact homology_nonzero i (by dsimp only [i]; omega) hz

private lemma not_strictly_bounded_above : ¬ I.IsStrictlyLE 0 := by
  intro h
  letI := h
  have hz := I.isZero_of_isStrictlyLE 0 1 (by omega)
  exact rational_nonzero hz

private def triple : I ⟶ I where
  f i := (3 : ℤ) • 𝟙 (I.X i)
  comm' i j _ := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Category.comp_id]

private lemma rawCycle_naturality (i : ℤ) (hi : i ≤ 0) :
    rawCycle i hi ≫ cyclesMap triple i = triple.f i ≫ rawCycle i hi := by
  apply (cancel_mono (I.iCycles i)).1
  calc
    (rawCycle i hi ≫ cyclesMap triple i) ≫ I.iCycles i =
        rawCycle i hi ≫ (cyclesMap triple i ≫ I.iCycles i) := Category.assoc _ _ _
    _ = rawCycle i hi ≫ (I.iCycles i ≫ triple.f i) := by
      rw [HomologicalComplex.cyclesMap_i]
    _ = (rawCycle i hi ≫ I.iCycles i) ≫ triple.f i := (Category.assoc _ _ _).symm
    _ = triple.f i := by rw [rawCycle_i, Category.id_comp]
    _ = triple.f i ≫ (rawCycle i hi ≫ I.iCycles i) := by
      rw [rawCycle_i, Category.comp_id]
    _ = (triple.f i ≫ rawCycle i hi) ≫ I.iCycles i := (Category.assoc _ _ _).symm

private lemma rawClass_naturality (i : ℤ) (hi : i ≤ 0) :
    rawClass i hi ≫ homologyMap triple i = triple.f i ≫ rawClass i hi := by
  calc
    rawClass i hi ≫ homologyMap triple i =
        rawCycle i hi ≫ (I.homologyπ i ≫ homologyMap triple i) :=
      Category.assoc _ _ _
    _ = rawCycle i hi ≫ (cyclesMap triple i ≫ I.homologyπ i) := by
      rw [HomologicalComplex.homologyπ_naturality]
    _ = (triple.f i ≫ rawCycle i hi) ≫ I.homologyπ i := by
      rw [← Category.assoc, rawCycle_naturality]
    _ = triple.f i ≫ rawClass i hi := Category.assoc _ _ _

/-- The exact positive tail resolves the actual cycle object, keeps the original
nonnegative complex and augmentation, and reads the coefficient one as one
through the native cycle inclusion. -/
example :
    let J := CochainComplex.injectiveResolutionOfExactPositiveDegrees I
      ((CochainComplex.isLE_iff I 0).1 upper)
    J.cocomplex = I.restriction ComplexShape.embeddingUpNat ∧
      J.ι.f 0 = I.iCycles 0 ∧
        (rawCycle 0 (by omega) ≫ J.ι.f 0).hom (1 : ℚ) = (1 : ℚ) := by
  let J := CochainComplex.injectiveResolutionOfExactPositiveDegrees I
    ((CochainComplex.isLE_iff I 0).1 upper)
  have hJc : J.cocomplex = I.restriction ComplexShape.embeddingUpNat :=
    CochainComplex.injectiveResolutionOfExactPositiveDegrees_cocomplex I
      ((CochainComplex.isLE_iff I 0).1 upper)
  have hJa : J.ι.f 0 = I.iCycles 0 :=
    CochainComplex.injectiveResolutionOfExactPositiveDegrees_ι_f_zero I
      ((CochainComplex.isLE_iff I 0).1 upper)
  refine ⟨hJc, hJa, ?_⟩
  have hread : rawCycle 0 (by omega) ≫ J.ι.f 0 = 𝟙 (I.X 0) :=
    (congrArg (fun f => rawCycle 0 (by omega) ≫ f) hJa).trans (rawCycle_i 0 (by omega))
  exact congrArg (fun f : I.X 0 ⟶ I.X 0 => f.hom (1 : ℚ)) hread

/-- The input has no lower cohomological bound, while the image has upper bound zero. -/
example : CochainComplex.IsLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) 0 ∧
    (∀ a : ℤ, ¬ I.IsGE a) ∧ ¬ I.IsStrictlyLE 0 := by
  refine ⟨?_, not_bounded_below, not_strictly_bounded_above⟩
  simpa only [Int.natCast_zero, add_zero] using
    F.isLE_mapHomologicalComplex_of_injective 0 identity_vanishesAbove I 0 upper

/-- The independently formed degree-zero class remains nonzero and the actual
cochain map multiplies its decoded value by three. -/
example :
    (rawClass 0 (by omega) ≫ homologyMap triple 0 ≫ (chart 0 (by omega)).hom).hom
      (1 : ℚ) = (3 : ℚ) ∧
      rawClass 0 (by omega) ≠ 0 := by
  have h : rawClass 0 (by omega) ≫ homologyMap triple 0 ≫ (chart 0 (by omega)).hom =
      triple.f 0 := by
    calc
      _ = (triple.f 0 ≫ rawClass 0 (by omega)) ≫ (chart 0 (by omega)).hom := by
        rw [← Category.assoc, rawClass_naturality]
      _ = triple.f 0 ≫ (rawClass 0 (by omega) ≫ (chart 0 (by omega)).hom) := Category.assoc _ _ _
      _ = triple.f 0 := by rw [rawClass_chart, Category.comp_id]
  constructor
  · rw [h]
    change (3 : ℤ) • (1 : ℚ) = (3 : ℚ)
    norm_num
  · intro hz
    have hid := rawClass_chart 0 (by omega)
    rw [hz, zero_comp] at hid
    have hv := congrArg (fun f : I.X 0 ⟶ I.X 0 => f.hom (1 : ℚ)) hid
    change (0 : ℚ) = 1 at hv
    exact zero_ne_one hv

private abbrev S : DerivedCategory.Plus C :=
  (DerivedCategory.Plus.singleFunctor C (-2)).obj Q

/-- The canonical bounded-below derived functor has the same bound on a
nonzero rational coefficient placed in degree minus two. -/
example : (F.rightDerivedFunctorPlus.obj S).IsLE (-2) := by
  simpa only [Int.natCast_zero, add_zero] using
    F.isLE_rightDerivedFunctorPlus 0 identity_vanishesAbove S (-2) inferInstance

private lemma d_zero_one : I.d 0 1 = 0 := by
  exact (CochainComplex.of_d (fun _ => Q) step 0).trans (if_neg (by omega))

private instance : Injective (I.cycles 0) :=
  Injective.of_iso (I.iCyclesIso 0 1 (by simp) d_zero_one).symm inferInstance

private abbrev T : CochainComplex C ℤ := I.truncLE 0

private instance (i : ℤ) : Injective (T.X i) := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · exact Injective.of_iso (I.truncLEXIso 0 i hi).symm inferInstance
  · subst i
    exact Injective.of_iso (I.truncLEXIsoCycles 0).symm inferInstance
  · exact (T.isZero_of_isStrictlyLE 0 i hi).injective

private lemma truncation_quasiIso : QuasiIso (I.ιTruncLE 0) :=
  (I.quasiIso_ιTruncLE_iff 0).2 upper

private lemma truncation_not_bounded_below (a : ℤ) : ¬ T.IsGE a := by
  intro h
  letI := h
  letI := truncation_quasiIso
  let i : ℤ := min (a - 1) 0
  have hi : i < a := by dsimp only [i]; omega
  have hz := T.isZero_of_isGE a i hi
  have hIzero := (_root_.isoOfQuasiIsoAt (I.ιTruncLE 0) i).isZero_iff.mp hz
  exact homology_nonzero i (by dsimp only [i]; omega) hIzero

/-- The actual truncation inclusion is a quasi-isomorphism, rather than a
chain isomorphism, between two complexes unbounded below. Its image is a
quasi-isomorphism under the finite-dimension API. -/
example :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (I.ιTruncLE 0)) ∧
      ¬ IsIso (I.ιTruncLE 0) ∧ (∀ a : ℤ, ¬ T.IsGE a) := by
  refine ⟨F.quasiIso_mapHomologicalComplex_of_injective 0 identity_vanishesAbove
    (I.ιTruncLE 0) truncation_quasiIso, ?_, truncation_not_bounded_below⟩
  intro h
  exact not_strictly_bounded_above ((I.isIso_ιTruncLE_iff 0).1 h)

end MathlibExtTest.RightDerivedUpperAmplitude

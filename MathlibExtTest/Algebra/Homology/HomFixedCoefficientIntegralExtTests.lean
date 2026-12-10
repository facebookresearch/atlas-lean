/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChainComplex.HomFixedCoefficient
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# The positive fixed-coefficient UCT injection on integral three-torsion

The source is the two-term chain complex ℤ —×3→ ℤ in degrees one and zero; its coefficient
object is ℤ. Degree-zero homology is identified with ℤ/3 by the ordinary reduction map, and
degree-one homology is zero. The standard extension 0 → ℤ —×3→ ℤ → ℤ/3 → 0 therefore supplies
an actual element of the left UCT endpoint in degree one.

The independent coordinate on degree-one Hom cohomology evaluates an integer endomorphism on
one and reduces modulo three. It annihilates the actual incoming differential. The Yoneda
extension is constructed before applying the UCT injection; its input is not defined using
the inverse of that injection. The public injection has coordinate one on this class and
coordinate two on its negative. The rational injective-coefficient fixture is separate.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HomologicalComplex ChainComplex
open scoped ZeroObject

namespace MathlibExtTest.HomFixedCoefficientIntegralExt

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev M : C := ModuleCat.of ℤ (ZMod 3)

private instance zero_subsingleton : Subsingleton (0 : C) :=
  ModuleCat.subsingleton_of_isZero (isZero_zero C)

private def three : Z ⟶ Z := (3 : ℕ) • 𝟙 Z

private def reduction : Z ⟶ M :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

private instance three_mono : Mono three := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (fun x : ℤ => (3 : ℕ) • x)
  intro x y h
  simp only [nsmul_eq_mul] at h
  omega

private instance reduction_epi : Epi reduction := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (fun x : ℤ => (x : ZMod 3))
  exact ZMod.intCast_surjective

private lemma three_reduction_zero : three ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z : ℤ := x
  change (((3 : ℕ) • z : ℤ) : ZMod 3) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℕ) • z) 3).2
    ⟨z, by simp only [nsmul_eq_mul]⟩

private def standardExtension : ShortComplex C :=
  ShortComplex.mk three reduction three_reduction_zero

private lemma standardExtension_exact : standardExtension.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ (x : ℤ), (x : ZMod 3) = 0 → ∃ (y : ℤ), (3 : ℕ) • y = x
  intro x hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx
  refine ⟨y, ?_⟩
  simpa only [nsmul_eq_mul] using hy.symm

private lemma standardExtension_shortExact : standardExtension.ShortExact where
  exact := standardExtension_exact
  mono_f := three_mono
  epi_g := reduction_epi

private def term (p : ℤ) : C := if p = 0 ∨ p = 1 then Z else 0

private def P : ChainComplex C ℤ where
  X := term
  d i j :=
    if h : i = 1 ∧ j = 0 then by
      rcases h with ⟨rfl, rfl⟩
      exact three
    else 0
  shape i j hij := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (hij (by decide)).elim
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      change three ≫ (0 : Z ⟶ term k) = 0
      exact comp_zero
    · simp [h]

private lemma down_next_zero : (ComplexShape.down ℤ).next 0 = -1 :=
  (ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk 0 (-1) (by decide))

private lemma down_prev_zero : (ComplexShape.down ℤ).prev 0 = 1 :=
  (ComplexShape.down ℤ).prev_eq' (ComplexShape.down_mk 1 0 (by decide))

private lemma down_next_one : (ComplexShape.down ℤ).next 1 = 0 :=
  (ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk 1 0 (by decide))

private lemma up_prev_one : (ComplexShape.up ℤ).prev 1 = 0 :=
  (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk 0 1 (by decide))

private lemma up_next_one : (ComplexShape.up ℤ).next 1 = 2 :=
  (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 (by decide))

private def termsBasis (p : ℤ) : Σ n : ℕ, Module.Basis (Fin n) ℤ (P.X p) := by
  by_cases hp : p = 0 ∨ p = 1
  · have hX : P.X p = Z := by
      change (if p = 0 ∨ p = 1 then Z else (0 : C)) = Z
      exact if_pos hp
    let e : Z ≅ P.X p := eqToIso hX.symm
    let b : Module.Basis (Fin 1) ℤ Z := Module.Basis.singleton (Fin 1) ℤ
    exact ⟨1, b.map e.toLinearEquiv⟩
  · have hX : P.X p = (0 : C) := by
      change (if p = 0 ∨ p = 1 then Z else (0 : C)) = (0 : C)
      exact if_neg hp
    have hZero : IsZero (P.X p) := (isZero_zero C).of_iso (eqToIso hX)
    let _ : Subsingleton (P.X p) := ModuleCat.subsingleton_of_isZero hZero
    let b : Module.Basis (Fin 0) ℤ (P.X p) := Module.Basis.empty (P.X p)
    exact ⟨0, b⟩

private instance terms_free (p : ℤ) : Module.Free ℤ (P.X p) :=
  Module.Free.of_basis (termsBasis p).2

private instance terms_finite (p : ℤ) : Module.Finite ℤ (P.X p) :=
  Module.Finite.of_basis (termsBasis p).2

private lemma termsProjective (p : ℤ) : Projective (P.X p) :=
  ModuleCat.projective_of_free (termsBasis p).2

private lemma imagesProjective (p q : ℤ) : Projective (Abelian.image (P.d p q)) := by
  let f := P.d p q
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid
    (termsBasis q).2 f.hom.range
  let e := Abelian.imageIsoImage f ≪≫ ModuleCat.imageIsoRange f
  exact Projective.of_iso e.symm (ModuleCat.projective_of_free b)

private abbrev degreeZeroShort : ShortComplex C := P.sc' 1 0 (-1)

private abbrev degreeZeroData : degreeZeroShort.HomologyData :=
  ShortComplex.HomologyData.ofIsColimitCokernelCofork degreeZeroShort
    (by change P.d 0 (-1) = 0; rfl)
    (CokernelCofork.ofπ reduction three_reduction_zero)
    standardExtension_shortExact.gIsCokernel

private abbrev homologyZeroIso : P.homology 0 ≅ M :=
  P.homologyIsoSc' 1 0 (-1) down_prev_zero down_next_zero ≪≫
    degreeZeroData.left.homologyIso

private lemma homologyZeroIso_π :
    P.homologyπ 0 ≫ homologyZeroIso.hom = P.iCycles 0 ≫ reduction := by
  let eH : P.homology 0 ≅ degreeZeroShort.homology :=
    P.homologyIsoSc' 1 0 (-1) down_prev_zero down_next_zero
  let eC : P.cycles 0 ≅ degreeZeroShort.cycles :=
    P.cyclesIsoSc' 1 0 (-1) down_prev_zero down_next_zero
  let eD : degreeZeroShort.homology ≅ M := degreeZeroData.left.homologyIso
  let c : degreeZeroShort.cycles ⟶ Z := degreeZeroData.left.cyclesIso.hom
  have hc : c = degreeZeroShort.iCycles :=
    (Category.comp_id c).symm.trans degreeZeroData.left.cyclesIso_hom_comp_i
  have hTransport : P.homologyπ 0 ≫ eH.hom = eC.hom ≫ degreeZeroShort.homologyπ :=
    P.π_homologyIsoSc'_hom 1 0 (-1) down_prev_zero down_next_zero
  have hData : degreeZeroShort.homologyπ ≫ eD.hom = c ≫ reduction :=
    degreeZeroData.left.homologyπ_comp_homologyIso_hom
  have hCycle : eC.hom ≫ degreeZeroShort.iCycles = P.iCycles 0 :=
    P.cyclesIsoSc'_hom_iCycles 1 0 (-1) down_prev_zero down_next_zero
  change P.homologyπ 0 ≫ (eH.hom ≫ eD.hom) = P.iCycles 0 ≫ reduction
  calc
    P.homologyπ 0 ≫ (eH.hom ≫ eD.hom) =
        (P.homologyπ 0 ≫ eH.hom) ≫ eD.hom :=
      (Category.assoc (P.homologyπ 0) eH.hom eD.hom).symm
    _ = (eC.hom ≫ degreeZeroShort.homologyπ) ≫ eD.hom :=
      congrArg (fun f : P.cycles 0 ⟶ degreeZeroShort.homology => f ≫ eD.hom) hTransport
    _ = eC.hom ≫ degreeZeroShort.homologyπ ≫ eD.hom :=
      Category.assoc eC.hom degreeZeroShort.homologyπ eD.hom
    _ = eC.hom ≫ c ≫ reduction :=
      congrArg (fun f : degreeZeroShort.cycles ⟶ M => eC.hom ≫ f) hData
    _ = (eC.hom ≫ c) ≫ reduction := (Category.assoc eC.hom c reduction).symm
    _ = (eC.hom ≫ degreeZeroShort.iCycles) ≫ reduction :=
      congrArg (fun f : degreeZeroShort.cycles ⟶ Z => (eC.hom ≫ f) ≫ reduction) hc
    _ = P.iCycles 0 ≫ reduction :=
      congrArg (fun f : P.cycles 0 ⟶ Z => f ≫ reduction) hCycle

private lemma degreeOne_exact : P.ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' P 2 1 0
    ((ComplexShape.down ℤ).prev_eq' (ComplexShape.down_mk 2 1 (by decide))) down_next_one]
  let S := P.sc' 2 1 0
  change S.Exact
  have hf : S.f = 0 := by change P.d 2 1 = 0; rfl
  have hg : S.g = three := by change P.d 1 0 = three; rfl
  let _ : Mono S.g := by rw [hg]; exact three_mono
  exact (S.exact_iff_mono hf).2 inferInstance

private lemma homologyOne_zero : IsZero (P.homology 1) :=
  degreeOne_exact.isZero_homology

local instance : HasExt.{1} (ModuleCat.{0} ℤ) := HasExt.standard (ModuleCat.{0} ℤ)

private abbrev K : CochainComplex AddCommGrpCat.{0} ℤ := homFixedCoefficient P Z

private abbrev UCT : ShortComplex AddCommGrpCat.{1} :=
  homFixedCoefficientUniversalCoefficientSequence.{1, 0, 1} (C := C) P Z 1
    termsProjective (fun p => imagesProjective p (p - 1))

private lemma uct_shortExact : UCT.ShortExact :=
  homFixedCoefficientUniversalCoefficientSequence_shortExact.{1, 0, 1} (C := C) P Z 1
    termsProjective (fun p => imagesProjective p (p - 1))

private instance : Mono UCT.f := uct_shortExact.mono_f

private def residue : K.X 1 ⟶ AddCommGrpCat.of (ZMod 3) :=
  AddCommGrpCat.ofHom
    { toFun := fun f => (f.hom (1 : ℤ) : ZMod 3)
      map_zero' := by change ((0 : ℤ) : ZMod 3) = 0; rfl
      map_add' := fun f g => by
        change (((f.hom (1 : ℤ)) + (g.hom (1 : ℤ)) : ℤ) : ZMod 3) = _
        exact Int.cast_add _ _ }

private lemma incoming_residue_zero : K.d 0 1 ≫ residue = 0 := by
  apply AddCommGrpCat.ext
  intro f
  let f₀ : Z ⟶ Z := f
  have hd : (K.d 0 1).hom f₀ = three ≫ f₀ :=
    homFixedCoefficient_d_apply P Z 0 1 f₀
  have hv : residue.hom (three ≫ f₀) = 0 := by
    change (f₀.hom ((3 : ℕ) • (1 : ℤ)) : ZMod 3) = 0
    have hs := map_nsmul f₀.hom 3 (1 : ℤ)
    exact (congrArg (fun x : ℤ => (x : ZMod 3)) hs).trans (by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℕ) • f₀.hom (1 : ℤ)) 3).2
        ⟨f₀.hom (1 : ℤ), by simp only [nsmul_eq_mul]⟩)
  exact (congrArg residue.hom hd).trans hv

private lemma residue_boundary :
    (K.sc 1).toCycles ≫ (K.iCycles 1 ≫ residue) = 0 := by
  change (K.sc 1).toCycles ≫ ((K.sc 1).iCycles ≫ residue) = 0
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change K.d ((ComplexShape.up ℤ).prev 1) 1 ≫ residue = 0
  rw [up_prev_one]
  exact incoming_residue_zero

private abbrev decoder : K.homology 1 ⟶ AddCommGrpCat.of (ZMod 3) :=
  (K.sc 1).descHomology (K.iCycles 1 ≫ residue) residue_boundary

private lemma outgoing_zero : K.d 1 2 = 0 := by
  apply AddCommGrpCat.ext
  intro f
  exact (homFixedCoefficient_d_apply P Z 1 2 f).trans
    (by change (0 : P.X 2 ⟶ P.X 1) ≫ f = 0; exact zero_comp)

private abbrev cycleLift : K.X 1 ⟶ K.cycles 1 :=
  K.liftCycles (𝟙 (K.X 1)) 2 up_next_one (by rw [outgoing_zero, comp_zero])

private lemma cycleLift_i : cycleLift ≫ K.iCycles 1 = 𝟙 (K.X 1) :=
  K.liftCycles_i _ _ _ _

private abbrev classMap : K.X 1 ⟶ K.homology 1 := cycleLift ≫ K.homologyπ 1

private abbrev unitClass : K.homology 1 := classMap.hom (𝟙 Z)

private lemma classMap_decoder : classMap ≫ decoder = residue := by
  change (cycleLift ≫ (K.sc 1).homologyπ) ≫
    (K.sc 1).descHomology _ _ = residue
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc, cycleLift_i,
    Category.id_comp]

private lemma unitClass_decode : decoder.hom unitClass = 1 := by
  have h := ConcreteCategory.congr_hom classMap_decoder (𝟙 Z)
  change decoder.hom unitClass = residue.hom (𝟙 Z) at h
  exact h.trans (by change ((1 : ℤ) : ZMod 3) = 1; rfl)

private lemma unitClass_nonzero : unitClass ≠ 0 := by
  intro h
  have hx := unitClass_decode
  rw [h, map_zero] at hx
  exact (by decide : (0 : ZMod 3) ≠ 1) hx

private lemma incoming_class_zero : K.d 0 1 ≫ classMap = 0 := by
  have hc : K.d 0 1 ≫ cycleLift = K.toCycles 0 1 := by
    apply (cancel_mono (K.iCycles 1)).1
    simp only [Category.assoc, cycleLift_i, Category.comp_id,
      HomologicalComplex.toCycles_i]
  exact (Category.assoc (K.d 0 1) cycleLift (K.homologyπ 1)).symm.trans
    ((congrArg (fun f => f ≫ K.homologyπ 1) hc).trans
      (K.toCycles_comp_homologyπ 0 1))

private lemma unitClass_order : (3 : ℕ) • unitClass = 0 := by
  let u₀ : K.X 0 := 𝟙 Z
  let u₁ : K.X 1 := 𝟙 Z
  have h := ConcreteCategory.congr_hom incoming_class_zero u₀
  change classMap.hom ((K.d 0 1).hom u₀) = 0 at h
  have hd : (K.d 0 1).hom u₀ = (3 : ℕ) • u₁ := by
    exact (homFixedCoefficient_d_apply P Z 0 1 u₀).trans
      (by change three ≫ 𝟙 Z = three; exact Category.comp_id three)
  have hz : classMap.hom ((3 : ℕ) • u₁) = 0 :=
    (congrArg classMap.hom hd).symm.trans h
  have hs := map_nsmul classMap.hom 3 u₁
  exact hs.symm.trans hz

private abbrev I : ChainComplex C ℤ := outgoingImageZeroComplex P
private abbrev L : CochainComplex AddCommGrpCat.{0} ℤ := homFixedCoefficient I Z
private abbrev Q : CochainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Z
private abbrev H : CochainComplex AddCommGrpCat.{0} ℤ := homCochainComplex I Q

private abbrev projection : P ⟶ I :=
  (cyclesComplexProjection (C := C) (c := ComplexShape.down ℤ)).app P

private instance projectionOne_iso : IsIso (projection.f 1) := by
  change IsIso (Abelian.factorThruImage (P.d 1 ((ComplexShape.down ℤ).next 1)))
  rw [down_next_one]
  change IsIso (Abelian.factorThruImage three)
  infer_instance

private abbrev imageCoordinate : I.X 1 ⟶ Z := (asIso (projection.f 1)).inv

private lemma projection_imageCoordinate : projection.f 1 ≫ imageCoordinate = 𝟙 Z :=
  (asIso (projection.f 1)).hom_inv_id

private lemma image_outgoing_zero : L.d 1 2 = 0 := by
  apply AddCommGrpCat.ext
  intro f
  exact (homFixedCoefficient_d_apply I Z 1 2 f).trans
    (by change (0 : I.X 2 ⟶ I.X 1) ≫ f = 0; exact zero_comp)

private abbrev imageCycleLift : L.X 1 ⟶ L.cycles 1 :=
  L.liftCycles (𝟙 (L.X 1)) 2 up_next_one (by rw [image_outgoing_zero, comp_zero])

private lemma imageCycleLift_i : imageCycleLift ≫ L.iCycles 1 = 𝟙 (L.X 1) :=
  L.liftCycles_i _ _ _ _

private abbrev imageCycle : L.cycles 1 := imageCycleLift.hom imageCoordinate

private abbrev fullImageCycle : H.cycles 1 :=
  (HomologicalComplex.cyclesMap (homFixedCoefficientIso I Z).inv 1).hom imageCycle

private abbrev positiveClass : Ext.{1} (P.homology 0) Z 1 :=
  homFixedCoefficientPositiveExtClass P Z 1 fullImageCycle

private lemma imageCycle_precomposition :
    (HomologicalComplex.cyclesMap (homFixedCoefficientMap projection (𝟙 Z)) 1).hom
      imageCycle = cycleLift.hom (𝟙 Z) := by
  apply (AddCommGrpCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have hc : imageCycleLift ≫
      HomologicalComplex.cyclesMap (homFixedCoefficientMap projection (𝟙 Z)) 1 ≫
        K.iCycles 1 = (homFixedCoefficientMap projection (𝟙 Z)).f 1 := by
    let m : L ⟶ K := homFixedCoefficientMap projection (𝟙 Z)
    have hn : HomologicalComplex.cyclesMap m 1 ≫ K.iCycles 1 =
        L.iCycles 1 ≫ m.f 1 := HomologicalComplex.cyclesMap_i m 1
    exact (congrArg (fun f : L.cycles 1 ⟶ K.X 1 => imageCycleLift ≫ f) hn).trans
      ((Category.assoc imageCycleLift (L.iCycles 1) (m.f 1)).symm.trans
        ((congrArg (fun f : L.X 1 ⟶ L.X 1 => f ≫ m.f 1) imageCycleLift_i).trans
          (Category.id_comp (m.f 1))))
  have h := ConcreteCategory.congr_hom hc imageCoordinate
  have hi := ConcreteCategory.congr_hom cycleLift_i (𝟙 Z)
  change (K.iCycles 1).hom
    ((HomologicalComplex.cyclesMap (homFixedCoefficientMap projection (𝟙 Z)) 1).hom
      imageCycle) = (homFixedCoefficientMap projection (𝟙 Z)).f 1 imageCoordinate at h
  change (K.iCycles 1).hom (cycleLift.hom (𝟙 Z)) = 𝟙 Z at hi
  have hm : (homFixedCoefficientMap projection (𝟙 Z)).f 1 imageCoordinate = 𝟙 Z :=
    (homFixedCoefficientMap_f_apply projection (𝟙 Z) 1 imageCoordinate).trans
      (by rw [Category.comp_id]; exact projection_imageCoordinate)
  exact (h.trans hm).trans hi.symm

private lemma positiveClass_injection : UCT.f (ULift.up positiveClass) = ULift.up unitClass := by
  have h := homFixedCoefficientUniversalCoefficientSequence_left_fixed_cycle.{1, 0, 1}
    (C := C) P Z 1 termsProjective (fun p => imagesProjective p (p - 1)) imageCycle
  change UCT.f (ULift.up positiveClass) =
    ULift.up ((K.homologyπ 1).hom
      ((HomologicalComplex.cyclesMap (homFixedCoefficientMap projection (𝟙 Z)) 1).hom
        imageCycle)) at h
  rw [imageCycle_precomposition] at h
  exact h

private abbrev boundary : ShortComplex C := homUctBoundaryPresentation P 0

private abbrev imageTermIso : boundary.X₁ ≅ I.X 1 := eqToIso (by
  change Abelian.image (P.d 1 0) =
    Abelian.image (P.d 1 ((ComplexShape.down ℤ).next 1))
  rw [down_next_one])

private abbrev boundaryCoordinate : boundary.X₁ ⟶ Z := imageTermIso.hom ≫ imageCoordinate

private abbrev boundaryProjection : Z ⟶ boundary.X₁ :=
  Abelian.factorThruImage (P.d 1 0)

private lemma factorThruImage_degree_transport (j : ℤ) (hj : j = 0) :
    Abelian.factorThruImage (P.d 1 0) ≫
        (eqToIso (congrArg (fun k : ℤ => Abelian.image (P.d 1 k)) hj.symm)).hom =
      Abelian.factorThruImage (P.d 1 j) := by
  subst j
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]

private lemma factor_imageTermIso :
    Abelian.factorThruImage (P.d 1 0) ≫ imageTermIso.hom = projection.f 1 := by
  exact factorThruImage_degree_transport ((ComplexShape.down ℤ).next 1) down_next_one

private lemma boundaryCoordinate_positive :
    Abelian.factorThruImage (P.d 1 0) ≫ boundaryCoordinate = 𝟙 Z := by
  exact (Category.assoc boundaryProjection imageTermIso.hom imageCoordinate).symm.trans
    ((congrArg (fun f : Z ⟶ I.X 1 => f ≫ imageCoordinate) factor_imageTermIso).trans
      projection_imageCoordinate)

private lemma boundaryCoordinate_three :
    boundaryCoordinate ≫ three = Abelian.image.ι (P.d 1 0) := by
  let _ : Epi boundaryProjection := by
    change Epi (Abelian.factorThruImage (P.d 1 0))
    infer_instance
  apply (cancel_epi boundaryProjection).1
  exact (Category.assoc boundaryProjection boundaryCoordinate three).symm.trans
    ((congrArg (fun f : Z ⟶ Z => f ≫ three) boundaryCoordinate_positive).trans
      ((Category.id_comp three).trans (Abelian.image.fac (P.d 1 0)).symm))

private abbrev boundaryToStandard : boundary ⟶ standardExtension where
  τ₁ := boundaryCoordinate
  τ₂ := P.iCycles 0
  τ₃ := homologyZeroIso.hom
  comm₁₂ := boundaryCoordinate_three.trans (boundaryCyclesMap_i P 1 0).symm
  comm₂₃ := homologyZeroIso_π.symm

private abbrev κ : I.X 1 ⟶ Q.cycles 0 :=
  homZeroSourceCycleComponent I Q 1 (by intro i j; rfl) fullImageCycle 1

private abbrev targetHomologyIso : Q.homology 0 ≅ Z :=
  homFixedCoefficientTargetHomologyIso Z 0 rfl

private lemma κ_fixed_evaluation : κ ≫ Q.homologyπ 0 ≫ targetHomologyIso.hom =
    imageCoordinate := by
  have h := homZeroSourceCycleComponent_i I Q 1 (by intro i j; rfl) fullImageCycle 1
  change κ ≫ Q.iCycles 0 = homCochainComponent I Q 1 (H.iCycles 1 fullImageCycle) 1 at h
  have hi : ((homFixedCoefficientIso I Z).hom.f 1).hom (H.iCycles 1 fullImageCycle) =
      imageCoordinate := by
    have hc := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (homFixedCoefficientIso I Z).inv 1) imageCycle
    change H.iCycles 1 fullImageCycle =
      ((homFixedCoefficientIso I Z).inv.f 1).hom (L.iCycles 1 imageCycle) at hc
    rw [hc]
    have he := ConcreteCategory.congr_hom
      (congrArg (fun f : L ⟶ L => f.f 1) (homFixedCoefficientIso I Z).inv_hom_id)
      (L.iCycles 1 imageCycle)
    change ((homFixedCoefficientIso I Z).hom.f 1).hom
      (((homFixedCoefficientIso I Z).inv.f 1).hom (L.iCycles 1 imageCycle)) =
        L.iCycles 1 imageCycle at he
    have hl := ConcreteCategory.congr_hom imageCycleLift_i imageCoordinate
    change L.iCycles 1 imageCycle = imageCoordinate at hl
    exact he.trans hl
  let eX : Q.X 0 ≅ Z :=
    HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Z 0 rfl
  let v : I.X 1 ⟶ Z :=
    ((homFixedCoefficientIso I Z).hom.f 1).hom (H.iCycles 1 fullImageCycle)
  have hEval : v = homCochainComponent I Q 1 (H.iCycles 1 fullImageCycle) 1 ≫ eX.hom :=
    (homFixedCoefficientIso_hom_f_apply I Z 1 (H.iCycles 1 fullImageCycle)).trans
      (homFixedCoefficientCochainEquiv_apply I Z 1 (H.iCycles 1 fullImageCycle))
  have hTarget : Q.homologyπ 0 ≫ targetHomologyIso.hom = Q.iCycles 0 ≫ eX.hom :=
    homFixedCoefficientTargetHomologyIso_π Z 0 rfl
  have hFirst : κ ≫ Q.homologyπ 0 ≫ targetHomologyIso.hom = κ ≫ Q.iCycles 0 ≫ eX.hom :=
    congrArg (fun f : Q.cycles 0 ⟶ Z => κ ≫ f) hTarget
  have hSecond : κ ≫ Q.iCycles 0 ≫ eX.hom =
      homCochainComponent I Q 1 (H.iCycles 1 fullImageCycle) 1 ≫ eX.hom :=
    (Category.assoc κ (Q.iCycles 0) eX.hom).symm.trans
      (congrArg (fun f : I.X 1 ⟶ Q.X 0 => f ≫ eX.hom) h)
  exact hFirst.trans (hSecond.trans (hEval.symm.trans hi))

private lemma positiveClass_boundary : positiveClass =
    (homUctBoundaryPresentation_shortExact P 0).extClass.comp
      (Ext.mk₀ boundaryCoordinate) (add_zero 1) := by
  change ((extFunctorObj (P.homology 0) 1).map targetHomologyIso.hom).hom
    ((homUctBoundaryPresentation_shortExact P 0).extClass.comp
      (Ext.mk₀ (imageTermIso.hom ≫ κ ≫ Q.homologyπ 0)) (add_zero 1)) = _
  rw [extFunctorObj_map]
  change ((homUctBoundaryPresentation_shortExact P 0).extClass.comp
    (Ext.mk₀ (imageTermIso.hom ≫ κ ≫ Q.homologyπ 0)) (add_zero 1)).comp
      (Ext.mk₀ targetHomologyIso.hom) (add_zero 1) = _
  rw [Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero 1), Ext.mk₀_comp_mk₀]
  have hk : (imageTermIso.hom ≫ κ ≫ Q.homologyπ 0) ≫ targetHomologyIso.hom =
      boundaryCoordinate := by
    rw [Category.assoc, Category.assoc, κ_fixed_evaluation]
  rw [hk]

private abbrev yonedaClass : Ext.{1} M Z 1 := standardExtension_shortExact.extClass

private abbrev pulledYonedaClass : Ext.{1} (P.homology 0) Z 1 :=
  (Ext.mk₀ homologyZeroIso.hom).comp yonedaClass (zero_add 1)

private lemma positiveClass_yoneda : positiveClass = pulledYonedaClass :=
  positiveClass_boundary.trans
    (ShortComplex.ShortExact.extClass_naturality
      (homUctBoundaryPresentation_shortExact P 0) standardExtension_shortExact boundaryToStandard)

private lemma yoneda_injection : UCT.f (ULift.up pulledYonedaClass) = ULift.up unitClass := by
  rw [← positiveClass_yoneda]
  exact positiveClass_injection

private lemma yoneda_injection_decode :
    decoder.hom (ULift.down (UCT.f (ULift.up pulledYonedaClass))) = 1 := by
  rw [yoneda_injection]
  exact unitClass_decode

private lemma negative_yoneda_injection_decode :
    decoder.hom (ULift.down (UCT.f (ULift.up (-pulledYonedaClass)))) = 2 := by
  have h : UCT.f (ULift.up (-pulledYonedaClass)) = -ULift.up unitClass := by
    let x : UCT.X₁ := ULift.up pulledYonedaClass
    let y : UCT.X₂ := ULift.up unitClass
    have hx : UCT.f.hom x = y := yoneda_injection
    exact (map_neg UCT.f.hom x).trans (congrArg (fun z : UCT.X₂ => -z) hx)
  rw [h]
  change decoder.hom (-unitClass) = 2
  rw [map_neg, unitClass_decode]
  decide

private lemma pulledYonedaClass_nonzero : pulledYonedaClass ≠ 0 := by
  intro h
  have hz : UCT.f (ULift.up pulledYonedaClass) = 0 := by
    rw [h]
    exact map_zero UCT.f.hom
  have hx : unitClass = 0 := congrArg ULift.down (yoneda_injection.symm.trans hz)
  exact unitClass_nonzero hx

private lemma yonedaClass_nonzero : yonedaClass ≠ 0 := by
  intro h
  apply pulledYonedaClass_nonzero
  change (Ext.mk₀ homologyZeroIso.hom).comp yonedaClass (zero_add 1) = 0
  rw [h, Ext.comp_zero]

private lemma pulledYonedaClass_order : (3 : ℕ) • pulledYonedaClass = 0 := by
  have hmono := (AddCommGrpCat.mono_iff_injective UCT.f).mp inferInstance
  let x : UCT.X₁ := ULift.up pulledYonedaClass
  let y : UCT.X₂ := ULift.up unitClass
  have hx : UCT.f.hom x = y := yoneda_injection
  have hy : (3 : ℕ) • y = 0 := by
    change ULift.up ((3 : ℕ) • unitClass) = ULift.up (0 : K.homology 1)
    exact congrArg ULift.up unitClass_order
  have h : UCT.f.hom ((3 : ℕ) • x) = 0 :=
    (map_nsmul UCT.f.hom 3 x).trans
      ((congrArg (fun z : UCT.X₂ => (3 : ℕ) • z) hx).trans hy)
  have hl : (ULift.up ((3 : ℕ) • pulledYonedaClass) : UCT.X₁) = 0 :=
    hmono (h.trans (map_zero UCT.f.hom).symm)
  exact congrArg ULift.down hl

/-- The actual source and its augmentation have the displayed positive multiplication by three. -/
example : P.d 1 0 = three ∧ three.hom (1 : ℤ) = 3 ∧
    reduction.hom (1 : ℤ) = (1 : ZMod 3) ∧ standardExtension.ShortExact := by
  refine ⟨rfl, ?_, rfl, standardExtension_shortExact⟩
  change (3 : ℕ) • (1 : ℤ) = 3
  norm_num

/-- The source is zero outside the two displayed chain degrees. -/
example (p : ℤ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) : IsZero (P.X p) := by
  change IsZero (term p)
  simp only [term, hp0, hp1, false_or, ite_false]
  exact isZero_zero C

/-- Both projectivity hypotheses of the public UCT are earned for every integer degree. -/
example (p : ℤ) : Projective (P.X p) ∧ Projective (Abelian.image (P.d p (p - 1))) :=
  ⟨termsProjective p, imagesProjective p (p - 1)⟩

/-- The reduction map gives the canonical degree-zero homology coordinate. -/
example : P.homologyπ 0 ≫ homologyZeroIso.hom = P.iCycles 0 ≫ reduction :=
  homologyZeroIso_π

/-- The right UCT endpoint vanishes in the tested cochain degree. -/
example (x : UCT.X₃) : x = 0 := by
  let y : ULift.{1, 0} (P.homology 1 ⟶ Z) := x
  exact congrArg (ULift.up : (P.homology 1 ⟶ Z) → ULift.{1, 0} (P.homology 1 ⟶ Z))
    (homologyOne_zero.eq_of_src y.down 0)

/-- The incoming fixed-Hom differential is positive multiplication by three. -/
example : ((K.d 0 1).hom (𝟙 Z)).hom (1 : ℤ) = 3 := by
  have h := homFixedCoefficient_d_apply P Z 0 1 (𝟙 Z)
  have hv := congrArg (fun f : P.X 1 ⟶ Z => f.hom (1 : ℤ)) h
  exact hv.trans (by change (3 : ℕ) • (1 : ℤ) = 3; norm_num)

/-- The decoder is defined on native cohomology because it kills the incoming differential. -/
example : K.d 0 1 ≫ residue = 0 ∧ classMap ≫ decoder = residue :=
  ⟨incoming_residue_zero, classMap_decoder⟩

/-- The independent integer-endomorphism coordinate is nonzero of order three. -/
example : decoder.hom unitClass = 1 ∧ unitClass ≠ 0 ∧ (3 : ℕ) • unitClass = 0 :=
  ⟨unitClass_decode, unitClass_nonzero, unitClass_order⟩

/-- The outgoing-image generator that maps to the integer three has positive coordinate one. -/
example : imageCoordinate.hom ((projection.f 1).hom (1 : ℤ)) = 1 ∧
    (Abelian.image.ι (P.d 1 ((ComplexShape.down ℤ).next 1))).hom
      ((projection.f 1).hom (1 : ℤ)) = (P.XIsoOfEq down_next_one).inv.hom (3 : ℤ) := by
  refine ⟨?_, ?_⟩
  · have h := ConcreteCategory.congr_hom projection_imageCoordinate (1 : ℤ)
    exact h
  · let e : P.X ((ComplexShape.down ℤ).next 1) ≅ Z := P.XIsoOfEq down_next_one
    have hFac : projection.f 1 ≫
        (Abelian.image.ι (P.d 1 ((ComplexShape.down ℤ).next 1)) ≫ e.hom) =
          P.d 1 ((ComplexShape.down ℤ).next 1) ≫ e.hom :=
      (Category.assoc (projection.f 1)
        (Abelian.image.ι (P.d 1 ((ComplexShape.down ℤ).next 1))) e.hom).symm.trans
          (congrArg (fun f : Z ⟶ P.X ((ComplexShape.down ℤ).next 1) => f ≫ e.hom)
            (Abelian.image.fac (P.d 1 ((ComplexShape.down ℤ).next 1))))
    have hd : P.d 1 ((ComplexShape.down ℤ).next 1) ≫ e.hom = P.d 1 0 :=
      P.d_comp_XIsoOfEq_hom down_next_one 1
    have h := ConcreteCategory.congr_hom (hFac.trans hd) (1 : ℤ)
    change e.hom.hom ((Abelian.image.ι (P.d 1 ((ComplexShape.down ℤ).next 1))).hom
      ((projection.f 1).hom (1 : ℤ))) = (P.d 1 0).hom (1 : ℤ) at h
    have hv := h.trans (by change (3 : ℕ) • (1 : ℤ) = 3; norm_num)
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    have hi := ConcreteCategory.congr_hom e.inv_hom_id (3 : ℤ)
    change e.hom.hom (e.inv.hom (3 : ℤ)) = (3 : ℤ) at hi
    exact hv.trans hi.symm

/-- The positive cocycle input is the pushout of the boundary extension along this coordinate. -/
example : positiveClass = (homUctBoundaryPresentation_shortExact P 0).extClass.comp
    (Ext.mk₀ boundaryCoordinate) (add_zero 1) := positiveClass_boundary

/-- Native extension naturality identifies the input with the standard
multiplication-three extension. -/
example : positiveClass = (Ext.mk₀ homologyZeroIso.hom).comp
    standardExtension_shortExact.extClass (zero_add 1) := positiveClass_yoneda

/-- The public UCT injection is evaluated on the standard Yoneda extension, with the actual lift. -/
example : UCT.ShortExact ∧ UCT.f (ULift.up pulledYonedaClass) = ULift.up unitClass :=
  ⟨uct_shortExact, yoneda_injection⟩

/-- The two signs have different independently chosen residue coordinates. -/
example : decoder.hom (ULift.down (UCT.f (ULift.up pulledYonedaClass))) = 1 ∧
    decoder.hom (ULift.down (UCT.f (ULift.up (-pulledYonedaClass)))) = 2 :=
  ⟨yoneda_injection_decode, negative_yoneda_injection_decode⟩

/-- The tested Ext class is nonzero; its pulled-back UCT coordinate has exact three-torsion. -/
example : yonedaClass ≠ 0 ∧ pulledYonedaClass ≠ 0 ∧
    (3 : ℕ) • pulledYonedaClass = 0 :=
  ⟨yonedaClass_nonzero, pulledYonedaClass_nonzero, pulledYonedaClass_order⟩

/-- Negating the public injection would fail on this explicit input. -/
example : UCT.f (ULift.up pulledYonedaClass) ≠ -ULift.up unitClass := by
  intro h
  have hx := congrArg (fun x : UCT.X₂ => decoder.hom x.down) h
  rw [yoneda_injection] at hx
  change decoder.hom unitClass = decoder.hom (-unitClass) at hx
  rw [map_neg, unitClass_decode] at hx
  exact (by decide : (1 : ZMod 3) ≠ -1) hx

end MathlibExtTest.HomFixedCoefficientIntegralExt

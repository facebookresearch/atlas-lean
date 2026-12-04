/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Holomorphic.Functions
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.PolydiscFunctions
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic.NormNum

/-!
# Polydisc body-site consumers

These clients exercise coordinate order and zero dimensions, actual real and complex
regularity instances, proper open inclusions and both inverse laws, scalar evaluation and
pullback, and nonconstant functions glued over the covering family of centered charts.
-/

noncomputable section

open CategoryTheory Limits SyntheticDifferentialGeometry
open Polydisc
open scoped ContDiff

namespace PolydiscBodyTests

section WeakHypotheses
universe u
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
example (P : Polydisc 𝕜) : P.center ∈ P.carrier := P.centerPoint.2
example (P Q : Polydisc 𝕜) : P.Ambient × Q.Ambient →L[𝕜] (product P Q).Ambient :=
  productMerge P Q
example {n : ℕ} {s : Set (Fin n → 𝕜)} (hs : IsOpen s) {x : Fin n → 𝕜} (hx : x ∈ s) :
    ∃ (r : ℝ) (hr : 0 < r), (centered x r hr).carrier ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
  exact ⟨r, hr, by rwa [centered_carrier_eq_ball]⟩
example {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s) :
    ∃ r > 0, Metric.closedBall x r ⊆ s :=
  Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
example {n : ℕ} (i : Fin (n + 1)) (a : 𝕜) (x : Fin n → 𝕜) (j : Fin n) (y : 𝕜) :
    Function.update (i.insertNth (α := fun _ ↦ 𝕜) a x) (i.succAbove j) y =
      i.insertNth (α := fun _ ↦ 𝕜) a (Function.update x j y) :=
  (Fin.insertNth_update (α := fun _ ↦ 𝕜) i a j y x).symm
variable (D : MapClass 𝕜)
example [ConstantMapClass D] : HasTerminal (RegularPolydisc D) := inferInstance
example [ProductMapClass D] : HasBinaryProducts (RegularPolydisc D) := inferInstance
end WeakHypotheses

private abbrev complexZero : HolomorphicPolydisc := Polydisc.zero ℂ
private abbrev complexProduct (P Q : HolomorphicPolydisc) : HolomorphicPolydisc :=
  Polydisc.product P Q


private abbrev leftDisc : HolomorphicPolydisc := centered (fun _ : Fin 1 ↦ 2) 1 (by norm_num)
private abbrev rightDisc : HolomorphicPolydisc :=
  centered (Fin.cases 3 (fun _ : Fin 1 ↦ 5)) 1 (by norm_num)

example : (complexProduct leftDisc rightDisc).dimension = 3 := rfl
example : productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center) 0 = 2 := by
  exact productMerge_castAdd leftDisc rightDisc leftDisc.center rightDisc.center 0
example : productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center) 1 = 3 := by
  exact productMerge_natAdd leftDisc rightDisc leftDisc.center rightDisc.center 0
example : productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center) 2 = 5 := by
  exact productMerge_natAdd leftDisc rightDisc leftDisc.center rightDisc.center 1
example : productRight (complexZero) rightDisc
    (productMerge (complexZero) rightDisc ((complexZero).center, rightDisc.center)) 1 = 5 := by
  exact productMerge_natAdd (complexZero) rightDisc (complexZero).center rightDisc.center 1
example : productLeft leftDisc rightDisc
    (productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center)) 0 = 2 := by
  exact productMerge_castAdd leftDisc rightDisc leftDisc.center rightDisc.center 0
example (z : (complexProduct leftDisc rightDisc).Ambient) :
    productMerge leftDisc rightDisc (productLeft _ _ z, productRight _ _ z) = z :=
  productMerge_left_right _ _ z
example : (unit ℂ 2).dimension = 2 := rfl
example : (unit ℂ 2).radius 1 = 1 := rfl
example : complexZero = unit ℂ 0 := rfl

private def atCenter (P : HolomorphicPolydisc) : complexZero ⟶ P :=
  homMk (fun _ ↦ P.centerPoint) (ConstantMapClass.const_mem (complexZero) P P.centerPoint)

example : (productLift (atCenter leftDisc) (atCenter rightDisc)
      ((complexZero).centerPoint)).1 2 = 5 := by
  exact productMerge_natAdd leftDisc rightDisc leftDisc.center rightDisc.center 1
example : productLift (atCenter leftDisc) (atCenter rightDisc) ≫ productFst _ _ =
    atCenter leftDisc := productLift_fst _ _
example : productLift (atCenter leftDisc) (atCenter rightDisc) ≫ productSnd _ _ =
    atCenter rightDisc := productLift_snd _ _
example : IsLimit (BinaryFan.mk (productFst leftDisc rightDisc) (productSnd leftDisc rightDisc)) :=
  productIsBinaryProduct _ _
example (f g : complexZero ⟶ complexProduct leftDisc rightDisc)
    (h₁ : f ≫ productFst _ _ = g ≫ productFst _ _)
    (h₂ : f ≫ productSnd _ _ = g ≫ productSnd _ _) : f = g :=
  product_hom_ext h₁ h₂
example : toZero leftDisc leftDisc.centerPoint = (complexZero).centerPoint := rfl
example : IsTerminal (complexZero) := zeroIsTerminal
example : HasFiniteProducts (HolomorphicPolydisc) := inferInstance
example : HasFiniteProducts (SmoothPolydisc) := inferInstance

private abbrev disc : HolomorphicPolydisc := centered (0 : Fin 1 → ℂ) 1 (by norm_num)
private abbrev small : HolomorphicPolydisc := centered (0 : Fin 1 → ℂ) (1 / 2) (by norm_num)
private lemma small_subset : small.carrier ⊆ disc.carrier := by
  intro z hz
  have hz' := (mem_carrier small z).mp hz
  apply (mem_carrier disc z).mpr
  intro i
  exact (hz' i).trans (by norm_num)
private def inclusion : small ⟶ disc :=
  centeredInclusion disc 0 (1 / 2) (by norm_num) small_subset
private lemma inclusion_open :
    (localMapStructure Holomorphic.complexMapClass).OpenEmbeddings inclusion :=
  ⟨centeredInclusionFun_isOpenEmbedding disc 0 (1 / 2) (by norm_num) small_subset,
    LocalMapClass.inclusion_inverse_mem disc 0 (1 / 2) (by norm_num) small_subset⟩
private theorem inclusionData : RegularOpenEmbedding (toTopCat Holomorphic.complexMapClass)
    (localMapStructure Holomorphic.complexMapClass).IsRegular inclusion :=
  (localMapStructure Holomorphic.complexMapClass).open_embedding inclusion inclusion_open

example (x : small.toOpen) : inclusionData.isOpenEmbedding.toHomeomorph.symm
    ⟨inclusion x, ⟨x, rfl⟩⟩ = x :=
  inclusionData.isOpenEmbedding.toHomeomorph.symm_apply_apply x
example (y : Set.range inclusion) : inclusion
    (inclusionData.isOpenEmbedding.toHomeomorph.symm y) = y.1 :=
  congrArg Subtype.val (inclusionData.isOpenEmbedding.toHomeomorph.apply_symm_apply y)
example : LocalMapClass.IsInverse (D := Holomorphic.complexMapClass)
    (centeredInclusionFun_isOpenEmbedding disc 0 (1 / 2) (by norm_num) small_subset) :=
  LocalMapClass.inclusion_inverse_mem disc 0 (1 / 2) (by norm_num) small_subset
example : Holomorphic.complexMapClass.IsMap (productFstFun leftDisc rightDisc) :=
  ProductMapClass.fst_mem _ _
example : MDifferentiable (modelWithCornersSelf ℂ (complexProduct leftDisc rightDisc).Ambient)
    (modelWithCornersSelf ℂ leftDisc.Ambient) (productFst leftDisc rightDisc) :=
  isMap_hom (productFst leftDisc rightDisc)

private lemma basis_covering {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (D : MapClass 𝕜) [LocalMapClass D] (P : RegularPolydisc D) :
    (localMapStructure D).IsOpenCovering
      (fun U (f : U ⟶ P) ↦ (localMapStructure D).Basis f) := by
  constructor
  · apply (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
      (toTopCat D ⋙ forget TopCat)).mpr
    intro x
    obtain ⟨U, k, hk, hx, _⟩ := (localMapStructure D).basis_neighborhood P
      Set.univ isOpen_univ x (Set.mem_univ x)
    exact ⟨U, k, hk, hx⟩
  · intro U f hf
    exact (localMapStructure D).basis_open f hf

private def cover : Presieve disc :=
  fun _ f ↦ (localMapStructure Holomorphic.complexMapClass).Basis f
private lemma cover_mem : (localMapStructure Holomorphic.complexMapClass).IsOpenCovering cover :=
  basis_covering Holomorphic.complexMapClass disc
example : cover inclusion :=
  MorphismProperty.ofHoms.mk (⟨disc, 0, 1 / 2, by norm_num, small_subset⟩ :
    Σ (Q : HolomorphicPolydisc) (c : Q.Ambient) (r : ℝ),
      {hr : 0 < r // (centered c r hr).carrier ⊆ Q.carrier})

example : Sieve.generate cover ∈ bodyTopology Holomorphic.complexMapClass disc :=
  (localMapStructure Holomorphic.complexMapClass).generate_mem_openTopology cover cover_mem
example : (bodyTopology Holomorphic.complexMapClass).Subcanonical := inferInstance
example : (bodyTopology Smooth.realMapClass).Subcanonical := inferInstance
example : (bodyTopology Holomorphic.complexMapClass).uliftYoneda.{1}.FullyFaithful :=
  (bodyTopology Holomorphic.complexMapClass).fullyFaithfulUliftYoneda.{1}
example (S : BodySheaf.{0, 1} Holomorphic.complexMapClass) :
    (HolomorphicPolydisc)ᵒᵖ ⥤ Type 1 := S.obj

private def quarter : disc.toOpen := ⟨fun _ ↦ ((1 / 4 : ℝ) : ℂ), by
  apply (mem_carrier disc _).mpr
  intro i
  change dist (((1 / 4 : ℝ) : ℂ)) 0 < 1
  rw [dist_zero_right, Complex.norm_real]
  norm_num⟩
private def threeQuarters : disc.toOpen := ⟨fun _ ↦ ((3 / 4 : ℝ) : ℂ), by
  apply (mem_carrier disc _).mpr
  intro i
  change dist (((3 / 4 : ℝ) : ℂ)) 0 < 1
  rw [dist_zero_right, Complex.norm_real]
  norm_num⟩

-- The inclusion is proper, not an isomorphism of the whole disc.
example : threeQuarters ∉ Set.range inclusion := by
  rintro ⟨x, hx⟩
  have h := (mem_carrier small x.1).mp x.2 0
  have hv : x.1 0 = ((3 / 4 : ℝ) : ℂ) := congrArg (fun y : disc.toOpen ↦ y.1 0) hx
  have hnorm : dist (x.1 0) 0 < 1 / 2 := h
  rw [hv, dist_zero_right, Complex.norm_real] at hnorm
  norm_num at hnorm

private lemma quarter_small : quarter.1 ∈ small.carrier := by
  apply (mem_carrier small _).mpr
  intro i
  change dist (((1 / 4 : ℝ) : ℂ)) 0 < 1 / 2
  rw [dist_zero_right, Complex.norm_real]
  norm_num

-- A centered chart around `quarter` inside the proper open image of `inclusion`.
example : ∃ (r : ℝ) (hr : 0 < r) (hsub : (centered quarter.1 r hr).carrier ⊆ disc.carrier),
    quarter ∈ Set.range (centeredInclusionFun disc quarter.1 r hr hsub) ∧
      Set.range (centeredInclusionFun disc quarter.1 r hr hsub) ⊆ Set.range inclusion :=
  exists_centeredInclusion_of_isOpen disc inclusionData.isOpenEmbedding.isOpen_range
    ⟨⟨quarter.1, quarter_small⟩, rfl⟩

private abbrev coordinate : Holomorphic.HolomorphicFunction disc :=
  ⟨fun x ↦ x.1 0,
    (ContinuousLinearMap.proj 0 : disc.Ambient →L[ℂ] ℂ).mdifferentiable.comp
      ((contMDiff_subtype_val (I := modelWithCornersSelf ℂ disc.Ambient)
        (n := 1)).mdifferentiable one_ne_zero)⟩
private abbrev square : Holomorphic.HolomorphicFunction disc := coordinate * coordinate

example : Holomorphic.HolomorphicFunction.eval disc quarter square = (1 / 16 : ℂ) := by
  rw [Holomorphic.HolomorphicFunction.eval_apply]
  change ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 / 16
  push_cast
  norm_num
example : Holomorphic.HolomorphicFunction.eval disc threeQuarters square = (9 / 16 : ℂ) := by
  rw [Holomorphic.HolomorphicFunction.eval_apply]
  change ((3 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) = 9 / 16
  push_cast
  norm_num
example : Holomorphic.HolomorphicFunction.ambientExtension disc square quarter.1 =
    (1 / 16 : ℂ) := by
  calc
    _ = (square : disc.toOpen → ℂ) quarter :=
      Holomorphic.HolomorphicFunction.ambientExtension_apply _ _ _
    _ = _ := by change ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 / 16; push_cast; norm_num
example : DifferentiableOn ℂ (Holomorphic.HolomorphicFunction.ambientExtension disc square)
    disc.carrier := Holomorphic.HolomorphicFunction.differentiableOn_ambientExtension _ _
example : (Holomorphic.HolomorphicFunction.zeroAlgEquiv.symm (7 : ℂ) :
    (complexZero).toOpen → ℂ) (complexZero).centerPoint = 7 :=
  Holomorphic.HolomorphicFunction.zeroAlgEquiv_symm_apply _ _
example : Holomorphic.HolomorphicFunction.zeroAlgEquiv
    (Holomorphic.HolomorphicFunction.zeroAlgEquiv.symm (7 : ℂ)) = 7 := by simp
example {A : Type*} [Semiring A] [Algebra ℂ A]
    (f g : Holomorphic.HolomorphicFunction (complexZero) →ₐ[ℂ] A) : f = g :=
  Holomorphic.HolomorphicFunction.zero_algHom_ext f g

private def pointMap : complexZero ⟶ disc :=
  homMk (fun _ ↦ quarter) (ConstantMapClass.const_mem (complexZero) disc quarter)
example : toZero disc ≫ pointMap =
    homMk (fun _ ↦ quarter) (ConstantMapClass.const_mem disc disc quarter) :=
  hom_ext fun _ ↦ rfl
example : Holomorphic.HolomorphicFunction.zeroAlgEquiv
    (Holomorphic.HolomorphicFunction.pullback pointMap square) = (1 / 16 : ℂ) := by
  rw [Holomorphic.HolomorphicFunction.zeroAlgEquiv_apply,
    Holomorphic.HolomorphicFunction.pullback_apply]
  change ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 / 16
  push_cast
  norm_num
example : Holomorphic.HolomorphicFunction.pullback (𝟙 disc) =
    AlgHom.id ℂ (Holomorphic.HolomorphicFunction disc) :=
  Holomorphic.HolomorphicFunction.pullback_id _
example : Holomorphic.HolomorphicFunction.pullback (pointMap ≫ toZero disc) =
    (Holomorphic.HolomorphicFunction.pullback pointMap).comp
      (Holomorphic.HolomorphicFunction.pullback (toZero disc)) :=
  Holomorphic.HolomorphicFunction.pullback_comp _ _
example : (Holomorphic.HolomorphicFunction.functor.map pointMap.op).hom =
    Holomorphic.HolomorphicFunction.pullback pointMap := rfl
example : Holomorphic.HolomorphicFunction.functor.obj (Opposite.op disc) =
    CommAlgCat.of ℂ (Holomorphic.HolomorphicFunction disc) := rfl

private def sections : cover.FamilyOfElements Holomorphic.HolomorphicFunction.presheaf :=
  fun _ f _ ↦ Holomorphic.HolomorphicFunction.pullback f square
private lemma sections_compatible : sections.Compatible :=
  Presieve.is_compatible_of_exists_amalgamation sections ⟨square, fun _ _ _ ↦ rfl⟩

example : (localMapStructure Holomorphic.complexMapClass).gluedFunction
    Holomorphic.HolomorphicFunction.descentData cover_mem sections quarter = (1 / 16 : ℂ) := by
  let c := (localMapStructure Holomorphic.complexMapClass).chosenCoverPoint cover_mem quarter
  have hpoint : c.2.1 c.2.2.val = quarter := c.2.2.property.2
  calc
    _ = (square : disc.toOpen → ℂ) (c.2.1 c.2.2.val) := rfl
    _ = (square : disc.toOpen → ℂ) quarter := congrArg (square : disc.toOpen → ℂ) hpoint
    _ = _ := by change ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 / 16; push_cast; norm_num
example : cover.IsSheafFor Holomorphic.HolomorphicFunction.presheaf :=
  Holomorphic.HolomorphicFunction.isSheafFor_of_isOpenCovering cover_mem
example : Presieve.IsSheaf (bodyTopology Holomorphic.complexMapClass)
    Holomorphic.HolomorphicFunction.presheaf :=
  Holomorphic.HolomorphicFunction.isSheaf

private abbrev realDisc : SmoothPolydisc := centered (0 : Fin 1 → ℝ) 1 (by norm_num)
private def realQuarter : realDisc.toOpen := ⟨fun _ ↦ 1 / 4, by
  apply (mem_carrier realDisc _).mpr
  intro i
  change dist (1 / 4 : ℝ) 0 < 1
  rw [dist_zero_right]
  norm_num⟩
private def realCoordinate : Smooth.SmoothFunction realDisc :=
  ⟨fun x ↦ x.1 0, (ContinuousLinearMap.proj 0 : realDisc.Ambient →L[ℝ] ℝ).contDiff.contMDiff.comp
    (contMDiff_subtype_val (I := modelWithCornersSelf ℝ realDisc.Ambient))⟩
private def realPolynomial : Smooth.SmoothFunction realDisc := realCoordinate * realCoordinate + 1
-- The model's algebra action uses the shared manifold precomposition map.
private abbrev realPullback {P Q : SmoothPolydisc} (f : P ⟶ Q) :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (SmoothPolydisc.homEquiv P Q f)
example : Smooth.SmoothFunction.eval realDisc realQuarter realPolynomial = (17 / 16 : ℝ) := by
  change (1 / 4 : ℝ) * (1 / 4) + 1 = 17 / 16
  norm_num
example : ContMDiff (modelWithCornersSelf ℝ realDisc.Ambient) (modelWithCornersSelf ℝ ℝ) ∞
    realPolynomial := realPolynomial.contMDiff
example : Presieve.IsSheaf (bodyTopology Smooth.realMapClass) Smooth.SmoothFunction.presheaf :=
  Smooth.SmoothFunction.isSheaf

-- Two proper centered charts `(-1, 1/3)` and `(-1/3, 1)` cover `(-1, 1)` and overlap.
private def chartCenter : Bool → realDisc.Ambient
  | true => fun _ ↦ 1 / 3
  | false => fun _ ↦ -1 / 3
private abbrev chart (i : Bool) : SmoothPolydisc := centered (chartCenter i) (2 / 3) (by norm_num)
private lemma chart_subset (i : Bool) : (chart i).carrier ⊆ realDisc.carrier := by
  intro z hz
  apply (mem_carrier realDisc z).mpr
  intro j
  have hj := (mem_carrier (chart i) z).mp hz j
  change dist (z j) 0 < 1
  rw [Real.dist_eq, sub_zero, abs_lt]
  cases i
  · change dist (z j) (-1 / 3) < 2 / 3 at hj
    rw [Real.dist_eq, abs_lt] at hj
    constructor <;> linarith [hj.1, hj.2]
  · change dist (z j) (1 / 3) < 2 / 3 at hj
    rw [Real.dist_eq, abs_lt] at hj
    constructor <;> linarith [hj.1, hj.2]
private def chartArrow (i : Bool) : chart i ⟶ realDisc :=
  centeredInclusion realDisc (chartCenter i) (2 / 3) (by norm_num) (chart_subset i)
private def twoChartCover : Presieve realDisc := Presieve.ofArrows chart chartArrow

private lemma twoChartCover_mem :
    (localMapStructure Smooth.realMapClass).IsOpenCovering twoChartCover := by
  constructor
  · apply (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff
      (toTopCat Smooth.realMapClass ⋙ forget TopCat)).mpr
    intro (x : realDisc.toOpen)
    have hx := (mem_carrier realDisc x.1).mp x.2 0
    change dist (x.1 0) 0 < 1 at hx
    rw [Real.dist_eq, sub_zero, abs_lt] at hx
    by_cases hneg : x.1 0 < 1 / 3
    · refine ⟨false, ⟨x.1, (mem_carrier (chart false) x.1).mpr fun j ↦ ?_⟩, rfl⟩
      obtain rfl : j = 0 := Subsingleton.elim j 0
      change dist (x.1 0) (-1 / 3) < 2 / 3
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    · refine ⟨true, ⟨x.1, (mem_carrier (chart true) x.1).mpr fun j ↦ ?_⟩, rfl⟩
      obtain rfl : j = 0 := Subsingleton.elim j 0
      change dist (x.1 0) (1 / 3) < 2 / 3
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  · intro U f hf
    obtain ⟨i⟩ := hf
    exact ⟨centeredInclusionFun_isOpenEmbedding realDisc (chartCenter i) (2 / 3) (by norm_num)
        (chart_subset i),
      LocalMapClass.inclusion_inverse_mem realDisc (chartCenter i) (2 / 3) (by norm_num)
        (chart_subset i)⟩

private def leftPoint : realDisc.toOpen := ⟨fun _ ↦ -1 / 2, by
  apply (mem_carrier realDisc _).mpr
  intro j
  change dist (-1 / 2 : ℝ) 0 < 1
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> norm_num⟩

-- The right chart is proper: it misses `-1/2`.
example : leftPoint ∉ Set.range (chartArrow true) := by
  rintro ⟨y, hy⟩
  have h := (mem_carrier (chart true) y.1).mp y.2 0
  have hv : y.1 0 = -1 / 2 := congrArg (fun z : realDisc.toOpen ↦ z.1 0) hy
  change dist (y.1 0) (1 / 3) < 2 / 3 at h
  rw [hv, Real.dist_eq, abs_lt] at h
  linarith [h.1]

private def chartSections : twoChartCover.FamilyOfElements Smooth.SmoothFunction.presheaf :=
  fun _ f _ ↦ realPullback f realPolynomial
private lemma chartSections_compatible : chartSections.Compatible :=
  Presieve.is_compatible_of_exists_amalgamation chartSections ⟨realPolynomial, fun _ _ _ ↦ rfl⟩
private def chartGlue : Smooth.SmoothFunction realDisc :=
  (Smooth.SmoothFunction.isSheafFor_of_isOpenCovering twoChartCover_mem).amalgamate
    chartSections chartSections_compatible

example : chartGlue = realPolynomial := by
  apply (Smooth.SmoothFunction.isSheafFor_of_isOpenCovering twoChartCover_mem).isSeparatedFor.ext
  intro U f hf
  exact (Smooth.SmoothFunction.isSheafFor_of_isOpenCovering twoChartCover_mem).valid_glue
    chartSections_compatible f hf

private def originLeft : (chart false).toOpen := ⟨fun _ ↦ 0, by
  apply (mem_carrier (chart false) _).mpr
  intro j
  change dist (0 : ℝ) (-1 / 3) < 2 / 3
  rw [Real.dist_eq, abs_lt]
  constructor <;> norm_num⟩

-- At the overlap point `0`, the glued function takes the value of the left chart's section.
example : chartGlue (chartArrow false originLeft) = 1 := by
  have h := (Smooth.SmoothFunction.isSheafFor_of_isOpenCovering twoChartCover_mem).valid_glue
    chartSections_compatible (chartArrow false) (Presieve.ofArrows.mk false)
  have hAt := congrArg (fun q : Smooth.SmoothFunction (chart false) ↦ q originLeft) h
  change chartGlue (chartArrow false originLeft) =
    realPolynomial (chartArrow false originLeft) at hAt
  rw [hAt]
  change (0 : ℝ) * 0 + 1 = 1
  norm_num

-- Smooth pullback along the nonidentity chart inclusion, and its functor laws.
example : realPullback (chartArrow false) realPolynomial originLeft = 1 := by
  rw [ContMDiffMap.compRightAlgHom_eval]
  change (0 : ℝ) * 0 + 1 = 1
  norm_num
example : realPullback (𝟙 realDisc) = AlgHom.id ℝ _ :=
  ContMDiffMap.compRightAlgHom_id ℝ ℝ
example : realPullback (chartArrow false ≫ 𝟙 realDisc) =
    (realPullback (chartArrow false)).comp (realPullback (𝟙 realDisc)) := by
  simpa only [realPullback, SmoothPolydisc.homEquiv_comp] using
    ContMDiffMap.compRightAlgHom_comp ℝ ℝ
      (SmoothPolydisc.homEquiv _ _ (chartArrow false))
      (SmoothPolydisc.homEquiv _ _ (𝟙 realDisc))
example : (Smooth.SmoothFunction.functor.map (chartArrow false).op).hom =
    realPullback (chartArrow false) := rfl

-- Halving and squaring are noncommuting self-maps of positive-dimensional bodies.
private def halveBody {𝕜 : Type*} [RCLike 𝕜]
    (x : (unit 𝕜 1).toOpen) : (unit 𝕜 1).toOpen :=
  ⟨(1 / 2 : 𝕜) • x.1, by
    apply (mem_carrier (unit 𝕜 1) _).mpr
    intro i
    have hx := (mem_carrier (unit 𝕜 1) x.1).mp x.2 i
    change dist (x.1 i) 0 < 1 at hx
    rw [dist_zero_right] at hx
    have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
    change dist ((1 / 2 : 𝕜) * x.1 i) 0 < 1
    rw [dist_zero_right, norm_mul, hhalf]
    linarith⟩

private def squareBody {𝕜 : Type*} [RCLike 𝕜]
    (x : (unit 𝕜 1).toOpen) : (unit 𝕜 1).toOpen :=
  ⟨x.1 * x.1, by
    apply (mem_carrier (unit 𝕜 1) _).mpr
    intro i
    have hx := (mem_carrier (unit 𝕜 1) x.1).mp x.2 i
    change dist (x.1 i) 0 < 1 at hx
    rw [dist_zero_right] at hx
    change dist (x.1 i * x.1 i) 0 < 1
    rw [dist_zero_right, norm_mul]
    calc
      ‖x.1 i‖ * ‖x.1 i‖ ≤ 1 * ‖x.1 i‖ :=
        mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
      _ < 1 := by simpa only [one_mul] using hx⟩

private def halfPoint (𝕜 : Type*) [RCLike 𝕜] : (unit 𝕜 1).toOpen :=
  ⟨fun _ ↦ 1 / 2, by
    apply (mem_carrier (unit 𝕜 1) _).mpr
    intro i
    change dist (1 / 2 : 𝕜) 0 < 1
    norm_num [dist_zero_right, norm_div]⟩

private def complexHalve : disc ⟶ disc := homMk (halveBody (𝕜 := ℂ)) (by
  apply (MDifferentiable.subtypeVal_comp_iff disc.toOpen _).mp
  exact ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ disc.Ambient).mdifferentiable.comp
    ((contMDiff_subtype_val (I := modelWithCornersSelf ℂ disc.Ambient)
      (n := 1)).mdifferentiable one_ne_zero))
private def complexSquare : disc ⟶ disc := homMk (squareBody (𝕜 := ℂ)) (by
  apply (MDifferentiable.subtypeVal_comp_iff disc.toOpen _).mp
  have hval := (contMDiff_subtype_val (I := modelWithCornersSelf ℂ disc.Ambient)
    (U := disc.toOpen) (n := 1)).mdifferentiable one_ne_zero
  exact hval.mul hval)

private lemma complex_halve_then_square :
    Holomorphic.HolomorphicFunction.eval disc (halfPoint ℂ)
      (Holomorphic.HolomorphicFunction.pullback (complexHalve ≫ complexSquare) coordinate) =
        (1 / 16 : ℂ) := by
  rw [Holomorphic.HolomorphicFunction.pullback_comp]
  change ((1 / 2 : ℂ) * (1 / 2)) * ((1 / 2) * (1 / 2)) = 1 / 16
  norm_num
private lemma complex_square_then_halve :
    Holomorphic.HolomorphicFunction.eval disc (halfPoint ℂ)
      (Holomorphic.HolomorphicFunction.pullback (complexSquare ≫ complexHalve) coordinate) =
        (1 / 8 : ℂ) := by
  rw [Holomorphic.HolomorphicFunction.pullback_comp]
  change (1 / 2 : ℂ) * ((1 / 2) * (1 / 2)) = 1 / 8
  norm_num
example : complexHalve ≫ complexSquare ≠ complexSquare ≫ complexHalve := by
  intro h
  have hAt := congrArg (fun f : disc ⟶ disc ↦ Holomorphic.HolomorphicFunction.eval disc
    (halfPoint ℂ) (Holomorphic.HolomorphicFunction.pullback f coordinate)) h
  have hbad := complex_halve_then_square.symm.trans (hAt.trans complex_square_then_halve)
  norm_num at hbad

private def realHalve : realDisc ⟶ realDisc := homMk (halveBody (𝕜 := ℝ)) (by
  apply (ContMDiff.subtypeVal_comp_iff realDisc.toOpen _).mp
  exact ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ realDisc.Ambient).contDiff.contMDiff.comp
    (contMDiff_subtype_val (I := modelWithCornersSelf ℝ realDisc.Ambient)))
private def realSquare : realDisc ⟶ realDisc := homMk (squareBody (𝕜 := ℝ)) (by
  apply (ContMDiff.subtypeVal_comp_iff realDisc.toOpen _).mp
  have hval := contMDiff_subtype_val (I := modelWithCornersSelf ℝ realDisc.Ambient)
    (U := realDisc.toOpen) (n := ∞)
  apply contMDiff_pi_module_iff.mpr
  intro i
  have hi := (ContinuousLinearMap.proj i : realDisc.Ambient →L[ℝ] ℝ).contDiff.contMDiff.comp hval
  exact hi.mul hi)

-- The bundled morphism comparison is tested in both directions on a nonidentity map.
example : (SmoothPolydisc.homEquiv realDisc realDisc).symm
    (SmoothPolydisc.homEquiv realDisc realDisc realHalve) = realHalve :=
  (SmoothPolydisc.homEquiv _ _).symm_apply_apply _
example (f : ContMDiffMap (modelWithCornersSelf ℝ realDisc.Ambient)
    (modelWithCornersSelf ℝ realDisc.Ambient) realDisc.toOpen realDisc.toOpen ∞) :
    SmoothPolydisc.homEquiv realDisc realDisc ((SmoothPolydisc.homEquiv _ _).symm f) = f :=
  (SmoothPolydisc.homEquiv _ _).apply_symm_apply f
example : (SmoothPolydisc.homEquiv realDisc realDisc realHalve (halfPoint ℝ)).1 0 =
    (1 / 4 : ℝ) := by
  rw [SmoothPolydisc.homEquiv_apply]
  change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
  norm_num
example : ((SmoothPolydisc.homEquiv realDisc realDisc).symm
    (SmoothPolydisc.homEquiv realDisc realDisc realHalve) (halfPoint ℝ)).1 0 = (1 / 4 : ℝ) := by
  rw [SmoothPolydisc.homEquiv_symm_apply, SmoothPolydisc.homEquiv_apply]
  change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
  norm_num

private lemma real_halve_then_square :
    Smooth.SmoothFunction.eval realDisc (halfPoint ℝ)
      (realPullback (realHalve ≫ realSquare) realCoordinate) =
        (1 / 16 : ℝ) := by
  change ((1 / 2 : ℝ) * (1 / 2)) * ((1 / 2) * (1 / 2)) = 1 / 16
  norm_num
private lemma real_square_then_halve :
    Smooth.SmoothFunction.eval realDisc (halfPoint ℝ)
      (realPullback (realSquare ≫ realHalve) realCoordinate) =
        (1 / 8 : ℝ) := by
  change (1 / 2 : ℝ) * ((1 / 2) * (1 / 2)) = 1 / 8
  norm_num
example : realHalve ≫ realSquare ≠ realSquare ≫ realHalve := by
  intro h
  have hAt := congrArg (fun f : realDisc ⟶ realDisc ↦ Smooth.SmoothFunction.eval realDisc
    (halfPoint ℝ) (realPullback f realCoordinate)) h
  have hbad := real_halve_then_square.symm.trans (hAt.trans real_square_then_halve)
  norm_num at hbad

-- Conjugation is continuous and real-smooth, but neither a holomorphic scalar section nor a
-- morphism of the complex body category. Its real derivative fails Cauchy–Riemann at zero.
open scoped ComplexConjugate

private def conjugateCoordinate (x : disc.toOpen) : ℂ := conj (x.1 0)
example : Continuous conjugateCoordinate :=
  Complex.continuous_conj.comp ((continuous_apply 0).comp continuous_subtype_val)
example : ContMDiff (modelWithCornersSelf ℝ disc.Ambient) (modelWithCornersSelf ℝ ℂ) ∞
    conjugateCoordinate :=
  Complex.conjCLE.contDiff.contMDiff.comp
    ((ContinuousLinearMap.proj 0 : disc.Ambient →L[ℝ] ℂ).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := modelWithCornersSelf ℝ disc.Ambient)))

private lemma conj_not_differentiableAt_zero : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) 0 := by
  intro h
  have hCR := (differentiableAt_complex_iff_differentiableAt_real.mp h).2
  have hderiv : fderiv ℝ (conj : ℂ → ℂ) 0 = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.fderiv
  rw [hderiv] at hCR
  have hbad : (-Complex.I : ℂ) = Complex.I := by
    simpa [Complex.conjCLE_apply, smul_eq_mul] using hCR
  have him := congrArg Complex.im hbad
  norm_num at him

private lemma conjugateCoordinate_not_regular :
    ¬ MDifferentiable (modelWithCornersSelf ℂ disc.Ambient) (modelWithCornersSelf ℂ ℂ)
      conjugateCoordinate := by
  intro h
  let x : disc.toOpen := disc.centerPoint
  have hAt := (mdifferentiableAt_subtype_iff disc.toOpen
    (fun z : disc.Ambient ↦ conj (z 0)) x).mp (h x)
  let diagonal : ℂ →L[ℂ] disc.Ambient :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have hcomp := hAt.differentiableAt.comp (f := (diagonal : ℂ → disc.Ambient))
    0 diagonal.differentiableAt
  exact conj_not_differentiableAt_zero hcomp

example : ¬ ∃ f : Holomorphic.HolomorphicFunction disc,
    (f : disc.toOpen → ℂ) = conjugateCoordinate := by
  rintro ⟨f, hf⟩
  exact conjugateCoordinate_not_regular (hf ▸ f.2)

private def conjugateBody (x : disc.toOpen) : disc.toOpen :=
  ⟨fun i ↦ conj (x.1 i), by
    apply (mem_carrier disc _).mpr
    intro i
    have hx := (mem_carrier disc x.1).mp x.2 i
    change dist (x.1 i) 0 < 1 at hx
    change dist (conj (x.1 i)) 0 < 1
    simpa only [dist_zero_right, Complex.norm_conj] using hx⟩
example : Continuous conjugateBody := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp continuous_subtype_val)
example : ¬ Holomorphic.complexMapClass.IsMap conjugateBody := by
  intro h
  exact conjugateCoordinate_not_regular (coordinate.2.comp h)
example : ¬ ∃ f : disc ⟶ disc, ∀ x, f x = conjugateBody x := by
  rintro ⟨f, hf⟩
  have hmap : Holomorphic.complexMapClass.IsMap conjugateBody := funext hf ▸ isMap_hom f
  exact conjugateCoordinate_not_regular (coordinate.2.comp hmap)

-- A second regularity on the same field coexists with holomorphic regularity. Conjugation
-- becomes a morphism for real-smooth complex bodies while it remains excluded above.
private def complexAsRealMapClass : MapClass ℂ where
  IsMap := fun {P Q} f ↦ ContMDiff (modelWithCornersSelf ℝ P.Ambient)
    (modelWithCornersSelf ℝ Q.Ambient) ∞ f
  id_mem _ := contMDiff_id
  comp_mem hf hg := hg.comp hf
  continuous hf := hf.continuous
private abbrev realSmoothComplexDisc : RegularPolydisc complexAsRealMapClass := Polydisc.unit ℂ 1
private def realSmoothConjugation : realSmoothComplexDisc ⟶ realSmoothComplexDisc :=
  homMk (D := complexAsRealMapClass) conjugateBody (by
    apply (ContMDiff.subtypeVal_comp_iff realSmoothComplexDisc.toOpen _).mp
    apply contMDiff_pi_module_iff.mpr
    intro i
    exact Complex.conjCLE.contDiff.contMDiff.comp
      ((ContinuousLinearMap.proj i : realSmoothComplexDisc.Ambient →L[ℝ] ℂ).contDiff.contMDiff.comp
        (contMDiff_subtype_val (I := modelWithCornersSelf ℝ realSmoothComplexDisc.Ambient))))
example : Category (RegularPolydisc complexAsRealMapClass) := inferInstance
example : Category HolomorphicPolydisc := inferInstance
example (x : realSmoothComplexDisc.toOpen) : realSmoothConjugation x = conjugateBody x := rfl
example : complexAsRealMapClass.IsMap conjugateBody := isMap_hom realSmoothConjugation

#print axioms SyntheticDifferentialGeometry.Polydisc.productIsBinaryProduct
#print axioms SyntheticDifferentialGeometry.Polydisc.zeroIsTerminal
#print axioms SyntheticDifferentialGeometry.Polydisc.localMapStructure
#print axioms SyntheticDifferentialGeometry.Smooth.realLocalMapClass
#print axioms SyntheticDifferentialGeometry.Holomorphic.complexLocalMapClass
#print axioms SyntheticDifferentialGeometry.Holomorphic.HolomorphicFunction.zeroAlgEquiv
#print axioms SyntheticDifferentialGeometry.Holomorphic.HolomorphicFunction.isSheaf
#print axioms SyntheticDifferentialGeometry.Smooth.SmoothFunction.isSheaf

end PolydiscBodyTests

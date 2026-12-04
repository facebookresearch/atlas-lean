/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.SyntheticDifferentialGeometry.Holomorphic.Functions
import Domains.SyntheticDifferentialGeometry.Smooth.PolydiscFunctions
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
variable [MapClass 𝕜]
example [ConstantMapClass 𝕜] : HasTerminal (Polydisc 𝕜) := inferInstance
example [ProductMapClass 𝕜] : HasBinaryProducts (Polydisc 𝕜) := inferInstance
end WeakHypotheses

private abbrev leftDisc : Polydisc ℂ := centered (fun _ : Fin 1 ↦ 2) 1 (by norm_num)
private abbrev rightDisc : Polydisc ℂ := centered (Fin.cases 3 (fun _ : Fin 1 ↦ 5)) 1 (by norm_num)

example : (product leftDisc rightDisc).dimension = 3 := rfl
example : productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center) 0 = 2 := by
  exact productMerge_castAdd leftDisc rightDisc leftDisc.center rightDisc.center 0
example : productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center) 1 = 3 := by
  exact productMerge_natAdd leftDisc rightDisc leftDisc.center rightDisc.center 0
example : productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center) 2 = 5 := by
  exact productMerge_natAdd leftDisc rightDisc leftDisc.center rightDisc.center 1
example : productRight (zero ℂ) rightDisc
    (productMerge (zero ℂ) rightDisc ((zero ℂ).center, rightDisc.center)) 1 = 5 := by
  exact productMerge_natAdd (zero ℂ) rightDisc (zero ℂ).center rightDisc.center 1
example : productLeft leftDisc rightDisc
    (productMerge leftDisc rightDisc (leftDisc.center, rightDisc.center)) 0 = 2 := by
  exact productMerge_castAdd leftDisc rightDisc leftDisc.center rightDisc.center 0
example (z : (product leftDisc rightDisc).Ambient) :
    productMerge leftDisc rightDisc (productLeft _ _ z, productRight _ _ z) = z :=
  productMerge_left_right _ _ z
example : (unit ℂ 2).dimension = 2 := rfl
example : (unit ℂ 2).radius 1 = 1 := rfl
example : zero ℂ = unit ℂ 0 := rfl

private def atCenter (P : Polydisc ℂ) : zero ℂ ⟶ P :=
  homMk (fun _ ↦ P.centerPoint) (ConstantMapClass.const_mem (zero ℂ) P P.centerPoint)

example : (productLift (atCenter leftDisc) (atCenter rightDisc)
      ((zero ℂ).centerPoint)).1 2 = 5 := by
  exact productMerge_natAdd leftDisc rightDisc leftDisc.center rightDisc.center 1
example : productLift (atCenter leftDisc) (atCenter rightDisc) ≫ productFst _ _ =
    atCenter leftDisc := productLift_fst _ _
example : productLift (atCenter leftDisc) (atCenter rightDisc) ≫ productSnd _ _ =
    atCenter rightDisc := productLift_snd _ _
example : IsLimit (BinaryFan.mk (productFst leftDisc rightDisc) (productSnd leftDisc rightDisc)) :=
  productIsBinaryProduct _ _
example (f g : zero ℂ ⟶ product leftDisc rightDisc)
    (h₁ : f ≫ productFst _ _ = g ≫ productFst _ _)
    (h₂ : f ≫ productSnd _ _ = g ≫ productSnd _ _) : f = g :=
  product_hom_ext h₁ h₂
example : toZero leftDisc leftDisc.centerPoint = (zero ℂ).centerPoint := rfl
example : IsTerminal (zero ℂ) := zeroIsTerminal
example : HasFiniteProducts (Polydisc ℂ) := inferInstance
example : HasFiniteProducts (Polydisc ℝ) := inferInstance

private abbrev disc : Polydisc ℂ := centered (0 : Fin 1 → ℂ) 1 (by norm_num)
private abbrev small : Polydisc ℂ := centered (0 : Fin 1 → ℂ) (1 / 2) (by norm_num)
private lemma small_subset : small.carrier ⊆ disc.carrier := by
  intro z hz
  have hz' := (mem_carrier small z).mp hz
  apply (mem_carrier disc z).mpr
  intro i
  exact (hz' i).trans (by norm_num)
private def inclusion : small ⟶ disc :=
  centeredInclusion disc 0 (1 / 2) (by norm_num) small_subset
private lemma inclusion_open : (localMapStructure (𝕜 := ℂ)).OpenEmbeddings inclusion :=
  ⟨centeredInclusionFun_isOpenEmbedding disc 0 (1 / 2) (by norm_num) small_subset,
    LocalMapClass.inclusion_inverse_mem disc 0 (1 / 2) (by norm_num) small_subset⟩
private theorem inclusionData : RegularOpenEmbedding (toTopCat (𝕜 := ℂ))
    (localMapStructure (𝕜 := ℂ)).IsRegular inclusion :=
  (localMapStructure (𝕜 := ℂ)).open_embedding inclusion inclusion_open

example (x : small.toOpen) : inclusionData.isOpenEmbedding.toHomeomorph.symm
    ⟨inclusion x, ⟨x, rfl⟩⟩ = x :=
  inclusionData.isOpenEmbedding.toHomeomorph.symm_apply_apply x
example (y : Set.range inclusion) : inclusion
    (inclusionData.isOpenEmbedding.toHomeomorph.symm y) = y.1 :=
  congrArg Subtype.val (inclusionData.isOpenEmbedding.toHomeomorph.apply_symm_apply y)
example : LocalMapClass.IsInverse
    (centeredInclusionFun_isOpenEmbedding disc 0 (1 / 2) (by norm_num) small_subset) :=
  LocalMapClass.inclusion_inverse_mem disc 0 (1 / 2) (by norm_num) small_subset
example : MapClass.IsMap (productFstFun leftDisc rightDisc) :=
  ProductMapClass.fst_mem _ _
example : MDifferentiable (modelWithCornersSelf ℂ (product leftDisc rightDisc).Ambient)
    (modelWithCornersSelf ℂ leftDisc.Ambient) (productFst leftDisc rightDisc) :=
  isMap_hom (productFst leftDisc rightDisc)

private lemma basis_covering {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MapClass 𝕜]
    [LocalMapClass 𝕜] (P : Polydisc 𝕜) :
    (localMapStructure (𝕜 := 𝕜)).IsOpenCovering
      (fun U (f : U ⟶ P) ↦ (localMapStructure (𝕜 := 𝕜)).Basis f) := by
  constructor
  · apply (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
      (toTopCat (𝕜 := 𝕜) ⋙ forget TopCat)).mpr
    intro x
    obtain ⟨U, k, hk, hx, _⟩ := (localMapStructure (𝕜 := 𝕜)).basis_neighborhood P
      Set.univ isOpen_univ x (Set.mem_univ x)
    exact ⟨U, k, hk, hx⟩
  · intro U f hf
    exact (localMapStructure (𝕜 := 𝕜)).basis_open f hf

private def cover : Presieve disc := fun _ f ↦ (localMapStructure (𝕜 := ℂ)).Basis f
private lemma cover_mem : (localMapStructure (𝕜 := ℂ)).IsOpenCovering cover := basis_covering disc
example : cover inclusion :=
  MorphismProperty.ofHoms.mk (⟨disc, 0, 1 / 2, by norm_num, small_subset⟩ :
    Σ (Q : Polydisc ℂ) (c : Q.Ambient) (r : ℝ),
      {hr : 0 < r // (centered c r hr).carrier ⊆ Q.carrier})

example : Sieve.generate cover ∈ bodyTopology (𝕜 := ℂ) disc :=
  (localMapStructure (𝕜 := ℂ)).generate_mem_openTopology cover cover_mem
example : (bodyTopology (𝕜 := ℂ)).Subcanonical := inferInstance
example : (bodyTopology (𝕜 := ℝ)).Subcanonical := inferInstance
example : (bodyTopology (𝕜 := ℂ)).uliftYoneda.{1}.FullyFaithful :=
  (bodyTopology (𝕜 := ℂ)).fullyFaithfulUliftYoneda.{1}
example (S : BodySheaf.{0, 1} (𝕜 := ℂ)) : (Polydisc ℂ)ᵒᵖ ⥤ Type 1 := S.obj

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
    (zero ℂ).toOpen → ℂ) (zero ℂ).centerPoint = 7 :=
  Holomorphic.HolomorphicFunction.zeroAlgEquiv_symm_apply _ _
example : Holomorphic.HolomorphicFunction.zeroAlgEquiv
    (Holomorphic.HolomorphicFunction.zeroAlgEquiv.symm (7 : ℂ)) = 7 := by simp
example {A : Type*} [Semiring A] [Algebra ℂ A]
    (f g : Holomorphic.HolomorphicFunction (zero ℂ) →ₐ[ℂ] A) : f = g :=
  Holomorphic.HolomorphicFunction.zero_algHom_ext f g

private def pointMap : zero ℂ ⟶ disc :=
  homMk (fun _ ↦ quarter) (ConstantMapClass.const_mem (zero ℂ) disc quarter)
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

example : (localMapStructure (𝕜 := ℂ)).gluedFunction
    Holomorphic.HolomorphicFunction.descentData cover_mem sections quarter = (1 / 16 : ℂ) := by
  let c := (localMapStructure (𝕜 := ℂ)).chosenCoverPoint cover_mem quarter
  have hpoint : c.2.1 c.2.2.val = quarter := c.2.2.property.2
  calc
    _ = (square : disc.toOpen → ℂ) (c.2.1 c.2.2.val) := rfl
    _ = (square : disc.toOpen → ℂ) quarter := congrArg (square : disc.toOpen → ℂ) hpoint
    _ = _ := by change ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 / 16; push_cast; norm_num
example : cover.IsSheafFor Holomorphic.HolomorphicFunction.presheaf :=
  Holomorphic.HolomorphicFunction.isSheafFor_of_isOpenCovering cover_mem
example : Presieve.IsSheaf (bodyTopology (𝕜 := ℂ)) Holomorphic.HolomorphicFunction.presheaf :=
  Holomorphic.HolomorphicFunction.isSheaf

private abbrev realDisc : Polydisc ℝ := centered (0 : Fin 1 → ℝ) 1 (by norm_num)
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
example : Smooth.SmoothFunction.eval realDisc realQuarter realPolynomial = (17 / 16 : ℝ) := by
  change (1 / 4 : ℝ) * (1 / 4) + 1 = 17 / 16
  norm_num
example : ContMDiff (modelWithCornersSelf ℝ realDisc.Ambient) (modelWithCornersSelf ℝ ℝ) ∞
    realPolynomial := realPolynomial.contMDiff
example : Presieve.IsSheaf (bodyTopology (𝕜 := ℝ)) Smooth.SmoothFunction.presheaf :=
  Smooth.SmoothFunction.isSheaf

-- Two proper centered charts `(-1, 1/3)` and `(-1/3, 1)` cover `(-1, 1)` and overlap.
private def chartCenter : Bool → realDisc.Ambient
  | true => fun _ ↦ 1 / 3
  | false => fun _ ↦ -1 / 3
private abbrev chart (i : Bool) : Polydisc ℝ := centered (chartCenter i) (2 / 3) (by norm_num)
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
    (localMapStructure (𝕜 := ℝ)).IsOpenCovering twoChartCover := by
  constructor
  · apply (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff
      (toTopCat (𝕜 := ℝ) ⋙ forget TopCat)).mpr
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
  fun _ f _ ↦ Smooth.SmoothFunction.pullback f realPolynomial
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
example : Smooth.SmoothFunction.pullback (chartArrow false) realPolynomial originLeft = 1 := by
  rw [Smooth.SmoothFunction.pullback_apply]
  change (0 : ℝ) * 0 + 1 = 1
  norm_num
example : Smooth.SmoothFunction.pullback (𝟙 realDisc) = AlgHom.id ℝ _ :=
  Smooth.SmoothFunction.pullback_id realDisc
example : Smooth.SmoothFunction.pullback (chartArrow false ≫ 𝟙 realDisc) =
    (Smooth.SmoothFunction.pullback (chartArrow false)).comp
      (Smooth.SmoothFunction.pullback (𝟙 realDisc)) :=
  Smooth.SmoothFunction.pullback_comp _ _
example : (Smooth.SmoothFunction.functor.map (chartArrow false).op).hom =
    Smooth.SmoothFunction.pullback (chartArrow false) := rfl

#print axioms SyntheticDifferentialGeometry.Polydisc.productIsBinaryProduct
#print axioms SyntheticDifferentialGeometry.Polydisc.zeroIsTerminal
#print axioms SyntheticDifferentialGeometry.Polydisc.localMapStructure
#print axioms SyntheticDifferentialGeometry.Smooth.realLocalMapClass
#print axioms SyntheticDifferentialGeometry.Holomorphic.complexLocalMapClass
#print axioms SyntheticDifferentialGeometry.Holomorphic.HolomorphicFunction.zeroAlgEquiv
#print axioms SyntheticDifferentialGeometry.Holomorphic.HolomorphicFunction.isSheaf
#print axioms SyntheticDifferentialGeometry.Smooth.SmoothFunction.isSheaf

end PolydiscBodyTests

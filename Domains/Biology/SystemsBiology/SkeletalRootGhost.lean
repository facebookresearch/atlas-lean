/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Barycentric ghost curves for root skeletons -/

@[expose] public section

open Set
open scoped NNReal InnerProductSpace

namespace RootSystemMeasure

/-- If each selected rescaled limb `gᵢ` is `Kᵢ`-Lipschitz on its own depth domain `Dᵢ`, then
its barycentric ghost curve `l ↦ ∑ wᵢ gᵢ(l)` is Lipschitz on the intersection of the domains,
with constant `∑ wᵢ Kᵢ`. The horizontal space is real normed, the family finite, and the weights
nonnegative; the estimate does not require their sum to be one.

Sources: Kim, Pass and Schneider, Definition 3.8 (equation (3-1)),
https://doi.org/10.2140/paa.2020.2.581; the explicit Lipschitz bound is derived here. -/
theorem lipschitzOnWith_ghostCurve {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w K : ι → ℝ≥0) (D : ι → Set ℝ) (g : ι → ℝ → E)
    (hg : ∀ i, LipschitzOnWith (K i) (g i) (D i)) :
    LipschitzOnWith (∑ i, w i * K i) (fun l ↦ ∑ i, (w i : ℝ) • g i l) (⋂ i, D i) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro l hl z hz
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i, ‖(w i : ℝ) • (g i l - g i z)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ((w i : ℝ) * K i) * dist l z := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w i).coe_nonneg, ← dist_eq_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lipschitzOnWith_iff_dist_le_mul.mp (hg i) l
        (mem_iInter.mp hl i) z (mem_iInter.mp hz i)) (w i).coe_nonneg
    _ = _ := by simp [Finset.sum_mul]

/-- In a second-countable real normed space with its Borel σ-algebra, consider a finite family of
finite sets of horizontal positions and arbitrary real weights. If a joint probability law lies
almost surely in those sets coordinate by coordinate, its barycentric image lies almost surely
in the finite set of weighted sums. No optimality or hypothesis on the atom masses is required.

Sources: Kim, Pass and Schneider, discussion following Definition 3.8 in §3A,
https://doi.org/10.2140/paa.2020.2.581; the finite-support pushforward step is derived here. -/
theorem ae_mem_ghost_image {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (w : ι → ℝ) (s : ι → Finset E) (π : MeasureTheory.ProbabilityMeasure (ι → E))
    (hs : ∀ i, ∀ᵐ z ∂(π : MeasureTheory.Measure (ι → E)), z i ∈ s i) :
    ∀ᵐ x ∂((π.map fun z ↦ ∑ i, w i • z i) : MeasureTheory.Measure E),
      x ∈ (fun z : ι → E ↦ ∑ i, w i • z i) '' (Set.univ.pi fun i ↦ (s i : Set E)) := by
  classical
  let G : (ι → E) → E := fun z ↦ ∑ i, w i • z i
  have hG : Measurable G := (by fun_prop : Continuous G).measurable
  have hfin : (Set.univ.pi fun i ↦ (s i : Set E)).Finite :=
    Set.Finite.pi fun i ↦ (s i).finite_toSet
  apply (MeasureTheory.ae_map_iff hG.aemeasurable (hfin.image G).measurableSet).2
  filter_upwards [MeasureTheory.ae_all_iff.mpr hs] with z hz
  exact ⟨z, fun i _ ↦ hz i, rfl⟩

open MeasureTheory

/-- If a Borel measure on real depth and a second-countable metric horizontal space has depth
marginal absolutely continuous with respect to Lebesgue measure, then it is absolutely
continuous with respect to one-dimensional Hausdorff measure on the product. No premise about
branches is needed: the depth projection is 1-Lipschitz, so a Hausdorff-null set projects to a
Lebesgue-null set of depths.

Sources: absolute-continuity clause of Kim, Pass and Schneider, Definition 3.3,
https://doi.org/10.2140/paa.2020.2.581; this sufficient condition is derived here. -/
theorem absolutelyContinuous_hausdorff_of_depth {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure (ℝ × X))
    (h : μ.fst ≪ volume) : μ ≪ μH[1] := by
  intro s hs
  let A := Prod.fst '' s
  have hA : (volume : Measure ℝ) A = 0 := by
    have hl : LipschitzWith 1 (Prod.fst : ℝ × X → ℝ) := LipschitzWith.prod_fst
    have hi := hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) s
    simpa [hs, A] using hi
  let B := toMeasurable μ.fst A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : μ.fst B = 0 := (measure_toMeasurable A).trans (h hA)
  have hpre : μ (Prod.fst ⁻¹' B) = 0 := by
    rwa [Measure.fst, Measure.map_apply measurable_fst hB] at hB0
  apply measure_mono_null (t := Prod.fst ⁻¹' B) _ hpre
  intro z hz
  exact subset_toMeasurable μ.fst A (show z.1 ∈ A from ⟨z, hz, rfl⟩)

/-- Let `x` and `y` be tuples indexed by the same finite family, with entries in a real inner
product space and strictly positive real weights. Suppose they have the same weighted barycentric
position and that swapping any single coordinate between them cannot increase the sum of squared
norms of their two barycentric positions. Then the tuples coincide. The weights need not sum to one.

Sources: Kim, Pass and Schneider, proof of Lemma 3.9 (injectivity on optimal support),
https://doi.org/10.2140/paa.2020.2.581; the algebraic exchange implication is derived here. -/
theorem eq_of_ghost_collision_of_no_improving_swap {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (x y : ι → E) (hcollision : (∑ i, w i • x i) = ∑ i, w i • y i)
    (hswap : ∀ i, ‖(∑ j, w j • x j) + w i • (y i - x i)‖ ^ 2 +
        ‖(∑ j, w j • y j) - w i • (y i - x i)‖ ^ 2 ≤
        ‖∑ j, w j • x j‖ ^ 2 + ‖∑ j, w j • y j‖ ^ 2) : x = y := by
  funext i
  have h := hswap i
  rw [← hcollision, norm_add_sq_real, norm_sub_sq_real] at h
  have hz : ‖w i • (y i - x i)‖ = 0 := by nlinarith [sq_nonneg ‖w i • (y i - x i)‖]
  rw [norm_eq_zero, smul_eq_zero] at hz
  exact (sub_eq_zero.mp (hz.resolve_left (hw i).ne')).symm

open ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

/-- Let the horizontal space be a second-countable metric space with its Borel σ-algebra, and
let depth be real. A weak skeletal root probability on their product is carried by finitely many
Lipschitz limb graphs on closed subintervals `[aᵢ,bᵢ]` of `[0,H]`. The first
starts at zero; every other starts at positive depth in the interior of an older limb, with the
same position there. The joint law is absolutely continuous for one-dimensional Hausdorff
measure. Some version `κ` of its horizontal conditional probabilities satisfies (W3): if two
distinct limbs meet in `(aᵢ,bᵢ] ∩ (aⱼ,bⱼ]`, at least one of their singleton masses tends to
zero from the left. Requiring a version makes the predicate independent of modifications to a
conditional law at a null set of depths. The measure need not fill the entire skeleton.

Sources: Kim, Pass and Schneider, Definitions 3.1 and 3.3,
https://doi.org/10.2140/paa.2020.2.581. -/
def IsWeakSkeletalRoot {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure (ℝ × X)) : Prop :=
  (μ : Measure (ℝ × X)) ≪ μH[1] ∧
    ∃ (N : ℕ) (H : ℝ) (a b : Fin (N + 1) → ℝ) (g : Fin (N + 1) → ℝ → X)
      (κ : Kernel ℝ X), IsMarkovKernel κ ∧ (μ : Measure (ℝ × X)).fst ⊗ₘ κ = μ ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ H ∧ ∃ L, LipschitzOnWith L (g i) (Icc (a i) (b i))) ∧
      a 0 = 0 ∧ (∀ i ≠ 0, 0 < a i ∧ ∃ j < i, a i ∈ Ioo (a j) (b j) ∧ g i (a i) = g j (a i)) ∧
      (∀ᵐ p ∂(μ : Measure (ℝ × X)), ∃ i, p.1 ∈ Icc (a i) (b i) ∧ p.2 = g i p.1) ∧
      ∀ i j, i ≠ j → ∀ y ∈ Ioc (a i) (b i) ∩ Ioc (a j) (b j), g i y = g j y →
        Tendsto (fun z ↦ κ z {g i z}) (𝓝[<] y) (𝓝 0) ∨
          Tendsto (fun z ↦ κ z {g j z}) (𝓝[<] y) (𝓝 0)

/-- A probability law on real depth and a nonempty standard Borel, second-countable metric
horizontal space is a weak skeletal root when its depth marginal has a Lebesgue density and
almost every point lies on a single Lipschitz graph on `[0,H]`, with `H ≥ 0`. In particular,
no density along arclength or assumption about a conditional version is needed as an input.

Sources: derived here from Kim, Pass and Schneider, Definitions 3.1 and 3.3,
https://doi.org/10.2140/paa.2020.2.581. -/
theorem isWeakSkeletalRoot_of_singleLimb {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]
    (μ : ProbabilityMeasure (ℝ × X)) (H : ℝ) (hH : 0 ≤ H) (g : ℝ → X) (K : ℝ≥0)
    (hg : LipschitzOnWith K g (Icc 0 H)) (hd : (μ : Measure (ℝ × X)).fst ≪ volume)
    (hs : ∀ᵐ p ∂(μ : Measure (ℝ × X)), p.1 ∈ Icc 0 H ∧ p.2 = g p.1) : IsWeakSkeletalRoot μ := by
  refine ⟨absolutelyContinuous_hausdorff_of_depth _ hd, 0, H, fun _ ↦ 0, fun _ ↦ H,
    fun _ ↦ g, (μ : Measure (ℝ × X)).condKernel, inferInstance, Measure.disintegrate _ _,
    fun _ ↦ ⟨le_rfl, hH, le_rfl, K, hg⟩, rfl, ?_, ?_, ?_⟩
  · intro i hi
    exact (hi (Fin.ext (by have := i.isLt; change i.val = 0; omega))).elim
  · exact hs.mono fun p hp ↦ ⟨0, hp⟩
  · intro i j hij
    exact (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim

end RootSystemMeasure

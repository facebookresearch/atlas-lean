/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# The quasi-stationary Laplace transform at small mutation rates

`quasiStationaryLaplace_firstOrder` proves the first-order expansion of Burden and
Griffiths (2023, Theorem 1, arXiv:2107.13197v3).
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics Matrix

namespace WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationaryWanted

open MathlibExt.Probability.MultitypeFellerDiffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

open Set

section

open Real
open scoped NNReal

variable {d : ℕ}

private noncomputable def decay (t : ℝ) : ℝ := exp (-(t / 2))

private lemma decay_pos (t : ℝ) : 0 < decay t := exp_pos _

private lemma decay_le_one {t : ℝ} (ht : 0 ≤ t) : decay t ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

private lemma hasDerivAt_decay (t : ℝ) : HasDerivAt decay (-(decay t) / 2) t := by
  unfold decay
  have h : HasDerivAt (fun s : ℝ => -(s / 2)) (-(1 / 2)) t :=
    ((hasDerivAt_id' t).div_const 2).neg
  refine h.exp.congr_deriv ?_
  ring

private lemma tendsto_decay : Tendsto decay atTop (𝓝 0) := by
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))

/-- Mutation in the coordinates `wᵢ = e^(t/2) uᵢ / (1 + uᵢ)`. -/
private noncomputable def mutationField (P : Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (w : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j, P i j * (w j - w i) * ((1 - r * w i) / (1 - r * w j))

private lemma one_sub_mul_pos {r w B : ℝ} (hr : r ≤ 1) (hw : 0 ≤ w) (hwB : w ≤ B)
    (hB : B < 1) : 0 < 1 - r * w :=
  sub_pos.mpr ((mul_le_of_le_one_left hw hr).trans_lt (hwB.trans_lt hB))

private lemma exists_characteristic (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d)) {θ A B : ℝ} (hθ : 0 ≤ θ)
    (hA : 0 < A) (hAB : A ≤ B) (hB : B < 1)
    (a : Fin d → ℝ) (ha : ∀ i, a i ∈ Icc A B) :
    ∃ w : ℝ → Fin d → ℝ, w 0 = a ∧ (∀ t ≥ 0, ∀ i, w t i ∈ Icc A B) ∧
      ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w s i)
        (θ / 2 * mutationField P (decay t) (w t) i) t := by
  let lo : Option (Fin d) → ℝ := fun i => i.elim 0 (fun _ => A)
  let hi : Option (Fin d) → ℝ := fun i => i.elim 1 (fun _ => B)
  let F (y : Option (Fin d) → ℝ) : Option (Fin d) → ℝ := fun i =>
    i.elim (-(y none) / 2) (fun j => θ / 2 * mutationField P (y none) (y ∘ some) j)
  have hlohi : lo ≤ hi := by
    intro i
    cases i <;> simp [lo, hi, hAB]
  have hden (y : Option (Fin d) → ℝ) (hy : y ∈ Icc lo hi) (j : Fin d) :
      0 < 1 - y none * y (some j) :=
    one_sub_mul_pos (hy.2 none) (hA.le.trans (hy.1 (some j))) (hy.2 (some j)) hB
  have hF : ContDiffOn ℝ 1 F (Icc lo hi) := by
    apply contDiffOn_pi.mpr
    intro i
    cases i with
    | none =>
      change ContDiffOn ℝ 1 (fun y : Option (Fin d) → ℝ => -(y none) / 2) (Icc lo hi)
      fun_prop
    | some i =>
      change ContDiffOn ℝ 1 (fun y : Option (Fin d) → ℝ => θ / 2 *
        ∑ j, P i j * (y (some j) - y (some i)) *
          ((1 - y none * y (some i)) / (1 - y none * y (some j)))) (Icc lo hi)
      refine contDiffOn_const.mul (ContDiffOn.sum fun j _ => ?_)
      exact (by fun_prop : ContDiffOn ℝ 1 (fun y => P i j * (y (some j) - y (some i))) _).mul
        ((by fun_prop : ContDiffOn ℝ 1 (fun y : Option (Fin d) → ℝ => 1 - y none * y (some i))
            (Icc lo hi)).div
          (by fun_prop) (fun y hy => (hden y hy j).ne'))
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn (convex_Icc lo hi)
    |>.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hin : ∀ y ∈ Icc lo hi, ∀ i,
      (y i = lo i → 0 ≤ F y i) ∧ (y i = hi i → F y i ≤ 0) := by
    intro y hy i
    cases i with
    | none =>
      change (y none = 0 → 0 ≤ -(y none) / 2) ∧ (y none = 1 → -(y none) / 2 ≤ 0)
      constructor <;> intro he <;> rw [he] <;> norm_num
    | some i =>
      have hp (j : Fin d) : 0 ≤ P i j := nonneg_of_mem_rowStochastic hP
      have hratio (j : Fin d) : 0 ≤ (1 - y none * y (some i)) / (1 - y none * y (some j)) :=
        (div_pos (hden y hy i) (hden y hy j)).le
      constructor
      · intro he
        change y (some i) = A at he
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
        exact mul_nonneg (mul_nonneg (hp j) (sub_nonneg.mpr (show y (some i) ≤ y (some j) by
          rw [he]; exact hy.1 (some j)))) (hratio j)
      · intro he
        change y (some i) = B at he
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun j _ => ?_)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hp j) (sub_nonpos.mpr (show y (some j) ≤ y (some i) by
            rw [he]; exact hy.2 (some j)))) (hratio j)
  let y₀ : Option (Fin d) → ℝ := fun i => i.elim 1 a
  have hy₀ : y₀ ∈ Icc lo hi := by
    constructor <;> intro i <;> cases i
    · exact zero_le_one
    · exact (ha _).1
    · exact le_rfl
    · exact (ha _).2
  obtain ⟨y, hy, hybox, hyd⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc hlohi hK hin 0 hy₀
  have hdec : ∀ t ≥ 0, y t none = decay t := by
    have hd (t : ℝ) (ht : 0 ≤ t) :
        HasDerivAt (fun s => exp (s / 2) * y s none) 0 t := by
      refine ((((hasDerivAt_id' t).div_const 2).exp).mul
        (hasDerivAt_pi.mp (hyd t ht) none)).congr_deriv ?_
      change exp (t / 2) * (1 / 2) * y t none + exp (t / 2) * (-(y t none) / 2) = 0
      ring
    intro t ht
    have hle := norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun s (hs : s ∈ Icc 0 t) => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s (hs : s ∈ Ico 0 t) => (hd s hs.1).hasDerivWithinAt)
      (fun _ _ => norm_zero.le) t (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    have ht' : exp (t / 2) * y t none = exp (0 / 2) * y 0 none := by
      exact sub_eq_zero.mp (by simpa using hle)
    have ht'' : exp (t / 2) * y t none = 1 := by simpa [hy, y₀] using ht'
    have he := congrArg (fun x => decay t * x) ht''
    simpa [decay, ← mul_assoc, ← exp_add] using he
  refine ⟨fun t i => y t (some i), ?_,
    fun t ht i => ⟨(hybox t ht).1 (some i), (hybox t ht).2 (some i)⟩, ?_⟩
  · funext i
    simp [hy, y₀]
  · intro t ht i
    change HasDerivAt (fun s => y s (some i))
      (θ / 2 * mutationField P (decay t) (y t ∘ some) i) t
    rw [← hdec t ht]
    exact hasDerivAt_pi.mp (hyd t ht) (some i)

-- Transport of the Laplace transform along a characteristic.
private noncomputable def laplace (ν : Measure (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  ∫ x, laplaceTest u x ∂ν

private lemma laplace_integrable {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    Integrable (laplaceTest u) ν := by
  have hc : Continuous (laplaceTest u) := by
    unfold laplaceTest dotProduct
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [laplaceTest, norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hx i)

private lemma laplace_antitone {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {u v : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i)
    (huv : u ≤ v) : laplace ν v ≤ laplace ν u := by
  refine integral_mono_ae (laplace_integrable hν (fun i => (hu i).trans (huv i)))
    (laplace_integrable hν hu) ?_
  filter_upwards [hν] with x hx
  exact exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (huv i) (hx i)))

private lemma hasDerivAt_laplace_line {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {u : Fin d → ℝ} (hu : ∀ i, 0 < u i)
    (v : Fin d → ℝ) :
    HasDerivAt (fun r : ℝ => laplace ν (u + r • v))
      (∫ x, -(v ⬝ᵥ x) * laplaceTest u x ∂ν) 0 := by
  let U : Set ℝ := {r | ∀ i, u i / 2 < u i + r * v i}
  have hU : U ∈ 𝓝 0 := by
    apply (eventually_all.2 _ : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, u i / 2 < u i + r * v i)
    intro i
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
      (lt_mem_nhds (by simp; linarith [hu i]))
  have h_exp (r : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun s : ℝ => laplaceTest (u + s • v) x)
        (-(v ⬝ᵥ x) * laplaceTest (u + r • v) x) r := by
    have heq (s : ℝ) : ((u + s • v) ⬝ᵥ x) = u ⬝ᵥ x + s * (v ⬝ᵥ x) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    simpa only [laplaceTest, heq, mul_comm (exp _), Pi.neg_apply, one_mul] using
      (((hasDerivAt_id' r).mul_const (v ⬝ᵥ x)).const_add (u ⬝ᵥ x)).neg.exp
  have h_bound : ∀ᵐ x ∂ν, ∀ r ∈ U, ‖-(v ⬝ᵥ x) * laplaceTest (u + r • v) x‖ ≤
      ∑ i, |v i| / (u i / 2) := by
    filter_upwards [hν] with x hx r hr
    have hterm (i : Fin d) : u i / 2 * x i ≤ (u + r • v) ⬝ᵥ x := by
      refine (mul_le_mul_of_nonneg_right ((hr i).le) (hx i)).trans ?_
      exact Finset.single_le_sum (f := fun j => (u + r • v) j * x j)
        (fun j _ => mul_nonneg
          ((show 0 ≤ u j / 2 by linarith [hu j]).trans (hr j).le) (hx j))
        (Finset.mem_univ i)
    have h_exp_bound (i : Fin d) : x i * laplaceTest (u + r • v) x ≤ 1 / (u i / 2) := by
      calc
        _ ≤ x i * exp (-(u i / 2 * x i)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hterm i))) (hx i)
        _ ≤ _ := by
          have h : 0 < u i / 2 := by linarith [hu i]
          rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) h]
          nlinarith [add_one_le_exp (u i / 2 * x i)]
    rw [norm_mul, norm_neg, norm_eq_abs, norm_eq_abs,
      abs_of_pos (show 0 < laplaceTest (u + r • v) x from exp_pos _)]
    calc
      _ ≤ (∑ i, |v i * x i|) * laplaceTest (u + r • v) x :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hx i), mul_assoc, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (h_exp_bound i) (abs_nonneg _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => laplaceTest (u + r • v) x)
    (F' := fun r x => -(v ⬝ᵥ x) * laplaceTest (u + r • v) x)
    hU
    (Eventually.of_forall fun r => (by unfold laplaceTest dotProduct; fun_prop :
      Continuous (laplaceTest (u + r • v))).aestronglyMeasurable)
    (by simpa using laplace_integrable hν (fun i => (hu i).le))
    ((by unfold laplaceTest dotProduct; fun_prop :
      Continuous (fun x => -(v ⬝ᵥ x) * laplaceTest (u + (0 : ℝ) • v) x)).aestronglyMeasurable)
    h_bound (integrable_const _)
    (Eventually.of_forall fun x r _ => h_exp r x)
  simpa [laplace] using h.2

private lemma laplace_convex_line {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) (u v : Fin d → ℝ) {S : Set ℝ}
    (hS : Convex ℝ S) (hp : ∀ r ∈ S, ∀ i, 0 ≤ (u + r • v) i) :
    ConvexOn ℝ S (fun r : ℝ => laplace ν (u + r • v)) := by
  refine ⟨hS, fun r hr q hq a b ha hb hab => ?_⟩
  change laplace ν (u + (a * r + b * q) • v) ≤
    a * laplace ν (u + r • v) + b * laplace ν (u + q • v)
  unfold laplace
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · refine integral_mono_ae (laplace_integrable hν (hp _ (hS hr hq ha hb hab)))
      ((laplace_integrable hν (hp r hr)).const_mul a |>.add
        ((laplace_integrable hν (hp q hq)).const_mul b)) (ae_of_all _ fun x => ?_)
    have he (s : ℝ) : -((u + s • v) ⬝ᵥ x) = -(u ⬝ᵥ x + s * (v ⬝ᵥ x)) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hz : -((u + (a * r + b * q) • v) ⬝ᵥ x) =
        a * -((u + r • v) ⬝ᵥ x) + b * -((u + q • v) ⬝ᵥ x) := by
      simp only [he]
      linear_combination (u ⬝ᵥ x) * hab
    simpa only [laplaceTest, hz, smul_eq_mul] using
      convexOn_exp.2 (mem_univ (-((u + r • v) ⬝ᵥ x))) (mem_univ (-((u + q • v) ⬝ᵥ x))) ha hb hab
  · exact (laplace_integrable hν (hp r hr)).const_mul a
  · exact (laplace_integrable hν (hp q hq)).const_mul b

private lemma tendsto_laplace {b r : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ}
    {μ : ℝ → Measure (Fin d → ℝ)} (hμ : SolvesForwardEquation b r γ x₀ μ)
    {α : Type*} {l : Filter α} {s : α → ℝ} {v : α → Fin d → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {u : Fin d → ℝ} (hu : ∀ i, 0 < u i) (hs : Tendsto s l (𝓝[Ici 0] t))
    (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun a => laplace (μ (s a)) (v a)) l (𝓝 (laplace (μ t) u)) := by
  have := hμ.isProbabilityMeasure t ht
  have hline := (hasDerivAt_laplace_line (hμ.ae_nonneg t ht) hu (fun _ => 1)).continuousAt
  have hpos : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, 0 < u i + δ := by
    apply eventually_all.2
    intro i
    exact (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by simpa using hu i))
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨δ, hδ, hclose⟩ : ∃ δ > 0, a < laplace (μ t) (u + δ • (fun _ : Fin d => (1 : ℝ))) :=
      (hline.eventually (lt_mem_nhds (by simpa using ha))).exists_gt
    have hu' : ∀ i, 0 < (u + δ • (fun _ : Fin d => (1 : ℝ))) i := by
      intro i
      simpa using add_pos (hu i) hδ
    have hs' := ((hμ.hasDerivWithinAt _ hu' t ht).continuousWithinAt.tendsto.comp hs)
    have hv' : ∀ᶠ z in l, ∀ i, 0 < v z i ∧ v z i ≤ (u + δ • (fun _ : Fin d => (1 : ℝ))) i := by
      apply eventually_all.2
      intro i
      have hi := tendsto_pi_nhds.mp hv i
      filter_upwards [hi.eventually (lt_mem_nhds (hu i)),
        hi.eventually (gt_mem_nhds
          (show u i < (u + δ • (fun _ : Fin d => (1 : ℝ))) i by simpa using hδ))]
        with z hz hz' using And.intro hz hz'.le
    filter_upwards [hs.eventually self_mem_nhdsWithin, hs'.eventually (lt_mem_nhds hclose), hv']
      with z hz ha' hv'
    have := hμ.isProbabilityMeasure (s z) hz
    exact ha'.trans_le (laplace_antitone (hμ.ae_nonneg _ hz) (fun i => (hv' i).1.le)
      (fun i => (hv' i).2))
  · intro a ha
    obtain ⟨δ, hδ, hpos', hclose⟩ :
        ∃ δ < 0, (∀ i, 0 < u i + δ) ∧ laplace (μ t) (u + δ • (fun _ : Fin d => (1 : ℝ))) < a :=
      (hpos.and (hline.eventually (gt_mem_nhds (by simpa using ha)))).exists_lt
    have hu' : ∀ i, 0 < (u + δ • (fun _ : Fin d => (1 : ℝ))) i := by simpa using hpos'
    have hs' := ((hμ.hasDerivWithinAt _ hu' t ht).continuousWithinAt.tendsto.comp hs)
    have hv' : ∀ᶠ z in l, ∀ i, (u + δ • (fun _ : Fin d => (1 : ℝ))) i ≤ v z i := by
      apply eventually_all.2
      intro i
      exact ((tendsto_pi_nhds.mp hv i).eventually
        (lt_mem_nhds (show (u + δ • (fun _ : Fin d => (1 : ℝ))) i < u i by simpa using hδ))).mono
        (fun _ hz => hz.le)
    filter_upwards [hs.eventually self_mem_nhdsWithin, hs'.eventually (gt_mem_nhds hclose), hv']
      with z hz ha' hv'
    have := hμ.isProbabilityMeasure (s z) hz
    exact (laplace_antitone (hμ.ae_nonneg _ hz) (fun i => (hu' i).le) hv').trans_lt ha'

-- Convex secants control the moving-parameter derivative with only weak continuity in time.
private lemma hasDerivWithinAt_laplace_path {b r : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {μ : ℝ → Measure (Fin d → ℝ)} (hμ : SolvesForwardEquation b r γ x₀ μ)
    {v : ℝ → Fin d → ℝ} {t : ℝ} (ht : 0 ≤ t) (hpos : ∀ i, 0 < v t i)
    {z : Fin d → ℝ} (hv : HasDerivAt v z t) :
    HasDerivWithinAt (fun s => laplace (μ s) (v s))
      (∫ x, generator b r γ (laplaceTest (v t)) x ∂μ t +
        ∫ x, -(z ⬝ᵥ x) * laplaceTest (v t) x ∂μ t) (Ici t) t := by
  have := hμ.isProbabilityMeasure t ht
  let l := 𝓝[>] t
  let q := slope v t
  let G (s a : ℝ) := laplace (μ s) (v t + a • q s)
  let g (a : ℝ) := laplace (μ t) (v t + a • z)
  let D := ∫ x, -(z ⬝ᵥ x) * laplaceTest (v t) x ∂μ t
  have hq : Tendsto q l (𝓝 z) :=
    hv.tendsto_slope.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  have hs : Tendsto (fun s : ℝ => s) l (𝓝[Ici 0] t) :=
    nhdsWithin_mono _ fun s hs => ht.trans (le_of_lt hs)
  have hg : HasDerivAt g D 0 := hasDerivAt_laplace_line (hμ.ae_nonneg t ht) hpos z
  have hG (a : ℝ) (ha : ∀ i, 0 < (v t + a • z) i) :
      Tendsto (fun s => G s a) l (𝓝 (g a)) :=
    tendsto_laplace hμ ht ha hs (tendsto_const_nhds.add (tendsto_const_nhds.smul hq))
  have hlinepos : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, 0 < (v t + a • z) i := by
    apply eventually_all.2
    intro i
    exact (show ContinuousAt (fun a : ℝ => v t i + a * z i) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hpos i))
  have hsecant : Tendsto (fun s => slope (G s) 0 (s - t)) l (𝓝 D) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hslope := hg.tendsto_slope
    have hplus : ∀ᶠ δ : ℝ in 𝓝[>] 0, dist (slope g 0 δ) D < ε :=
      hslope.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs) (Metric.ball_mem_nhds _ hε)
    have hgt : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝 0) := by simpa using hid.neg
    have hminus : ∀ᶠ δ : ℝ in 𝓝[>] 0, dist (slope g 0 (-δ)) D < ε := by
      have hneg' : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg
          (hgt.mono fun δ hδ => ne_of_lt (neg_neg_of_pos hδ))
      exact (hslope.comp hneg') (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, ⟨hδp, hδm, hp, hm⟩, hδ⟩ := (hplus.and (hminus.and
      ((hlinepos.filter_mono nhdsWithin_le_nhds).and
       (hneg.eventually hlinepos)))).and hgt |>.exists
    have hsl (a : ℝ) (hp : ∀ i, 0 < (v t + a • z) i) :
        Tendsto (fun s => slope (G s) 0 a) l (𝓝 (slope g 0 a)) := by
      simp only [slope_def_field, sub_zero]
      exact ((hG a hp).sub (hG 0 (by simpa using hpos))).div_const a
    have hp' : ∀ᶠ s in l, ∀ i, 0 < (v t + δ • q s) i :=
      eventually_all.2 fun i => (tendsto_pi_nhds.mp
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hq)) i).eventually (lt_mem_nhds (hp i))
    have hm' : ∀ᶠ s in l, ∀ i, 0 < (v t + (-δ) • q s) i :=
      eventually_all.2 fun i => (tendsto_pi_nhds.mp
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hq)) i).eventually (lt_mem_nhds (hm i))
    have hδhi : slope g 0 δ < D + ε := by
      rw [Real.dist_eq, abs_lt] at hδp
      linarith [hδp.2]
    have hδlo : D - ε < slope g 0 (-δ) := by
      rw [Real.dist_eq, abs_lt] at hδm
      linarith [hδm.1]
    filter_upwards [hp', hm', hs.eventually self_mem_nhdsWithin,
      (show ∀ᶠ s : ℝ in l, t < s from self_mem_nhdsWithin),
      (gt_mem_nhds (show t < t + δ by linarith)).filter_mono
        (show l ≤ 𝓝 t from nhdsWithin_le_nhds),
      (hsl δ hp).eventually (gt_mem_nhds hδhi),
      (hsl (-δ) hm).eventually (lt_mem_nhds hδlo)] with s hp' hm' hs₀ hst hsδ hhi hlo
    have := hμ.isProbabilityMeasure s hs₀
    have hi : s - t ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have hgcv := laplace_convex_line (hμ.ae_nonneg s hs₀) (v t) (q s)
      (convex_Icc (-δ) δ) (fun a ha i => by
        have hp' := hp' i
        have hm' := hm' i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp' hm' ⊢
        rcases le_total 0 (q s i) with h | h
        · exact hm'.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right ha.1 h) _)
        · exact hp'.le.trans (add_le_add_right (mul_le_mul_of_nonpos_right ha.2 h) _))
    have hzero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hleft : slope (G s) 0 (-δ) ≤ slope (G s) 0 (s - t) := by
      rw [slope_comm (G s) 0 (-δ)]
      simpa only [slope_def_field] using hgcv.slope_mono_adjacent
        (show -δ ∈ Icc (-δ) δ from ⟨le_rfl, by linarith⟩) hi
        (show -δ < 0 by linarith) (sub_pos.mpr hst)
    have hright : slope (G s) 0 (s - t) ≤ slope (G s) 0 δ :=
      hgcv.monotoneOn_slope_gt hzero ⟨hi, sub_pos.mpr hst⟩ ⟨⟨by linarith, le_rfl⟩, hδ⟩ hi.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsplit :
      slope (fun s => laplace (μ s) (v s)) t =ᶠ[l]
        fun s => slope (fun s => laplace (μ s) (v t)) t s + slope (G s) 0 (s - t) := by
    filter_upwards [(show ∀ᶠ s : ℝ in l, t < s from self_mem_nhdsWithin)] with s hs'
    have he : v t + (s - t) • q s = v s := by
      dsimp [q]
      rw [sub_smul_slope, vsub_eq_sub, add_comm, sub_add_cancel]
    simp only [slope_def_field, sub_zero, G, zero_smul, add_zero, he]
    ring
  have htime := hasDerivWithinAt_iff_tendsto_slope.mp (hμ.hasDerivWithinAt _ hpos t ht)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici t \ {t} = Ioi t := by
    ext s
    simp [lt_iff_le_and_ne]
  rw [hset]
  exact ((htime.mono_left (nhdsWithin_mono _ (show Ioi t ⊆ Ici 0 \ {t} from
    fun _ h => ⟨ht.trans (le_of_lt h), ne_of_gt h⟩))).add
    hsecant).congr' hsplit.symm

private lemma laplace_eq_characteristic {b r : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {μ : ℝ → Measure (Fin d → ℝ)} (hμ : SolvesForwardEquation b r γ x₀ μ)
    (u : ℝ → Fin d → ℝ) (hpos : ∀ s ≥ 0, ∀ i, 0 < u s i)
    (hu : ∀ s ≥ 0, HasDerivAt u (-branchingMechanism b r γ (u s)) s) {t : ℝ} (ht : 0 ≤ t) :
    laplace (μ t) (u 0) = exp (-(x₀ ⬝ᵥ u t)) := by
  let v (s : ℝ) := u (t - s)
  let f (s : ℝ) := laplace (μ s) (v s)
  have hv (s : ℝ) (hs : s ≤ t) :
      HasDerivAt v (branchingMechanism b r γ (v s)) s := by
    have h : HasDerivAt v ((-1 : ℝ) • (-branchingMechanism b r γ (v s))) s :=
      (hu (t - s) (sub_nonneg.mpr hs)).scomp s ((hasDerivAt_id' s).const_sub t)
    refine h.congr_deriv ?_
    funext i
    change (-1 : ℝ) * -branchingMechanism b r γ (v s) i =
      branchingMechanism b r γ (v s) i
    ring
  have hc : ContinuousOn f (Icc 0 t) := by
    intro s hs
    exact tendsto_laplace hμ hs.1 (hpos _ (sub_nonneg.mpr hs.2))
      (nhdsWithin_mono _ Icc_subset_Ici_self)
      ((hv s hs.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hd (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt f 0 (Ici s) s := by
    refine (hasDerivWithinAt_laplace_path hμ hs.1 (hpos (t - s) (sub_nonneg.mpr hs.2.le))
      (hv s hs.2.le)).congr_deriv ?_
    simp only [generator_laplaceTest]
    rw [show (fun x => -((branchingMechanism b r γ (v s)) ⬝ᵥ x) * laplaceTest (v s) x) =
        (fun x => -((x ⬝ᵥ branchingMechanism b r γ (v s)) * laplaceTest (v s) x)) by
      funext x
      rw [dotProduct_comm, neg_mul]]
    rw [integral_neg, add_neg_cancel]
  have he := norm_image_sub_le_of_norm_deriv_right_le_segment hc hd
    (fun _ _ => norm_zero.le) t (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hf : f t = f 0 := sub_eq_zero.mp (by simpa using he)
  have hinit : f 0 = exp (-(x₀ ⬝ᵥ u t)) := by
    simp only [f, v, sub_zero, laplace, hμ.initial]
    rw [integral_dirac]
    simp [laplaceTest, dotProduct_comm]
  simpa [f, v, hinit] using hf.trans hinit

-- Recovering the Riccati characteristic in the original Laplace coordinates.
private noncomputable def unscale (w : ℝ → Fin d → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  decay t * w t i / (1 - decay t * w t i)

private lemma mechanism_eq (P : Matrix (Fin d) (Fin d) ℝ) (hP : P ∈ rowStochastic ℝ (Fin d))
    (θ : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    branchingMechanism (1 / 2) (-1 / 2) (mutationRateMatrix θ P) u i =
      u i * (1 + u i) / 2 - θ / 2 * ∑ j, P i j * (u j - u i) := by
  rw [branchingMechanism, mutationRateMatrix, smul_mulVec, sub_mulVec, one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
  ring

private lemma hasDerivAt_unscale {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {θ A B : ℝ} (hA : 0 < A) (hB : B < 1) {w : ℝ → Fin d → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbox : ∀ i, w t i ∈ Icc A B)
    (hd : ∀ i, HasDerivAt (fun s => w s i) (θ / 2 * mutationField P (decay t) (w t) i) t) :
    HasDerivAt (unscale w)
      (-branchingMechanism (1 / 2) (-1 / 2) (mutationRateMatrix θ P) (unscale w t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hden (j : Fin d) : 0 < 1 - decay t * w t j :=
    one_sub_mul_pos (decay_le_one ht) (hA.le.trans (hbox j).1) (hbox j).2 hB
  have h := (hasDerivAt_decay t).mul (hd i)
  refine (h.div (h.const_sub 1) (hden i).ne').congr_deriv ?_
  rw [Pi.neg_apply, mechanism_eq P hP]
  have hmut : mutationField P (decay t) (w t) i * decay t /
      (1 - decay t * w t i) ^ 2 = ∑ j, P i j * (unscale w t j - unscale w t i) := by
    unfold mutationField
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold unscale
    have hi := (hden i).ne'
    have hj := (hden j).ne'
    generalize hd₁ : 1 - decay t * w t i = di at hi ⊢
    generalize hd₂ : 1 - decay t * w t j = dj at hj ⊢
    field_simp
    rw [← hd₁, ← hd₂]
    ring
  rw [← hmut]
  unfold unscale
  simp only [Pi.mul_apply]
  field_simp [(hden i).ne']
  ring

private lemma unscale_pos {w : ℝ → Fin d → ℝ} {t A B : ℝ} (ht : 0 ≤ t) (hA : 0 < A)
    (hB : B < 1) {i : Fin d} (hi : w t i ∈ Icc A B) : 0 < unscale w t i :=
  div_pos (mul_pos (decay_pos t) (hA.trans_le hi.1))
    (one_sub_mul_pos (decay_le_one ht) (hA.le.trans hi.1) hi.2 hB)

private lemma unscale_initial (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i)
    {w : ℝ → Fin d → ℝ} (hw : w 0 = fun i => φ i / (1 + φ i)) :
    unscale w 0 = φ := by
  funext i
  have hden : 1 + φ i ≠ 0 := by linarith [hφ i]
  have h : 1 - φ i / (1 + φ i) = 1 / (1 + φ i) := by field_simp; ring
  simp only [unscale, decay, zero_div, neg_zero, exp_zero, one_mul, hw, h]
  field_simp

-- Stationary averaging and dissipation for the transformed characteristic.
private noncomputable def pairMean (p : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * P i j * f i j

private lemma pairMean_nonneg {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {f : Fin d → Fin d → ℝ} (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ pairMean p P f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (nonneg_of_mem_rowStochastic hP)) (hf i j)

private lemma pairMean_mono {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {f g : Fin d → Fin d → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairMean p P f ≤ pairMean p P g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (nonneg_of_mem_rowStochastic hP))

private lemma pairMean_left (p : Fin d → ℝ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) (f : Fin d → ℝ) :
    pairMean p P (fun i _ => f i) = p ⬝ᵥ f := by
  unfold pairMean dotProduct
  simp only [mul_comm (p _) (P _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

private lemma pairMean_right {p : Fin d → ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hpP : p ᵥ* P = p) (f : Fin d → ℝ) :
    pairMean p P (fun _ j => f j) = p ⬝ᵥ f := by
  unfold pairMean
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  change (p ᵥ* P) ⬝ᵥ f = p ⬝ᵥ f
  rw [hpP]

private lemma pairMean_add (p : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (f g : Fin d → Fin d → ℝ) :
    pairMean p P (fun i j => f i j + g i j) = pairMean p P f + pairMean p P g := by
  simp only [pairMean, mul_add, Finset.sum_add_distrib]

private lemma pairMean_sub (p : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (f g : Fin d → Fin d → ℝ) :
    pairMean p P (fun i j => f i j - g i j) = pairMean p P f - pairMean p P g := by
  simp only [pairMean, mul_sub, Finset.sum_sub_distrib]

private lemma pairMean_mul (p : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (f : Fin d → Fin d → ℝ) :
    pairMean p P (fun i j => c * f i j) = c * pairMean p P f := by
  simp only [pairMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private noncomputable def correctionIntegrand (p : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (r : ℝ) (w : Fin d → ℝ) : ℝ :=
  r * pairMean p P (fun i j => (w j - w i) ^ 2 / (1 - r * w j))

private lemma mutationField_eq {P : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    {w : Fin d → ℝ} (hden : ∀ j, 0 < 1 - r * w j) (i : Fin d) :
    mutationField P r w i =
      ∑ j, P i j * ((w j - w i) + r * ((w j - w i) ^ 2 / (1 - r * w j))) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn := (hden j).ne'
  generalize he : 1 - r * w j = den at hn ⊢
  field_simp
  rw [← he]
  ring

private lemma hasDerivAt_stationaryMean {p : Fin d → ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) (hpP : p ᵥ* P = p)
    {θ : ℝ} {w : ℝ → Fin d → ℝ} {t : ℝ} (hden : ∀ j, 0 < 1 - decay t * w t j)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (θ / 2 * mutationField P (decay t) (w t) i) t) :
    HasDerivAt (fun s => p ⬝ᵥ w s) (θ / 2 * correctionIntegrand p P (decay t) (w t)) t := by
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hw i).const_mul (p i)).congr_deriv ?_
  simp only [mutationField_eq hden]
  conv_lhs =>
    enter [2, i]
    rw [mul_left_comm, Finset.mul_sum]
    enter [2, 2, j]
    rw [← mul_assoc]
  rw [← Finset.mul_sum]
  change θ / 2 * pairMean p P (fun i j => (w t j - w t i) +
      decay t * ((w t j - w t i) ^ 2 / (1 - decay t * w t j))) = _
  unfold correctionIntegrand
  rw [pairMean_add, pairMean_sub, pairMean_left _ hP, pairMean_right hpP, sub_self, zero_add,
    pairMean_mul]

private lemma energy_derivative {p : Fin d → ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) (hpP : p ᵥ* P = p)
    {θ B : ℝ} {w : ℝ → Fin d → ℝ} {t : ℝ} (hden : ∀ j, 0 < 1 - decay t * w t j)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (θ / 2 * mutationField P (decay t) (w t) i) t) :
    HasDerivAt (fun s => ∑ i, p i * (w s i - B) ^ 2)
      (θ / 2 * (-pairMean p P (fun i j => (w t j - w t i) ^ 2) +
        2 * decay t * pairMean p P
          (fun i j => (w t i - B) * ((w t j - w t i) ^ 2 / (1 - decay t * w t j))))) t := by
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (((hw i).sub_const B).pow 2).const_mul (p i)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mutationField_eq hden]
  have h :
      (∑ i, p i * (2 * (w t i - B) *
        (θ / 2 * ∑ j, P i j * ((w t j - w t i) +
          decay t * ((w t j - w t i) ^ 2 / (1 - decay t * w t j)))))) =
      θ / 2 * pairMean p P (fun i j => ((w t j - B) ^ 2 - (w t i - B) ^ 2) -
        (w t j - w t i) ^ 2 + (2 * decay t) *
          ((w t i - B) * ((w t j - w t i) ^ 2 / (1 - decay t * w t j)))) := by
    simp only [pairMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, pairMean_add, pairMean_sub, pairMean_sub, pairMean_left _ hP, pairMean_right hpP,
    sub_self, zero_sub, pairMean_mul]

private lemma stationary_pos {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    (hP_irred : P.IsIrreducible) (hpP : p ᵥ* P = p) (j : Fin d) : 0 < p j := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  obtain ⟨n, _, hn⟩ :=
    (isIrreducible_iff_exists_pow_pos hP_irred.nonneg).mp hP_irred i j
  have hpow : ∀ n : ℕ, p ᵥ* P ^ n = p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hpP]
  have hle : p i * (P ^ n) i j ≤ (p ᵥ* P ^ n) j := by
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro k _
    exact mul_nonneg (hp k) (nonneg_of_mem_rowStochastic ((rowStochastic ℝ (Fin d)).pow_mem hP n))
  rw [hpow] at hle
  exact (mul_pos hi hn).trans_le hle

private lemma eq_of_pairMean_sq_eq_zero {p : Fin d → ℝ} (hp : ∀ i, 0 < p i)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    (hP_irred : P.IsIrreducible) {v : Fin d → ℝ}
    (hv : pairMean p P (fun i j => (v j - v i) ^ 2) = 0) (i j : Fin d) : v i = v j := by
  have hterm (i j : Fin d) : 0 ≤ p i * P i j * (v j - v i) ^ 2 :=
    mul_nonneg (mul_nonneg (hp i).le (nonneg_of_mem_rowStochastic hP)) (sq_nonneg _)
  have hedge (i j : Fin d) (hij : 0 < P i j) : v i = v j := by
    have hle : p i * P i j * (v j - v i) ^ 2 ≤ pairMean p P (fun i j => (v j - v i) ^ 2) :=
      (Finset.single_le_sum (fun k _ => hterm i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hterm k l)
          (Finset.mem_univ i))
    rw [hv] at hle
    have hz : (v j - v i) ^ 2 ≤ 0 :=
      le_of_not_gt fun h => (not_lt_of_ge hle) (mul_pos (mul_pos (hp i) hij) h)
    nlinarith [sq_nonneg (v j - v i)]
  have hpath (n : ℕ) (i j : Fin d) (hij : 0 < (P ^ n) i j) : v i = v j := by
    induction n generalizing i j with
    | zero =>
      by_cases h : i = j
      · rw [h]
      · simp [Matrix.one_apply_ne h] at hij
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨k, hk⟩ : ∃ k, 0 < (P ^ n) i k * P k j := by
        by_contra! h
        exact (not_le_of_gt hij) (Finset.sum_nonpos fun k _ => h k)
      have hkn : 0 ≤ (P ^ n) i k :=
        nonneg_of_mem_rowStochastic ((rowStochastic ℝ (Fin d)).pow_mem hP n)
      have hkp : 0 ≤ P k j := nonneg_of_mem_rowStochastic hP
      exact (ih i k (pos_of_mul_pos_left hk hkp)).trans
        (hedge k j (pos_of_mul_pos_right hk hkn))
  obtain ⟨n, _, hn⟩ :=
    (isIrreducible_iff_exists_pow_pos hP_irred.nonneg).mp hP_irred i j
  exact hpath n i j hn

-- Only a subsequence is needed, since the conditional Laplace transform has a limit.
private lemma exists_consensus_subsequence [Nonempty (Fin d)]
    {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    (hP_irred : P.IsIrreducible) (hpP : p ᵥ* P = p)
    {θ A B : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hB : B < 1)
    {w : ℝ → Fin d → ℝ} (hbox : ∀ t ≥ 0, ∀ i, w t i ∈ Icc A B)
    (hw : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w s i)
      (θ / 2 * mutationField P (decay t) (w t) i) t) :
    ∃ (s : ℕ → ℝ) (c : ℝ), Tendsto s atTop atTop ∧
      Tendsto (w ∘ s) atTop (𝓝 (fun _ => c)) := by
  let E (t : ℝ) := ∑ i, p i * (w t i - B) ^ 2
  let G (v : Fin d → ℝ) := pairMean p P (fun i j => (v j - v i) ^ 2)
  have hE₀ (t : ℝ) : 0 ≤ E t := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hG₀ (v : Fin d → ℝ) : 0 ≤ G v := pairMean_nonneg hp hP fun _ _ => sq_nonneg _
  have hden (s : ℝ) (hs : 0 ≤ s) (j : Fin d) : 0 < 1 - decay s * w s j :=
    one_sub_mul_pos (decay_le_one hs) (hA.le.trans (hbox s hs j).1) (hbox s hs j).2 hB
  have hEd (s : ℝ) (hs : 0 ≤ s) := energy_derivative hP hpP (B := B) (hden s hs) (hw s hs)
  have hdecrease (t : ℝ) (ht : 0 ≤ t) : deriv E t ≤ -(θ / 2) * G (w t) := by
    rw [(hEd t ht).deriv]
    have hle : pairMean p P (fun i j =>
          (w t i - B) * ((w t j - w t i) ^ 2 / (1 - decay t * w t j))) ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i) (nonneg_of_mem_rowStochastic hP))
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbox t ht i).2)
            (div_nonneg (sq_nonneg _) (hden t ht j).le))
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (decay_pos t).le) hle
    unfold G
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.le hh]
  have hlate (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ G (w t) < 1 / ((n : ℝ) + 1) := by
    by_contra! h
    let k : ℝ := θ / 2 * (1 / ((n : ℝ) + 1))
    have hk : 0 < k := by unfold k; positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hd (t : ℝ) (ht : (n : ℝ) ≤ t) :
        HasDerivAt (fun s : ℝ => E s + k * s) (deriv E t + k) t := by
      have hE : HasDerivAt E (deriv E t) t :=
        (hEd t (hn.trans ht)).differentiableAt.hasDerivAt
      exact hE.fun_add (((hasDerivAt_id' t).const_mul k).congr_deriv (mul_one k))
    have hanti : AntitoneOn (fun t : ℝ => E t + k * t) (Ici (n : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht =>
        (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' : (n : ℝ) ≤ t := interior_subset ht
      rw [(hd t ht').deriv]
      have hle := mul_le_mul_of_nonneg_left (h t ht') (show 0 ≤ θ / 2 by positivity)
      have := hdecrease t (hn.trans ht')
      change k ≤ θ / 2 * G (w t) at hle
      linarith
    let t : ℝ := n + (E n + 1) / k
    have hnt : (n : ℝ) ≤ t := le_add_of_nonneg_right (div_nonneg (by linarith [hE₀ n]) hk.le)
    have hdrop := hanti (show (n : ℝ) ∈ Ici (n : ℝ) from le_rfl) hnt hnt
    have heq : k * t = k * n + E n + 1 := by
      dsimp [t]
      field_simp [hk.ne']
      ring
    linarith [hE₀ t]
  choose s hs hsG using hlate
  have hsLim : Tendsto s atTop atTop :=
    tendsto_atTop_mono hs (tendsto_natCast_atTop_atTop (R := ℝ))
  have hGLim : Tendsto (fun n => G (w (s n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => hG₀ _) (fun n => (hsG n).le) ?_
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  obtain ⟨v, _, k, hk, hlim⟩ := (isCompact_Icc (α := Fin d → ℝ)).tendsto_subseq
    (s := Icc (fun _ => A) (fun _ => B)) (x := w ∘ s) (fun n =>
      ⟨fun i => (hbox _ ((Nat.cast_nonneg n).trans (hs n)) i).1,
       fun i => (hbox _ ((Nat.cast_nonneg n).trans (hs n)) i).2⟩)
  have hcontinuous : Continuous G := by
    unfold G pairMean
    fun_prop
  have hzero : G v = 0 :=
    tendsto_nhds_unique (hcontinuous.continuousAt.tendsto.comp hlim) (hGLim.comp hk.tendsto_atTop)
  let i : Fin d := Classical.choice ‹Nonempty (Fin d)›
  have heq : v = fun _ => v i :=
    funext fun j => eq_of_pairMean_sq_eq_zero (stationary_pos hp hp_sum hP hP_irred hpP)
      hP hP_irred hzero j i
  exact ⟨s ∘ k, v i, hsLim.comp hk.tendsto_atTop, heq ▸ hlim⟩

-- The total mass gives the normalizing survival probability.
private def survivalSet (d : ℕ) : Set (Fin d → ℝ) := {x | 0 < ∑ i, x i}

private lemma measurableSet_survivalSet : MeasurableSet (survivalSet d) :=
  measurableSet_lt measurable_const (by fun_prop : Measurable fun x : Fin d → ℝ => ∑ i, x i)

private lemma eq_zero_of_not_surviving {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : x ∈ (survivalSet d)ᶜ) : x = 0 := by
  have hsum : ∑ i, x i = 0 :=
    le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun i _ => hx i)
  exact (Fintype.sum_eq_zero_iff_of_nonneg hx).mp hsum

private lemma extinction_mass {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {θ : ℝ} {x₀ : Fin d → ℝ} (hx₀ : ∑ i, x₀ i = 1) {μ : ℝ → Measure (Fin d → ℝ)}
    (hμ : SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ μ)
    {t : ℝ} (ht : 0 < t) :
    (μ t).real (survivalSet d)ᶜ = exp (-(decay t / (1 - decay t))) := by
  have := hμ.isProbabilityMeasure t ht.le
  have hr : decay t < 1 := exp_lt_one_iff.mpr (by linarith)
  let a (q : ℝ) := q / (1 + q)
  have hconst (q : ℝ) (hq : 0 < q) :
      laplace (μ t) (fun _ => q) = exp (-(decay t * a q / (1 - decay t * a q))) := by
    have ha : 0 < a q := div_pos hq (by linarith)
    have ha' : a q < 1 := (div_lt_one (show 0 < 1 + q by linarith)).mpr (by linarith)
    let w : ℝ → Fin d → ℝ := fun _ _ => a q
    have hw : ∀ (s : ℝ) (i : Fin d), HasDerivAt (fun r => w r i)
        (θ / 2 * mutationField P (decay s) (w s) i) s := by
      intro s i
      simpa [w, mutationField] using hasDerivAt_const s (a q)
    have he := laplace_eq_characteristic hμ (unscale w)
      (fun s hs i => unscale_pos hs ha ha' (i := i) ⟨le_rfl, le_rfl⟩)
      (fun s hs => hasDerivAt_unscale hP ha ha' hs (fun _ => ⟨le_rfl, le_rfl⟩) (hw s)) ht.le
    rw [unscale_initial (fun _ => q) (fun _ => hq) rfl] at he
    simpa only [w, unscale, dotProduct, ← Finset.sum_mul, hx₀, one_mul] using he
  have ha : Tendsto a atTop (𝓝 1) := by
    have htop : Tendsto (fun q : ℝ => 1 + q) atTop atTop :=
      tendsto_atTop_mono (fun q => le_add_of_nonneg_left zero_le_one) tendsto_id
    have hinv := tendsto_inv_atTop_zero.comp htop
    have hlim : Tendsto (fun q : ℝ => 1 - (1 + q)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have he : a =ᶠ[atTop] fun q => 1 - (1 + q)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      have hn : 1 + q ≠ 0 := by linarith
      unfold a
      field_simp [hn]
      ring
    simpa using hlim.congr' he.symm
  have htLap : Tendsto (fun q => laplace (μ t) (fun _ => q)) atTop
      (𝓝 (exp (-(decay t / (1 - decay t))))) := by
    have h := (ha.const_mul (decay t)).div (tendsto_const_nhds.sub (ha.const_mul (decay t)))
      (show 1 - decay t * 1 ≠ 0 by simpa using (sub_pos.mpr hr).ne')
    have ht' : Tendsto (fun q => exp (-(decay t * a q / (1 - decay t * a q)))) atTop
        (𝓝 (exp (-(decay t / (1 - decay t))))) := by simpa using h.neg.rexp
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq using (hconst q hq).symm
  have hsplit (q : ℝ) (x : Fin d → ℝ) :
      laplaceTest (fun _ => q) x = exp (-(q * ∑ i, x i)) := by
    simp only [laplaceTest, dotProduct, Finset.mul_sum]
  have hind : Tendsto (fun q : ℝ => laplace (μ t) (fun _ => q)) atTop
      (𝓝 (∫ x, ((survivalSet d)ᶜ).indicator (1 : (Fin d → ℝ) → ℝ) x ∂μ t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun q =>
        (by unfold laplaceTest dotProduct; fun_prop :
          Continuous (laplaceTest (fun _ : Fin d => q))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      filter_upwards [hμ.ae_nonneg t ht.le] with x hx
      rw [hsplit, norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hq.le (Finset.sum_nonneg fun i _ => hx i)
    · exact integrable_const _
    · filter_upwards [hμ.ae_nonneg t ht.le] with x hx
      simp only [hsplit]
      by_cases h : x ∈ survivalSet d
      · rw [indicator_of_notMem (notMem_compl_iff.mpr h)]
        exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const h)
      · rw [eq_zero_of_not_surviving hx h]
        have hzero : (0 : Fin d → ℝ) ∈ (survivalSet d)ᶜ := by simp [survivalSet]
        simp [indicator_of_mem hzero]
  rw [integral_indicator_one measurableSet_survivalSet.compl] at hind
  exact tendsto_nhds_unique hind htLap

private lemma one_sub_survivalLaplace {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hS : 0 < ν.real (survivalSet d)) :
    1 - survivalLaplace ν u = (1 - laplace ν u) / ν.real (survivalSet d) := by
  let S := survivalSet d
  have hcomp : ∫ x in Sᶜ, laplaceTest u x ∂ν = ν.real Sᶜ := by
    have he : (∫ _ in Sᶜ, (1 : ℝ) ∂ν) = ν.real Sᶜ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← he]
    apply integral_congr_ae
    change ∀ᵐ x ∂ν.restrict Sᶜ, laplaceTest u x = 1
    rw [ae_restrict_iff' (show MeasurableSet Sᶜ from measurableSet_survivalSet.compl)]
    filter_upwards [hν] with x hx hxs
    rw [eq_zero_of_not_surviving hx hxs]
    simp [laplaceTest, dotProduct]
  have hsplit := integral_add_compl measurableSet_survivalSet (laplace_integrable hν hu)
  have hmass : ν.real S + ν.real Sᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := ν) measurableSet_survivalSet
  change 1 - ∫ x, laplaceTest u x ∂(ProbabilityTheory.cond ν S) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, ← Measure.real]
  change 1 - (ν.real S)⁻¹ * (∫ x in S, laplaceTest u x ∂ν) = (1 - laplace ν u) / ν.real S
  apply (eq_div_iff hS.ne').2
  have hc : (ν.real S)⁻¹ * (∫ x in S, laplaceTest u x ∂ν) * ν.real S =
      ∫ x in S, laplaceTest u x ∂ν := by
    rw [mul_comm (ν.real S)⁻¹, mul_assoc, inv_mul_cancel₀ hS.ne', mul_one]
  rw [sub_mul, one_mul, hc]
  change (∫ x in S, laplaceTest u x ∂ν) + (∫ x in Sᶜ, laplaceTest u x ∂ν) =
    laplace ν u at hsplit
  rw [hcomp] at hsplit
  linarith

private noncomputable def expDrop (x : ℝ) : ℝ := 1 - exp (-x)

private lemma hasDerivAt_expDrop_zero : HasDerivAt expDrop 1 0 := by
  unfold expDrop
  refine (((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1).congr_deriv ?_
  simp

private lemma tendsto_normalised_expDrop {α : Type*} {l : Filter α} {r x : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hr' : ∀ᶠ t in l, r t ≠ 0) {c : ℝ} (hx : Tendsto x l (𝓝 c)) :
    Tendsto (fun t => expDrop (r t * x t) / r t) l (𝓝 c) := by
  have harg : Tendsto (fun t => r t * x t) l (𝓝 0) := by simpa using hr.mul hx
  have hcont := (continuousAt_dslope_same.mpr hasDerivAt_expDrop_zero.differentiableAt).tendsto
  have h := hx.mul (hcont.comp harg)
  rw [dslope_same, hasDerivAt_expDrop_zero.deriv, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hr'] with t ht
  have he := sub_smul_dslope expDrop 0 (r t * x t)
  rw [sub_zero, smul_eq_mul, show expDrop 0 = 0 by simp [expDrop], sub_zero] at he
  change x t * dslope expDrop 0 (r t * x t) = _
  exact (eq_div_iff ht).mpr (by rw [mul_comm _ (r t), ← mul_assoc, he])

private lemma survivalLimit_eq_of_subsequence
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {θ A B : ℝ} (hA : 0 < A) (hB : B < 1)
    {x₀ : Fin d → ℝ} (hx₀ : ∑ i, x₀ i = 1)
    {μ : ℝ → Measure (Fin d → ℝ)}
    (hμ : SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ μ)
    {w : ℝ → Fin d → ℝ} (hbox : ∀ t ≥ 0, ∀ i, w t i ∈ Icc A B)
    (hw : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w s i)
      (θ / 2 * mutationField P (decay t) (w t) i) t)
    {s : ℕ → ℝ} {c L : ℝ} (hs : Tendsto s atTop atTop)
    (hlim : Tendsto (w ∘ s) atTop (𝓝 (fun _ => c)))
    (hL : Tendsto (fun t => survivalLaplace (μ t) (unscale w 0)) atTop (𝓝 L)) :
    L = 1 - c := by
  let X (t : ℝ) := ∑ i, x₀ i * (w t i / (1 - decay t * w t i))
  let Y (t : ℝ) := (1 - decay t)⁻¹
  have hd := tendsto_decay.comp hs
  have hX : Tendsto (X ∘ s) atTop (𝓝 c) := by
    have hterm (i : Fin d) := tendsto_pi_nhds.mp hlim i
    have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
      ((hterm i).div (tendsto_const_nhds.sub (hd.mul (hterm i)))
        (show 1 - 0 * c ≠ 0 by simp)).const_mul (x₀ i))
    simpa only [X, Function.comp_def, Pi.div_apply, zero_mul, sub_zero, div_one,
      ← Finset.sum_mul, hx₀, one_mul] using hsum
  have hY : Tendsto (Y ∘ s) atTop (𝓝 1) := by
    simpa [Y, Function.comp_def] using
      (tendsto_const_nhds.sub hd).inv₀ (show (1 : ℝ) - 0 ≠ 0 by norm_num)
  have hn : ∀ᶠ n : ℕ in atTop, decay (s n) ≠ 0 :=
    Eventually.of_forall fun n => (decay_pos (s n)).ne'
  have hnum := tendsto_normalised_expDrop hd hn hX
  have hden := tendsto_normalised_expDrop hd hn hY
  have hlim' : Tendsto (fun n => 1 -
      expDrop (decay (s n) * X (s n)) / decay (s n) /
        (expDrop (decay (s n) * Y (s n)) / decay (s n))) atTop (𝓝 (1 - c)) := by
    simpa only [Pi.div_apply, Function.comp_apply, div_one] using
      (hnum.div hden one_ne_zero).const_sub 1
  apply tendsto_nhds_unique_of_eventuallyEq (hL.comp hs) hlim'
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  let t := s n
  have := hμ.isProbabilityMeasure t hn.le
  have hr : decay t < 1 := exp_lt_one_iff.mpr (by linarith)
  have hposY : 0 < decay t * Y t :=
    mul_pos (decay_pos t) (inv_pos.mpr (sub_pos.mpr hr))
  have hS : (μ t).real (survivalSet d) = expDrop (decay t * Y t) := by
    have h := measureReal_add_measureReal_compl (μ := μ t) measurableSet_survivalSet
    rw [extinction_mass hP hx₀ hμ hn] at h
    simpa [expDrop, Y, div_eq_mul_inv] using eq_sub_of_add_eq h
  have hSpos : 0 < (μ t).real (survivalSet d) := by
    rw [hS]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hposY))
  have hU (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : 0 < unscale w t i :=
    unscale_pos ht hA hB (hbox t ht i)
  have hLap := laplace_eq_characteristic hμ (unscale w) hU
    (fun t ht => hasDerivAt_unscale hP hA hB ht (hbox t ht) (hw t ht)) hn.le
  have hdot : x₀ ⬝ᵥ unscale w t = decay t * X t := by
    simp only [X, dotProduct, unscale, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcond := one_sub_survivalLaplace (hμ.ae_nonneg t hn.le)
    (fun i => (hU 0 le_rfl i).le) hSpos
  rw [hLap, hdot, hS] at hcond
  change survivalLaplace (μ t) (unscale w 0) =
    1 - (expDrop (decay t * X t) / decay t) / (expDrop (decay t * Y t) / decay t)
  rw [div_div_div_cancel_right₀ (decay_pos t).ne']
  change 1 - survivalLaplace (μ t) (unscale w 0) =
    expDrop (decay t * X t) / expDrop (decay t * Y t) at hcond
  linarith

-- Integrability and the limit of the stationary average at zero mutation.
private lemma continuousOn_correction {p : Fin d → ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    {w : ℝ → Fin d → ℝ} (hcont : ContinuousOn w (Ici 0))
    (hden : ∀ t ≥ 0, ∀ j, 0 < 1 - decay t * w t j) :
    ContinuousOn (fun t => correctionIntegrand p P (decay t) (w t)) (Ici 0) := by
  have hc : Continuous decay := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_decay t).continuousAt
  have hw (j : Fin d) : ContinuousOn (fun t => w t j) (Ici 0) :=
    (continuous_apply j).comp_continuousOn hcont
  unfold correctionIntegrand pairMean
  refine hc.continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_)
  exact ((hw j).sub (hw i)).pow 2 |>.div
    (continuousOn_const.sub (hc.continuousOn.mul (hw j))) (fun t ht => (hden t ht j).ne')

private lemma correction_bound {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {B r : ℝ} (hB : B < 1) (hr : r ∈ Icc 0 1) {w : Fin d → ℝ}
    (hw : ∀ i, w i ∈ Icc 0 B) :
    ‖correctionIntegrand p P r w‖ ≤ (1 / (1 - B)) * r := by
  have hden (i : Fin d) : 0 < 1 - r * w i :=
    one_sub_mul_pos hr.2 (hw i).1 (hw i).2 hB
  have hnonneg : 0 ≤ correctionIntegrand p P r w :=
    mul_nonneg hr.1 (pairMean_nonneg hp hP fun i j => div_nonneg (sq_nonneg _) (hden j).le)
  rw [norm_eq_abs, abs_of_nonneg hnonneg, mul_comm]
  refine mul_le_mul_of_nonneg_left (show pairMean p P _ ≤ _ from ?_) hr.1
  calc
    _ ≤ pairMean p P (fun _ _ => 1 / (1 - B)) := by
      apply pairMean_mono hp hP
      intro i j
      have hdiff : |w j - w i| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hw i).2, (hw j).1], by linarith [(hw j).2, (hw i).1]⟩
      have hsq : (w j - w i) ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have hrw := mul_le_of_le_one_left (hw j).1 hr.2
      exact div_le_div₀ (by norm_num) hsq (sub_pos.mpr hB) (by linarith [(hw j).2])
    _ = _ := by
      rw [pairMean_left p hP]
      simp only [dotProduct, ← Finset.sum_mul, hp_sum, one_mul]

private lemma integrableOn_decay : IntegrableOn decay (Ioi 0) := by
  have he : (fun t : ℝ => exp ((-1 / 2) * t)) = decay := by
    funext t
    unfold decay
    exact congrArg exp (by ring)
  rw [← he]
  exact integrableOn_exp_mul_Ioi (by norm_num) 0

private lemma integrableOn_correction {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ rowStochastic ℝ (Fin d))
    {B : ℝ} (hB : B < 1) {w : ℝ → Fin d → ℝ} (hc : ContinuousOn w (Ici 0))
    (hw : ∀ t ≥ 0, ∀ i, w t i ∈ Icc 0 B) :
    IntegrableOn (fun t => correctionIntegrand p P (decay t) (w t)) (Ioi 0) := by
  have hcont := continuousOn_correction (p := p) (P := P) hc (fun t ht j =>
    one_sub_mul_pos (decay_le_one ht) (hw t ht j).1 (hw t ht j).2 hB)
  refine (integrableOn_decay.const_mul (1 / (1 - B))).mono'
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ fun t ht =>
    correction_bound hp hp_sum hP hB ⟨(decay_pos t).le, decay_le_one ht.le⟩ (hw t ht.le)

private lemma stationaryMean_tendsto {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) (hpP : p ᵥ* P = p)
    {θ A B : ℝ} (hA : 0 < A) (hB : B < 1) {w : ℝ → Fin d → ℝ}
    (hbox : ∀ t ≥ 0, ∀ i, w t i ∈ Icc A B)
    (hw : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w s i)
      (θ / 2 * mutationField P (decay t) (w t) i) t) :
    Tendsto (fun t => p ⬝ᵥ w t) atTop
      (𝓝 (p ⬝ᵥ w 0 + θ / 2 * ∫ t in Ioi 0, correctionIntegrand p P (decay t) (w t))) := by
  let f (t : ℝ) := correctionIntegrand p P (decay t) (w t)
  have hc : ContinuousOn w (Ici 0) :=
    continuousOn_pi.mpr fun i t ht => (hw t ht i).continuousAt.continuousWithinAt
  have hbox' (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : w t i ∈ Icc 0 B :=
    ⟨hA.le.trans (hbox t ht i).1, (hbox t ht i).2⟩
  have hint : IntegrableOn f (Ioi 0) := integrableOn_correction hp hp_sum hP hB hc hbox'
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => p ⬝ᵥ w t) (θ / 2 * f t) t :=
    hasDerivAt_stationaryMean hP hpP
      (fun i => one_sub_mul_pos (decay_le_one ht) (hbox' t ht i).1 (hbox' t ht i).2 hB)
      (hw t ht)
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hint
    (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))).const_mul (θ / 2)
  refine (hlim.const_add (p ⬝ᵥ w 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hcont : ContinuousOn f (Ici 0) := continuousOn_correction hc
    (fun t ht i => one_sub_mul_pos (decay_le_one ht) (hbox' t ht i).1 (hbox' t ht i).2 hB)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s ((uIcc_of_le ht ▸ hs : s ∈ Icc 0 t).1))
    (ContinuousOn.intervalIntegrable_of_Icc ht
      ((hcont.const_mul (θ / 2)).mono Icc_subset_Ici_self))
  rw [intervalIntegral.integral_const_mul] at hFTC
  change (p ⬝ᵥ w 0) + θ / 2 * (∫ s in 0..t, f s) = p ⬝ᵥ w t
  linarith

private lemma mutationField_bound {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) {B r : ℝ} (hB : B < 1) (hr : r ∈ Icc 0 1)
    {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Icc 0 B) (i : Fin d) :
    ‖mutationField P r v i‖ ≤ 1 / (1 - B) := by
  unfold mutationField
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, P i j * (1 / (1 - B)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hPij : 0 ≤ P i j := nonneg_of_mem_rowStochastic hP
      have hden : 0 < 1 - r * v j := one_sub_mul_pos hr.2 (hv j).1 (hv j).2 hB
      have hratio₀ : 0 ≤ (1 - r * v i) / (1 - r * v j) :=
        (div_pos (one_sub_mul_pos hr.2 (hv i).1 (hv i).2 hB) hden).le
      have hratio : (1 - r * v i) / (1 - r * v j) ≤ 1 / (1 - B) := by
        have hmul := mul_le_of_le_one_left (hv j).1 hr.2
        exact div_le_div₀ (by norm_num) (by linarith [mul_nonneg hr.1 (hv i).1])
          (sub_pos.mpr hB) (by linarith [(hv j).2])
      have hdiff : |v j - v i| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hv i).2, (hv j).1], by linarith [(hv j).2, (hv i).1]⟩
      rw [norm_mul, norm_mul, norm_eq_abs, abs_of_nonneg hPij, norm_eq_abs, norm_eq_abs,
        abs_of_nonneg hratio₀, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hratio₀ hdiff).trans hratio) hPij
    _ = _ := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

private lemma tendsto_characteristics_zero {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) {A B : ℝ} (hA : 0 < A) (hB : B < 1)
    {w : ℝ → ℝ → Fin d → ℝ} {a : Fin d → ℝ}
    (hinit : ∀ θ > 0, w θ 0 = a)
    (hbox : ∀ θ > 0, ∀ t ≥ 0, ∀ i, w θ t i ∈ Icc A B)
    (hd : ∀ θ > 0, ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w θ s i)
      (θ / 2 * mutationField P (decay t) (w θ t) i) t) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    Tendsto (fun θ => w θ t i) (𝓝[>] 0) (𝓝 (a i)) := by
  let C : ℝ := 1 / (1 - B)
  have hbound (θ : ℝ) (hθ : 0 < θ) (s : ℝ) (hs : 0 ≤ s) :
      ‖θ / 2 * mutationField P (decay s) (w θ s) i‖ ≤ θ / 2 * C := by
    rw [norm_mul, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ θ / 2)]
    exact mul_le_mul_of_nonneg_left (mutationField_bound hP hB
      ⟨(decay_pos s).le, decay_le_one hs⟩
      (fun i => ⟨hA.le.trans (hbox θ hθ s hs i).1, (hbox θ hθ s hs i).2⟩) i) (by positivity)
  have hle (θ : ℝ) (hθ : 0 < θ) :
      ‖w θ t i - a i‖ ≤ θ / 2 * C * t := by
    simpa only [hinit θ hθ, sub_zero] using norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun s (hs : s ∈ Icc 0 t) => (hd θ hθ s hs.1 i).continuousAt.continuousWithinAt)
      (fun s (hs : s ∈ Ico 0 t) => (hd θ hθ s hs.1 i).hasDerivWithinAt)
      (fun s hs => hbound θ hθ s hs.1) t (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hlin : Tendsto (fun θ : ℝ => θ / 2 * C * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ => θ / 2 * C * t) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hlin.eventually (gt_mem_nhds hε)] with θ hθ hε'
  exact (show dist (w θ t i) (a i) ≤ θ / 2 * C * t by
    simpa only [Real.dist_eq, ← Real.norm_eq_abs] using hle θ hθ).trans_lt hε'

private lemma tendsto_correctionIntegral {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) {B : ℝ} (hB : B < 1)
    {w : ℝ → ℝ → Fin d → ℝ} {a : Fin d → ℝ} (ha : ∀ i, a i ∈ Icc 0 B)
    (hbox : ∀ θ > 0, ∀ t ≥ 0, ∀ i, w θ t i ∈ Icc 0 B)
    (hcont : ∀ θ > 0, ContinuousOn (w θ) (Ici 0))
    (hlim : ∀ t ≥ 0, ∀ i, Tendsto (fun θ => w θ t i) (𝓝[>] 0) (𝓝 (a i))) :
    Tendsto (fun θ => ∫ t in Ioi 0, correctionIntegrand p P (decay t) (w θ t)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi 0, correctionIntegrand p P (decay t) a)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => (1 / (1 - B)) * decay t)
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (integrableOn_correction hp hp_sum hP hB (hcont θ hθ) (hbox θ hθ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t ht =>
      correction_bound hp hp_sum hP hB ⟨(decay_pos t).le, decay_le_one ht.le⟩
        (hbox θ hθ t ht.le)
  · exact integrableOn_decay.const_mul _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t ht => ?_
    have hm (i : Fin d) := hlim t ht.le i
    have hden (i : Fin d) : 1 - decay t * a i ≠ 0 :=
      (one_sub_mul_pos (decay_le_one ht.le) (ha i).1 (ha i).2 hB).ne'
    exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((((hm j).sub (hm i)).pow 2).div
        (tendsto_const_nhds.sub ((hm j).const_mul (decay t))) (hden j)).const_mul
          (p i * P i j)).const_mul (decay t)

private lemma integrableOn_decay_div {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    IntegrableOn (fun t => decay t / (1 - decay t * a)) (Ioi 0) := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < 1 - decay t * a :=
    one_sub_mul_pos (decay_le_one ht) ha le_rfl ha'
  have hd : Continuous decay := by unfold decay; fun_prop
  have hc : ContinuousOn (fun t => decay t / (1 - decay t * a)) (Ioi 0) :=
    hd.continuousOn.div (continuousOn_const.sub (hd.continuousOn.mul_const a))
      (fun t ht => (hpos t ht.le).ne')
  refine (integrableOn_decay.const_mul (1 / (1 - a))).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht => ?_
  rw [norm_eq_abs, abs_of_nonneg (div_nonneg (decay_pos t).le (hpos t ht.le).le)]
  calc
    _ ≤ decay t / (1 - a) := div_le_div₀ (decay_pos t).le le_rfl (sub_pos.mpr ha')
      (sub_le_sub_left (mul_le_of_le_one_left ha (decay_le_one ht.le)) 1)
    _ = _ := by
      rw [div_eq_mul_one_div]
      exact mul_comm _ _

private lemma scalar_correction_integral {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∫ t in Ioi 0, decay t / (1 - decay t * a) = -(2 / a) * log (1 - a) := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < 1 - decay t * a :=
    one_sub_mul_pos (decay_le_one ht) ha.le le_rfl ha'
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => 2 / a * log (1 - decay s * a))
        (decay t / (1 - decay t * a)) t := by
    refine (((hasDerivAt_log (hpos t ht).ne').comp t
      (((hasDerivAt_decay t).mul_const a).const_sub 1)).const_mul (2 / a)).congr_deriv ?_
    have hne := (hpos t ht).ne'
    generalize he : 1 - decay t * a = den at hne ⊢
    field_simp [ha.ne']
  have hint := integrableOn_decay_div ha.le ha'
  have hlim : Tendsto (fun t => 2 / a * log (1 - decay t * a)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t => 1 - decay t * a) atTop (𝓝 1) := by
      simpa only [zero_mul, sub_zero] using (tendsto_decay.mul_const a).const_sub 1
    simpa only [Function.comp_apply, log_one, mul_zero] using
      ((continuousAt_log one_ne_zero).tendsto.comp harg).const_mul (2 / a)
  simpa only [decay, zero_div, neg_zero, exp_zero, one_mul, zero_sub, neg_mul] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hd t ht) hint hlim

private lemma correctionIntegral_formula (p : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) :
    (∫ t in Ioi 0, correctionIntegrand p P (decay t) (fun i => φ i / (1 + φ i))) / 2 =
      ∑ i, ∑ j, p j * P j i * (1 + φ i) * (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 *
        (log (1 + φ i) / φ i) := by
  let a (i : Fin d) := φ i / (1 + φ i)
  have hpos (i : Fin d) : 0 < 1 + φ i := by linarith [hφ i]
  have ha (i : Fin d) : 0 < a i := div_pos (hφ i) (hpos i)
  have ha' (i : Fin d) : a i < 1 := (div_lt_one (hpos i)).mpr (by linarith)
  let g (i j : Fin d) (t : ℝ) :=
    (p i * P i j * (a j - a i) ^ 2) * (decay t / (1 - decay t * a j))
  have hg (i j : Fin d) : IntegrableOn (g i j) (Ioi 0) :=
    (integrableOn_decay_div (ha j).le (ha' j)).const_mul _
  have h : (fun t => correctionIntegrand p P (decay t) a) = fun t => ∑ i, ∑ j, g i j t := by
    funext t
    simp only [correctionIntegrand, pairMean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold g; ring
  change (∫ t in Ioi 0, correctionIntegrand p P (decay t) a) / 2 = _
  rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hg i j)]
  have hsum : (∑ i, ∫ t in Ioi 0, ∑ j, g i j t) = ∑ i, ∑ j, ∫ t in Ioi 0, g i j t :=
    Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hg i j)
  rw [hsum]
  simp only [Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => (∫ t in Ioi 0, g i j t) / 2)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (∫ t in Ioi 0, g j i t) =
    (p j * P j i * (a i - a j) ^ 2) *
      (∫ t in Ioi 0, decay t / (1 - decay t * a i)) from integral_const_mul _ _,
    scalar_correction_integral (ha i) (ha' i)]
  have he (i : Fin d) : 1 - a i = (1 + φ i)⁻¹ := by
    unfold a
    field_simp [(hpos i).ne']
    ring
  have hd : a i - a j = 1 / (1 + φ j) - 1 / (1 + φ i) := by
    rw [one_div, one_div, ← he i, ← he j]
    ring
  rw [hd, he i, log_inv]
  unfold a
  field_simp [(hpos i).ne', (hpos j).ne', (hφ i).ne']

end

/-- **Quasi-stationary allele distribution of a subcritical neutral multitype branching diffusion,
to first order in the mutation rate** (Burden and Griffiths 2023, Theorem 1, numbered as in
arXiv:2107.13197v3). Let `P` be an irreducible stochastic `d × d` matrix (`Matrix.rowStochastic`,
`Matrix.IsIrreducible`) and `π` a stationary distribution of `P`: `πᵢ ≥ 0`, `∑ᵢ πᵢ = 1` and
`π P = π`. Let `x₀ᵢ ≥ 0` with `∑ᵢ x₀ᵢ = 1`. For each overall mutation rate `θ > 0`, let `μ θ` be
a family of measures that solves the Kolmogorov forward equation (`SolvesForwardEquation`) of the
neutral multitype Feller diffusion with diffusion coefficient `1/2`, Malthusian growth parameter
`α = -1/2` and mutation rate matrix `γ = ½ θ (P - 1)` (`mutationRateMatrix θ P`), started at `x₀`:
the equation `d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` that the source states for the laws of the
diffusion (its Eq. (4), which it calls a backward Kolmogorov equation), on the exponentials
`f(x) = e^{-φ·x}`. Fix `φ` with `φᵢ > 0` for all `i`, and suppose that for each `θ > 0` the
Laplace transform at `φ` of `μ θ t` conditioned on a positive total mass (`survivalLaplace`) tends
to `ζ(θ)` as `t → ∞`. Then, as `θ → 0` with `θ > 0`,

$$\zeta(\theta) = \sum_{i=1}^d \frac{\pi_i}{1 + \varphi_i}
  - \theta \sum_{i,j=1}^d \pi_j P_{ji} (1 + \varphi_i)
    \Big(\frac{1}{1 + \varphi_j} - \frac{1}{1 + \varphi_i}\Big)^2
    \frac{\log(1 + \varphi_i)}{\varphi_i} + o(\theta).$$

The normalisation `α = -1/2` is the source's (Section 5.1); there, results for any `α < 0` follow
by the substitutions `φ ↦ φ / (2|α|)` and `θ ↦ θ / (2|α|)`. The source presupposes the limit
`ζ(θ)`, the Laplace transform of the quasi-stationary distribution (its Lemma 1); the statement
takes it as a hypothesis.

Source: C. J. Burden and R. C. Griffiths, "The stationary and quasi-stationary properties of
neutral multi-type branching process diffusions", Stochastic Models 39 (2023), 185–218,
https://doi.org/10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3,
https://arxiv.org/abs/2107.13197v3: Theorem 1 (Eqs. (30)–(32)), with the model of Section 2
(Eqs. (3)–(5)), Lemma 1 and Section 5.1 (Eqs. (27)–(28)). -/
public theorem quasiStationaryLaplace_firstOrder {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d)) (hP_irred : P.IsIrreducible) (π : Fin d → ℝ)
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (hπP : π ᵥ* P = π)
    (x₀ : Fin d → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (μ : ℝ → ℝ → Measure (Fin d → ℝ))
    (hμ : ∀ θ, 0 < θ → SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ (μ θ))
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) (ζ : ℝ → ℝ)
    (hζ : ∀ θ, 0 < θ → Tendsto (fun t => survivalLaplace (μ θ t) φ) atTop (𝓝 (ζ θ))) :
    (fun θ => ζ θ - (∑ i, π i / (1 + φ i) -
        θ * ∑ i, ∑ j, π j * P j i * (1 + φ i) * (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 *
          (Real.log (1 + φ i) / φ i))) =o[𝓝[>] 0] fun θ => θ
    := by
  have : Nonempty (Fin d) := by
    suffices ∃ i, 0 < x₀ i from ⟨this.choose⟩
    by_contra! h
    have hh (i : Fin d) : x₀ i = 0 := le_antisymm (h i) (hx₀_nonneg i)
    simp [hh] at hx₀_sum
  let a (i : Fin d) := φ i / (1 + φ i)
  have hφ' (i : Fin d) : 0 < 1 + φ i := by linarith [hφ i]
  have ha₀ (i : Fin d) : 0 < a i := div_pos (hφ i) (hφ' i)
  have ha₁ (i : Fin d) : a i < 1 := (div_lt_one (hφ' i)).mpr (by linarith)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  let A := a i
  let B := a j
  have hA : 0 < A := ha₀ i
  have hB : B < 1 := ha₁ j
  have ha (i : Fin d) : a i ∈ Icc A B := ⟨hi i (Finset.mem_univ i), hj i (Finset.mem_univ i)⟩
  have hsol (θ : ℝ) : ∃ w : ℝ → Fin d → ℝ, 0 < θ →
      w 0 = a ∧ (∀ t ≥ 0, ∀ i, w t i ∈ Icc A B) ∧
        ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => w s i)
          (θ / 2 * mutationField P (decay t) (w t) i) t := by
    by_cases h : 0 < θ
    · obtain ⟨w, hw⟩ := exists_characteristic P hP h.le hA (ha j).1 hB a ha
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => a, fun hθ => (h hθ).elim⟩
  choose w hw using hsol
  have hζ' (θ : ℝ) (hθ : 0 < θ) :
      ζ θ = 1 - (π ⬝ᵥ a + θ / 2 *
        ∫ t in Ioi 0, correctionIntegrand π P (decay t) (w θ t)) := by
    obtain ⟨s, c, hs, hconsensus⟩ := exists_consensus_subsequence hπ_nonneg hπ_sum hP hP_irred
      hπP hθ hA hB (hw θ hθ).2.1 (hw θ hθ).2.2
    have hinit : unscale (w θ) 0 = φ := unscale_initial φ hφ (hw θ hθ).1
    have hζ'' := survivalLimit_eq_of_subsequence hP hA hB hx₀_sum (hμ θ hθ)
      (hw θ hθ).2.1 (hw θ hθ).2.2 hs hconsensus (hinit ▸ hζ θ hθ)
    have hmean := stationaryMean_tendsto hπ_nonneg hπ_sum hP hπP hA hB
      (hw θ hθ).2.1 (hw θ hθ).2.2
    have hconsensus' : Tendsto (fun n => π ⬝ᵥ w θ (s n)) atTop (𝓝 c) := by
      have hcont : Continuous fun v : Fin d → ℝ => π ⬝ᵥ v := by unfold dotProduct; fun_prop
      simpa only [Function.comp_def, dotProduct, ← Finset.sum_mul, hπ_sum, one_mul] using
        hcont.continuousAt.tendsto.comp hconsensus
    have hc := tendsto_nhds_unique hconsensus' (hmean.comp hs)
    rw [(hw θ hθ).1] at hc
    rw [hζ'', hc]
  have hlead : 1 - π ⬝ᵥ a = ∑ i, π i / (1 + φ i) := by
    nth_rw 1 [← hπ_sum]
    rw [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold a
    field_simp [(hφ' i).ne']
    ring
  have hbox (θ : ℝ) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
      w θ t i ∈ Icc 0 B :=
    ⟨hA.le.trans ((hw θ hθ).2.1 t ht i).1, ((hw θ hθ).2.1 t ht i).2⟩
  have hInt := tendsto_correctionIntegral hπ_nonneg hπ_sum hP hB
    (fun i => ⟨(ha₀ i).le, (ha i).2⟩) hbox
    (fun θ hθ => continuousOn_pi.mpr fun i t ht =>
      ((hw θ hθ).2.2 t ht i).continuousAt.continuousWithinAt)
    (fun t ht i => tendsto_characteristics_zero hP hA hB (fun θ hθ => (hw θ hθ).1)
      (fun θ hθ => (hw θ hθ).2.1) (fun θ hθ => (hw θ hθ).2.2) ht i)
  rw [← hlead, ← correctionIntegral_formula π P φ hφ]
  have hpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  apply isLittleO_of_tendsto' (hpos.mono fun θ hθ h => (hθ.ne' h).elim)
  let I (θ : ℝ) := ∫ t in Ioi 0, correctionIntegrand π P (decay t) (w θ t)
  let J := ∫ t in Ioi 0, correctionIntegrand π P (decay t) a
  have hlim : Tendsto (fun θ => (J - I θ) / 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto I (𝓝[>] 0) (𝓝 J) := hInt
    simpa only [sub_self, zero_div] using (h.const_sub J).div_const 2
  refine hlim.congr' ?_
  filter_upwards [hpos] with θ hθ
  rw [hζ' θ hθ]
  change (J - I θ) / 2 = (1 - (π ⬝ᵥ a + θ / 2 * I θ) -
    (1 - π ⬝ᵥ a - θ * (J / 2))) / θ
  field_simp [hθ.ne']
  ring

end WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationaryWanted

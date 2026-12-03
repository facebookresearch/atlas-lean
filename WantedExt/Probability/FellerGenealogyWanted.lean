/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.FellerGenealogy
public import WantedExt.Biology.PolyaAeppliFellerWanted
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The genealogy of a Feller diffusion as a pure-birth forest

Fix a positive initial mass, drift `α` and an observation time `t > 0`. Record the ancestors
of the time-`t` mass at any finite sequence of chronological cuts starting at zero. Equality
of these forest laws records parentage at each resolution, but does not itself couple the
resolutions. At one positive cut the width can be compared with the pre-existing
Pólya–Aeppli count law. The projectivity statement contracts an inserted layer of a joint
mass–forest observation. The process target retains one terminal mass and the history of its
surviving ancestors; it does not assert the existence of a joint continuous mass path.

Source: Conrad J. Burden and Robert C. Griffiths, *Coalescence and sampling distributions for
Feller diffusions*, Theoretical Population Biology 155 (2024), 67–76,
[arXiv:2210.12894v2](https://arxiv.org/abs/2210.12894v2), §5, pp. 18–21.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MathlibExt.Probability.FellerGenealogy
open MathlibExt.Probability.FellerBranchingDiffusion
open WantedExt.Biology.PolyaAeppliFellerWanted
open Real

universe u

namespace WantedExt.Probability.FellerGenealogy

/-- For positive time, the Feller kernel's Poisson cluster intensity with diffusion
coefficient `1/2` is exactly the ancestor-count intensity `fellerMu α t` of (8). -/
public theorem clusterMean_eq_fellerMu (α : ℝ) {t : ℝ} (ht : 0 < t) :
    clusterMean (1/2) α t = fellerMu α t := by
  by_cases ha : α = 0
  · subst α
    simp [clusterMean, growth, fellerMu]; ring
  · have he : exp (α*t) - 1 ≠ 0 := sub_ne_zero.mpr fun h =>
      (mul_ne_zero ha ht.ne') ((exp_eq_one_iff _).mp h)
    simp only [clusterMean, growth, fellerMu, ha, ↓reduceIte]
    field_simp

private lemma growth_deriv (α r : ℝ) : HasDerivAt (growth α) (exp (α*r)) r := by
  change HasDerivAt (fun v => if α = 0 then v else (exp (α*v)-1)/α) _ _
  by_cases ha : α = 0
  · subst α
    simp only [↓reduceIte, zero_mul, exp_zero]
    exact hasDerivAt_id r
  · have h := (((hasDerivAt_id r).const_mul α).exp.sub_const 1).div_const α
    simpa [ha] using h

private lemma rate_eq_log_slope (α : ℝ) {r : ℝ} (hr : 0 < r) :
    birthRate α r = exp (α*r) / growth α r := by
  by_cases ha : α = 0
  · subst α; simp [birthRate, growth]
  · have he : exp (α*r) - 1 ≠ 0 := sub_ne_zero.mpr fun h =>
      (mul_ne_zero ha hr.ne') ((exp_eq_one_iff _).mp h)
    simp only [birthRate_of_ne ha, neg_mul, exp_neg, growth, ha, ↓reduceIte]
    field_simp

/-- At forward time `t-s`, for `0 < s < t`, the Yule success parameter is `1-fellerP α s t`;
the Pólya–Aeppli convention uses its complement as the geometric tail ratio. -/
public theorem clockSuccess_eq_one_sub_fellerP (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (clockSuccess (fun u => birthRate α (t-u)) 0 (t-s) : ℝ) = 1 - fellerP α s t := by
  have ht := hs.trans hst
  have hts := sub_nonneg.mpr hst.le
  have hp (w : ℝ) (hw : w ∈ Set.uIcc 0 (t-s)) : 0 < t-w := by
    rw [uIcc_of_le hts] at hw; linarith [hw.2]
  have hc : ContinuousOn (fun w => birthRate α (t-w)) (uIcc 0 (t-s)) := by
    apply ContinuousOn.congr _ (fun w hw => rate_eq_log_slope α (hp w hw))
    apply ContinuousOn.div (by fun_prop) _ (fun w hw => (growth_pos α (hp w hw)).ne')
    exact (fun w hw => ((growth_deriv α (t-w)).comp w
      ((hasDerivAt_id w).const_sub t)).continuousAt.continuousWithinAt)
  have hd (w : ℝ) (hw : w ∈ uIcc 0 (t-s)) : HasDerivAt (fun z => -log (growth α (t-z)))
      (birthRate α (t-w)) w := by
    have h := (((growth_deriv α (t-w)).comp w ((hasDerivAt_id w).const_sub t)).log
      (growth_pos α (hp w hw)).ne').neg
    simpa [Function.comp_def, Pi.neg_def, neg_div, rate_eq_log_slope α (hp w hw)] using h
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hnon : 0 ≤ ∫ w in (0:ℝ)..t-s, birthRate α (t-w) :=
    intervalIntegral.integral_nonneg hts (fun w hw => (rates_pos α
      (hp w (by rwa [uIcc_of_le hts]))).1.le)
  change exp (-max 0 (∫ w in 0..t-s, birthRate α (t-w))) = _
  rw [max_eq_right hnon, hI, sub_zero, sub_sub_cancel]
  rw [show -(-log (growth α s) - -log (growth α t)) = log (growth α s) - log (growth α t) by ring,
    exp_sub, exp_log (growth_pos _ hs), exp_log (growth_pos _ ht)]
  by_cases ha : α = 0
  · simp [growth, ha, fellerP]
  · have he : exp (α*t) - 1 ≠ 0 := sub_ne_zero.mpr fun h =>
      (mul_ne_zero ha ht.ne') ((exp_eq_one_iff _).mp h)
    simp only [growth, ha, ↓reduceIte, fellerP]
    have he' : 1 - exp (α*t) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp he).symm
    field_simp
    ring

/-- The width at the sole positive cut `v=t-s` (level one, not the founder level) has the
unconditional Pólya–Aeppli law of the whole observed population: Poisson mean `x*fellerMu α t`,
geometric tail ratio `p=fellerP α s t`. The same width has the same distribution as
`wholeAncestorCount` for any two-time Feller family measure at forward time `v` and lag `s`.
This is equality of count laws, not a coupling of labeled families and ordered trees.
Burden–Griffiths, Theorem 1, (14), and its founder-family interpretation at the start of §5. -/
theorem_wanted oneCut_width_ancestor_law (α s t : ℝ) (x : ℝ≥0) (hx : 0 < x)
    (hs : 0 < s) (hst : s < t) :
    let W := (fellerForest α t [t-s] 0 x).map (fun f => f.width 1)
    ∃ p : unitInterval, (p : ℝ) = fellerP α s t ∧
      W = polyaAeppliMeasure (Real.toNNReal (x * fellerMu α t)) p ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → ℝ≥0) (F : Ω → FiniteMeasure ℝ), IsFellerFamilyLaw P X F α x (t-s) s →
        HasLaw (fun ω => wholeAncestorCount (F ω)) W P

/-- **Burden–Griffiths, Lemma 2.** For real `α`, positive initial mass `x`, `0 < s < t`,
and strictly increasing cuts starting at zero and ending no later than `t-s`, the time-`t`
forest equals in law the reconstructed birth–death forest stopped at `t-s`. For `α ≠ 0` its
unpruned per-lineage birth rate is `b=α/(1-exp(-α*s))` and death rate `b*exp(-α*s)`;
both are `1/s` at criticality. Each retained founder is conditioned on survival to `t-s`.
Their number is independently Poisson with mean `x*fellerMu α t`, i.e. `2*x/t` at zero drift
and `2*x*α*exp(α*t)/(exp(α*t)-1)` otherwise. This is an equality of forest measures. -/
theorem_wanted reconstructed_cut_law (α s t : ℝ) (x : ℝ≥0) (hx : 0 < x)
    (hs : 0 < s) (hst : s < t) (cuts : List ℝ) (hcuts : (0 :: cuts).Pairwise (· < ·))
    (hT : ∀ v ∈ cuts, v ≤ t-s) :
    fellerForest α t cuts 0 x = poissonForest α t x
      (cond (bdFounder (birthRate α s) (deathRate α s) (t-s) cuts 0) {f | f ≠ .nil})

/-- Compatibility obligation for the Poisson–Erlang encoding of the family decomposition
in Burden–Griffiths, §2.3 (7)–(8) and §5; it is not a separately numbered source theorem.
For `t > 0`, `x > 0`, real `α` and `ValidCuts t (a ++ v :: b)`, deleting the inserted
cut `v` contracts its forest layer and drops its mass coordinate, leaving exactly the
coarser *joint* law. The last positive cut may be deleted. -/
theorem_wanted fellerObservation_projective (α t : ℝ) (x : ℝ≥0) (ht : 0 < t) (hx : 0 < x)
    (a b : List ℝ) (v : ℝ) (hc : ValidCuts t (a ++ v :: b)) :
    (fellerObservation α t (a ++ v :: b) 0 x).map (forgetObservation a.length) =
      fellerObservation α t (a ++ b) 0 x

/-- **Burden–Griffiths, Theorem 3, finite-cut law.** For real drift `α`, positive initial
mass `x` and observation time `t > 0`, the Feller forest on any finite, strictly increasing
grid from zero ending before `t` has the law of a Poisson forest of independent pure-birth
lineages. Its per-lineage rate at `0 ≤ u < t` is `α/(1-exp(-α*(t-u)))` for `α ≠ 0`, and
`1/(t-u)` at criticality. This is an unconditional equality of forest measures, including
the empty forest; it requires neither a common probability space nor a terminal mass draw. -/
theorem_wanted pureBirth_cut_law (α t : ℝ) (x : ℝ≥0) (ht : 0 < t) (hx : 0 < x)
    (l : List ℝ) (hl : ValidCuts t l) :
    fellerForest α t l 0 x = poissonForest α t x (yuleFounder (fun u => birthRate α (t-u)) l 0)

/-- **Process-level strengthening of the finite-cut law.** For real `α`, `x > 0` and `t > 0`,
there is one law
on terminal mass and compatible histories. At each valid grid the forest marginal equals
both the Feller forest and the Poisson mixture of pure-birth trees with single-lineage rate
`α/(1-exp(-α*(t-u)))` for nonzero drift, `1/(t-u)` at criticality (`0 ≤ u < t`).
The terminal mass and that forest have the joint marginal read from the same family draw;
no continuous mass-path realization is requested. This terminal coordinate identifies the
survival event: almost surely, simultaneously on valid grids, the forest is nonempty iff
terminal mass is positive. On survival the lineage count tends to infinity from the left;
it is finite at each strictly earlier cut. Only valid-grid laws are specified. -/
theorem_wanted pureBirth_genealogy_law (α t : ℝ) (x : ℝ≥0) (hx : 0 < x) (ht : 0 < t) :
    ∃ P : Measure (ℝ≥0 × History t), IsProbabilityMeasure P ∧
      (∀ l, ValidCuts t l →
        P.map (fun ω => (ω.2.val l, ω.1)) = (fellerObservation α t l 0 x).map
          (fun a => (a.1, a.2 (l.length+1))) ∧
        P.map (fun ω => ω.2.val l) = fellerForest α t l 0 x ∧
        P.map (fun ω => ω.2.val l) = poissonForest α t x
          (yuleFounder (fun u => birthRate α (t-u)) l 0)) ∧
      (∀ᵐ ω ∂P, (∀ l, ValidCuts t l → (ω.2.val l ≠ .nil ↔ 0 < ω.1)) ∧
        (0 < ω.1 → Tendsto ω.2.lineages (𝓝[<] t) atTop))

end WantedExt.Probability.FellerGenealogy

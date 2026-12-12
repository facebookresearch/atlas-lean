/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ExcessDegreeLaw
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for excess-degree sampling

A three-leaf star and an isolate distinguish the uniform vertex from the uniform half-edge.
A telescoping heavy-tailed excess law shows that the generating function of the vertex law
can have a finite left derivative even when the second factorial moment diverges.
-/

namespace ExcessDegreeTest

open MathlibExt.Probability MeasureTheory Filter Set
open scoped Topology

private def degrees (i : Fin 5) : ℕ := if i = 0 then 0 else if i = 4 then 3 else 1

example : ∃ (p : PMF ℕ) (pos : 0 < (6 / 5 : ℝ))
    (m : HasSum (fun k : ℕ ↦ k * (p k).toReal) (6 / 5 : ℝ)),
    (p 0).toReal = 1 / 5 ∧ (p 3).toReal = 1 / 5 ∧
    (excessDegreeLaw p (6 / 5) pos m 0).toReal = 1 / 2 ∧
    (excessDegreeLaw p (6 / 5) pos m 1).toReal = 0 ∧
    (excessDegreeLaw p (6 / 5) pos m 2).toReal = 1 / 2 := by
  have tot : ∑ v, degrees v = 6 := by decide
  have data := uniformHalfEdge_excessDegree degrees (show 0 < ∑ v, degrees v by decide)
  dsimp only at data; rw [tot, Fintype.card_fin] at data; simp only [Nat.cast_ofNat] at data
  obtain ⟨p, pos, mean, pm, qm⟩ := data
  let count := fun k : ℕ ↦ (Finset.univ.filter
    (fun e : Σ v, Fin (degrees v) ↦ degrees e.1 - 1 = k)).card
  refine ⟨p, pos, mean, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pm]; norm_num [show (Finset.univ.filter (fun v ↦ degrees v = 0)).card = 1 by decide]
  · rw [pm]; norm_num [show (Finset.univ.filter (fun v ↦ degrees v = 3)).card = 1 by decide]
  all_goals rw [qm, Fintype.card_sigma]; simp only [Fintype.card_fin, tot]
  · change (count 0 : ℝ) / 6 = _; rw [show count 0 = 3 by decide]; norm_num
  · change (count 1 : ℝ) / 6 = _; rw [show count 1 = 0 by decide]; norm_num
  · change (count 2 : ℝ) / 6 = _; rw [show count 2 = 3 by decide]; norm_num

-- Different isolate probabilities can realize the same excess law, but give different means.
example : ∃ p r : PMF ℕ, p ≠ r ∧ (p 0).toReal = 0 ∧ (r 0).toReal = 1 / 2 ∧
    (∃ hp mp, excessDegreeLaw p 3 hp mp = PMF.pure 2) ∧
    ∃ hr mr, excessDegreeLaw r (3 / 2) hr mr = PMF.pure 2 := by
  let q : PMF ℕ := PMF.pure 2
  have reciprocal : (∑' k : ℕ, (q k).toReal / ((k + 1 : ℕ) : ℝ)) = 1 / 3 := by
    rw [tsum_eq_single 2 (fun n hn ↦ by simp [q, PMF.pure_apply, hn])]; norm_num [q, PMF.pure_apply]
  have ex (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) := excessDegree_inverse q a ha
  obtain ⟨P, hp, _⟩ := (ex 0 (by constructor <;> norm_num)).2.1
  obtain ⟨R, hr, _⟩ := (ex (1 / 2) (by constructor <;> norm_num)).2.1
  have mP := ((ex 0 (by constructor <;> norm_num)).2.2 P hp).1
  have mR := ((ex (1 / 2) (by constructor <;> norm_num)).2.2 R hr).1
  rw [reciprocal] at mP mR; norm_num at mP mR
  obtain ⟨p0, pos, mean, orig⟩ := hp; obtain ⟨r0, pos', mean', other⟩ := hr
  refine ⟨P.2, R.2, fun eq ↦ ?_, p0, r0, ?_, ?_⟩
  · rw [eq, r0] at p0; norm_num at p0
  · rw [← mP]; exact ⟨pos, mean, orig⟩
  · rw [← mR]; exact ⟨pos', mean', other⟩

private noncomputable def term (n : ℕ) : ℝ := 1 / ((n + 1 : ℝ) * (n + 2))
private theorem positive (n) : 0 ≤ term n := by unfold term; positivity
private theorem normed : HasSum term 1 := by
  let t := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have delta (n : ℕ) : term n = t n - t (n + 1) := by
    dsimp [t, term]; push_cast; field_simp; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg positive]; simp_rw [delta, Finset.sum_range_sub']
  simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

private noncomputable def heavy : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (term n), CompleteLattice.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg positive normed.summable,
      normed.tsum_eq, ENNReal.ofReal_one])⟩
private theorem mass_heavy (n) : (heavy n).toReal = term n := ENNReal.toReal_ofReal (positive n)

private theorem infinite_mean : ¬ Summable (fun n : ℕ ↦ (n : ℝ) * (heavy n).toReal) := by
  simp only [mass_heavy]; intro finite
  have tail := (summable_nat_add_iff 1).mpr finite
  have compare (n : ℕ) : 1 / (((n + 2 : ℕ) : ℝ)) ≤ 3 * (((n + 1 : ℕ) : ℝ) * term (n + 1)) := by
    dsimp [term]; push_cast; field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have finite' := Summable.of_nonneg_of_le (fun n ↦ by positivity) compare (tail.mul_left 3)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp finite')

-- No finite second moment is smuggled into the derivative at one.
example : ∃ (p : PMF ℕ) (μ : ℝ), 0 < μ ∧ HasDerivWithinAt (pgf id p.toMeasure) μ (Iic 1) 1 ∧
    ¬ Summable (fun k : ℕ ↦ (k : ℝ) * (k - 1 : ℕ) * (p k).toReal) := by
  obtain ⟨⟨μ, p⟩, ⟨_, pos, mean, eq⟩, _⟩ :=
    (excessDegree_inverse heavy (1 / 2) (by constructor <;> norm_num)).2.1
  refine ⟨p, μ, pos, (excessDegree_generating_function p μ pos mean).2.2.2.1, ?_⟩
  rintro ⟨s, hs⟩
  have target := excessDegree_mean_iff_factorialMoment p μ pos mean (s / μ)
  rw [eq, show μ * (s / μ) = s by field_simp] at target
  exact infinite_mean (target.mpr hs).summable

-- An infinite-support fixed point: the rate-one Poisson coefficients satisfy the shifted
-- recurrence. Its generating function therefore agrees with its own derivative on [0,1].
example : let p := (ProbabilityTheory.poissonMeasure 1).toPMF
    ∃ (m : HasSum (fun n : ℕ ↦ n * (p n).toReal) 1),
      excessDegreeLaw p 1 zero_lt_one m = p ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (pgf id p.toMeasure) (pgf id p.toMeasure x) (Icc 0 1) x := by
  intro p
  have coeff (n : ℕ) : (p n).toReal = Real.exp (-1) / n.factorial := by
    dsimp only [p]; rw [Measure.toPMF_apply]
    simpa only [Measure.real_def, NNReal.coe_one, one_pow, mul_one] using
      ProbabilityTheory.poissonMeasure_real_singleton (1 : NNReal) n
  have prob : HasSum (fun n : ℕ ↦ Real.exp (-1) / n.factorial) 1 := by
    simpa using ProbabilityTheory.hasSum_one_poissonMeasure (1 : NNReal)
  have tail : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (p (n + 1)).toReal) 1 := by
    refine prob.congr_fun (fun n ↦ ?_)
    rw [coeff, Nat.factorial_succ]; push_cast; field_simp
  have m : HasSum (fun n : ℕ ↦ n * (p n).toReal) 1 := by
    simpa using (hasSum_nat_add_iff (f := fun n : ℕ ↦ n * (p n).toReal) 1).mp tail
  have fixed := (excessDegree_eq_self_iff_poisson p (1 : NNReal) (by norm_num) m).mpr rfl
  refine ⟨m, fixed, fun x hx ↦ ?_⟩
  have h := (excessDegree_generating_function p 1 zero_lt_one m).2.2.2.2.1 x hx
  simpa only [show excessDegreeLaw p 1 zero_lt_one m = p from fixed, one_mul] using h

end ExcessDegreeTest

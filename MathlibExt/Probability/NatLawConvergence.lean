/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence of laws on the nonnegative integers

For laws `pₙ` and `q` on `ℕ`, with distribution functions `Fₙ(k) = ∑_{j ≤ k} pₙ(j)` and
`G(k) = ∑_{j ≤ k} q(j)`, the following are equivalent:

* `Fₙ(k) → G(k)` for each `k`;
* `pₙ(k) → q(k)` for each `k`;
* `d_TV(pₙ, q) → 0`, where `d_TV(pₙ, q) = (1/2) ∑ₖ |pₙ(k) - q(k)|`.

Under these criteria the distribution functions and the mass functions converge uniformly in `k`.
Masses are taken as real numbers.

## Main definitions

* `NatLawConvergence.mass`, `NatLawConvergence.cdf`: the real mass and distribution function of a
  law on `ℕ`.
* `NatLawConvergence.dTV`: half the `ℓ¹` distance between the mass functions.

## Main results

* `NatLawConvergence.tendsto_cdf_mass_dTV_tfae`: the equivalence of the three criteria, and the
  uniform convergence in `k` of the distribution functions and of the mass functions under them.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5)–(7), pp.
  621–622; Notes IX.2 and IX.4, p. 623)][flajolet2009analytic]
-/

@[expose] public section

open Filter Topology Finset

namespace MathlibExt.Probability.NatLawConvergence

/-- The mass `p k`, as a real number, that a law `p` on `ℕ` gives to `k`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5)–(7),
pp. 621–622)][flajolet2009analytic]. -/
noncomputable def mass (p : PMF ℕ) (k : ℕ) : ℝ := (p k).toReal

/-- The distribution function of a law `p` on `ℕ` at `k`: the real number `∑_{j ≤ k} p j`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5)–(7),
pp. 621–622)][flajolet2009analytic]. -/
noncomputable def cdf (p : PMF ℕ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), mass p j

/-- The distance `(1/2) ∑ₖ |mass p k - mass q k|` between two laws `p` and `q` on `ℕ`: half the
`ℓ¹` distance between their real mass functions.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5)–(7),
pp. 621–622)][flajolet2009analytic]. -/
noncomputable def dTV (p q : PMF ℕ) : ℝ := (1 / 2) * ∑' k, |mass p k - mass q k|

private lemma mass_nonneg (p : PMF ℕ) (k : ℕ) : 0 ≤ mass p k := ENNReal.toReal_nonneg

private lemma hasSum_mass (p : PMF ℕ) : HasSum (mass p) 1 := by
  have hs : Summable (mass p) := ENNReal.summable_toReal p.tsum_coe_ne_top
  have h1 : ∑' k, mass p k = 1 := by
    simp only [mass]
    rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  exact h1 ▸ hs.hasSum

private lemma summable_abs_sub_mass (p q : PMF ℕ) : Summable fun k => |mass p k - mass q k| :=
  ((hasSum_mass p).summable.sub (hasSum_mass q).summable).abs

/-- A coordinate of the difference of two masses is at most twice the distance. -/
private lemma abs_mass_sub_le (p q : PMF ℕ) (k : ℕ) : |mass p k - mass q k| ≤ 2 * dTV p q := by
  have h := (summable_abs_sub_mass p q).le_tsum k fun _ _ => abs_nonneg _
  unfold dTV
  linarith

/-- A coordinate of the difference of two distribution functions is at most twice the
distance. -/
private lemma abs_cdf_sub_le (p q : PMF ℕ) (k : ℕ) : |cdf p k - cdf q k| ≤ 2 * dTV p q := by
  have h1 : |cdf p k - cdf q k| ≤ ∑ j ∈ range (k + 1), |mass p j - mass q j| := by
    simpa [cdf, ← Finset.sum_sub_distrib] using
      Finset.abs_sum_le_sum_abs (fun j => mass p j - mass q j) (range (k + 1))
  have h2 : ∑ j ∈ range (k + 1), |mass p j - mass q j| ≤ ∑' j, |mass p j - mass q j| :=
    (summable_abs_sub_mass p q).sum_le_tsum _ fun _ _ => abs_nonneg _
  unfold dTV
  linarith

/-- For laws on `ℕ` the distance is the total mass of the positive part of `q - p`. -/
private lemma dTV_eq_tsum_max (p q : PMF ℕ) : dTV p q = ∑' k, max (mass q k - mass p k) 0 := by
  have hm : Summable fun k => max (mass q k - mass p k) 0 :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun k => max_le (by linarith [mass_nonneg p k]) (mass_nonneg q k))
      (hasSum_mass q).summable
  have hd : Summable fun k => mass q k - mass p k :=
    (hasSum_mass q).summable.sub (hasSum_mass p).summable
  have h0 : ∑' k, (mass q k - mass p k) = 0 := by
    rw [(hasSum_mass q).summable.tsum_sub (hasSum_mass p).summable, (hasSum_mass q).tsum_eq,
      (hasSum_mass p).tsum_eq]
    norm_num
  have habs : ∀ k, |mass p k - mass q k| =
      2 * max (mass q k - mass p k) 0 - (mass q k - mass p k) := by
    intro k
    rcases le_total (mass p k) (mass q k) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  unfold dTV
  simp_rw [habs]
  rw [(hm.mul_left 2).tsum_sub hd, tsum_mul_left, h0]
  ring

/-- Pointwise convergence of the masses gives convergence of the half `ℓ¹` distance
(a discrete form of Scheffé's lemma). -/
private lemma tendsto_dTV_of_tendsto_mass {p : ℕ → PMF ℕ} {q : PMF ℕ}
    (h : ∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k))) :
    Tendsto (fun n => dTV (p n) q) atTop (𝓝 0) := by
  simp_rw [dTV_eq_tsum_max]
  -- the positive parts `(q k - p n k)⁺` are dominated by `q k` and tend to `0`
  have hlim : ∀ k, Tendsto (fun n => max (mass q k - mass (p n) k) 0) atTop (𝓝 0) := by
    intro k
    have := ((tendsto_const_nhds (x := mass q k)).sub (h k)).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this
  have hbound : ∀ᶠ n in (atTop : Filter ℕ), ∀ k, ‖max (mass q k - mass (p n) k) 0‖ ≤ mass q k := by
    refine Eventually.of_forall fun n k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [mass_nonneg (p n) k]) (mass_nonneg q k)
  have := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℕ))
    (f := fun n k => max (mass q k - mass (p n) k) 0) (g := fun _ => (0 : ℝ))
    (bound := mass q) (hasSum_mass q).summable hlim hbound
  simpa using this

/-- The three criteria are equivalent. -/
private theorem tfae_cdf_mass_dTV (p : ℕ → PMF ℕ) (q : PMF ℕ) :
    List.TFAE
      [∀ k, Tendsto (fun n => cdf (p n) k) atTop (𝓝 (cdf q k)),
       ∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k)),
       Tendsto (fun n => dTV (p n) q) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := by
    intro h k
    cases k with
    | zero => simpa [cdf] using h 0
    | succ k =>
      have h1 := (h (k + 1)).sub (h k)
      have e : ∀ r : PMF ℕ, mass r (k + 1) = cdf r (k + 1) - cdf r k := by
        intro r
        simp [cdf, Finset.sum_range_succ]
      simpa [e] using h1
  tfae_have 2 → 1 := fun h k => tendsto_finsetSum _ fun j _ => h j
  tfae_have 2 → 3 := tendsto_dTV_of_tendsto_mass
  tfae_have 3 → 2 := by
    intro h k
    have h2 : Tendsto (fun n => 2 * dTV (p n) q) atTop (𝓝 0) := by simpa using h.const_mul 2
    have h3 : Tendsto (fun n => mass (p n) k - mass q k) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using abs_mass_sub_le (p n) q k) h2
    exact tendsto_sub_nhds_zero_iff.mp h3
  tfae_finish

private theorem tendstoUniformly_cdf_of_tendsto_dTV {p : ℕ → PMF ℕ} {q : PMF ℕ}
    (h : Tendsto (fun n => dTV (p n) q) atTop (𝓝 0)) :
    TendstoUniformly (fun n k => cdf (p n) k) (cdf q) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2 : Tendsto (fun n => 2 * dTV (p n) q) atTop (𝓝 0) := by simpa using h.const_mul 2
  filter_upwards [(tendsto_order.1 h2).2 ε hε] with n hn k
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_cdf_sub_le (p n) q k) hn

private theorem tendstoUniformly_mass_of_tendsto_dTV {p : ℕ → PMF ℕ} {q : PMF ℕ}
    (h : Tendsto (fun n => dTV (p n) q) atTop (𝓝 0)) :
    TendstoUniformly (fun n k => mass (p n) k) (mass q) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2 : Tendsto (fun n => 2 * dTV (p n) q) atTop (𝓝 0) := by simpa using h.const_mul 2
  filter_upwards [(tendsto_order.1 h2).2 ε hε] with n hn k
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_mass_sub_le (p n) q k) hn

/-- **Convergence of laws on the nonnegative integers.** Let `p n` (`n ∈ ℕ`) and `q` be laws on
`ℕ` (probability mass functions), with real masses `mass (p n) k`, `mass q k` and distribution
functions `cdf (p n) k = ∑_{j ≤ k} mass (p n) j`, `cdf q k = ∑_{j ≤ k} mass q j`; let
`dTV (p n) q = (1/2) ∑ₖ |mass (p n) k - mass q k|`. Then the following three statements are
equivalent: `cdf (p n) k → cdf q k` for every `k`; `mass (p n) k → mass q k` for every `k`;
`dTV (p n) q → 0`. Moreover, when they hold, `cdf (p n) k → cdf q k` and
`mass (p n) k → mass q k` hold uniformly in the integer `k`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5)–(7),
pp. 621–622; Notes IX.2 and IX.4, p. 623)][flajolet2009analytic]. -/
theorem tendsto_cdf_mass_dTV_tfae (p : ℕ → PMF ℕ) (q : PMF ℕ) :
    List.TFAE
      [∀ k, Tendsto (fun n => cdf (p n) k) atTop (𝓝 (cdf q k)),
       ∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k)),
       Tendsto (fun n => dTV (p n) q) atTop (𝓝 0)] ∧
    ((∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k))) →
      TendstoUniformly (fun n k => cdf (p n) k) (cdf q) atTop ∧
      TendstoUniformly (fun n k => mass (p n) k) (mass q) atTop) := by
  refine ⟨tfae_cdf_mass_dTV p q, fun h => ?_⟩
  have hd := tendsto_dTV_of_tendsto_mass h
  exact ⟨tendstoUniformly_cdf_of_tendsto_dTV hd, tendstoUniformly_mass_of_tendsto_dTV hd⟩

end MathlibExt.Probability.NatLawConvergence

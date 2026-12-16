/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Regulatory.GPSMStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The GEM M-step with a k-mer positional prior

GEM (Guo, Mahony and Gifford 2012) predicts protein-DNA binding events from ChIP-Seq reads with the
GPS mixture over candidate events `m`, and biases the events towards motif positions with the
negative Dirichlet prior `p(π) ∝ ∏ m, π m ^ (-αs + α m)` on the mixing probabilities. Here
`αs > 0` is a uniform sparseness parameter, and `α m = αs * μ * C m / max C`, with `0 ≤ μ < 1`, is
proportional to the positional prior count `C m`: the number of bound sequences that hold an
enriched k-mer whose expected binding offset falls at `m`. This keeps `0 ≤ α m < αs`. With `N m`
the effective number of reads that the E-step assigns to event `m`, the M-step update is
`π m = max (N m - αs + α m) 0 / ∑ m', max (N m' - αs + α m') 0`, and the events with `π m = 0` are
removed from the model.

This update is the GPS M-step `GPS.mStep` with sparseness `αs` at the counts `N m + α m`, and the
truncated objective `∑ m, max (N m - αs + α m) 0 * log (π m)` is `GPS.truncatedQ` at those counts.
When `αs - α m < N m` for some `m`, `mStep_add_spec` shows that the update is a probability vector,
that every other probability vector positive on the surviving events gives the truncated objective
a strictly smaller value, and that the update removes exactly the events with `N m ≤ αs - α m`.
The probability vectors left out are those at which the objective is `-∞` under the conventions
`log 0 = -∞` and `0 * log 0 = 0` (Lean's `Real.log 0 = 0` is why the hypothesis leaves them out), so
the update is the unique maximizer of the truncated objective over the simplex. As for GPS, the
untruncated objective `∑ m, (N m - αs + α m) * log (π m)` is unbounded above on the positive
probability vectors once there are two events and some `N m < αs - α m`. None of this needs a
condition on `αs`, `α` or `N`.

## Main results

* `mStep_add_spec`: the GEM M-step with a k-mer positional prior.

## References

* Y. Guo, S. Mahony and D. K. Gifford, *High resolution genome wide binding event finding and motif
  discovery reveals transcription factor spatial binding constraints*, PLoS Comput. Biol. 8 (2012),
  e1002638, Methods, sections "Positional prior generation" and "Binding event prediction with a
  positional prior".
-/

public section

namespace Cslib.Bioinformatics.Regulatory.GEM

open Real Finset
open Cslib.Bioinformatics.Regulatory.GPS

/-- One term of Gibbs' inequality, strictly: for `w ≥ 0`, `W > 0` and `π ≥ 0` with `π > 0` when
`w > 0`, `w * log π < w * log (w / W) + W * (π - w / W)` unless `π = w / W`. -/
private theorem mul_log_lt {w W π : ℝ} (hw : 0 ≤ w) (hW : 0 < W) (hπ : 0 ≤ π)
    (hpos : 0 < w → 0 < π) (hne : π ≠ w / W) :
    w * log π < w * log (w / W) + W * (π - w / W) := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [zero_div] at hne
    simpa using mul_pos hW (lt_of_le_of_ne hπ (Ne.symm hne))
  · have hπ' := hpos hw
    have hq : 0 < w / W := div_pos hw hW
    have hlog := log_lt_sub_one_of_pos (div_pos hπ' hq)
      fun h => hne ((div_eq_one_iff_eq hq.ne').1 h)
    rw [log_div hπ'.ne' hq.ne'] at hlog
    have key : w * (π / (w / W) - 1) = W * (π - w / W) := by
      field_simp
    linarith [mul_lt_mul_of_pos_left hlog hw]

/-- **GEM M-step with a k-mer positional prior** (Guo, Mahony and Gifford 2012, Methods,
"Binding event prediction with a positional prior"). Let $\iota$ be a finite set of candidate
binding events, and let $N_m$, $\alpha_s$ and $\alpha_m$ ($m \in \iota$) be real numbers with
$N_m > \alpha_s - \alpha_m$ for at least one $m$. Write $w_m = \max(N_m - \alpha_s + \alpha_m, 0)$
and

$$
\hat\pi_m = \frac{\max(N_m - \alpha_s + \alpha_m, 0)}
  {\sum_{m'} \max(N_{m'} - \alpha_s + \alpha_{m'}, 0)},
$$

the GPS M-step `mStep` with sparseness $\alpha_s$ at the counts $N_m + \alpha_m$. Then:

* $\hat\pi$ is a probability vector: $\hat\pi_m \ge 0$ for every $m$ and
  $\sum_m \hat\pi_m = 1$;
* every probability vector $\pi \ne \hat\pi$ with $\pi_m > 0$ whenever
  $N_m > \alpha_s - \alpha_m$ gives the truncated objective $\sum_m w_m \log \pi_m$ (GPS's
  `truncatedQ` at the counts $N_m + \alpha_m$) a strictly smaller value than $\hat\pi$ does;
* $\hat\pi_m = 0$ exactly when $N_m \le \alpha_s - \alpha_m$: these are the events that GEM
  removes from the model.

So $\hat\pi$ is the unique maximizer of the truncated objective among the probability vectors that
are positive wherever $N_m > \alpha_s - \alpha_m$. These are the points of the simplex at which the
objective is finite under the conventions $\log 0 = -\infty$ and $0 \log 0 = 0$, so $\hat\pi$ is its
unique maximizer over the simplex. In GEM, $N_m = \sum_n \gamma(z_n = m)$ is the effective number of
reads that the E-step assigns to event $m$, $\alpha_s > 0$, and $0 \le \alpha_m < \alpha_s$ is
proportional to the positional prior count of $m$; the statement needs none of these conditions. -/
theorem mStep_add_spec {ι : Type*} [Fintype ι] {αs : ℝ} {α N : ι → ℝ}
    (h : ∃ m, αs - α m < N m) :
    ((∀ m, 0 ≤ mStep αs (N + α) m) ∧ ∑ m, mStep αs (N + α) m = 1) ∧
      (∀ π : ι → ℝ, (∀ m, 0 ≤ π m) → ∑ m, π m = 1 → (∀ m, αs - α m < N m → 0 < π m) →
        π ≠ mStep αs (N + α) →
          truncatedQ αs (N + α) π < truncatedQ αs (N + α) (mStep αs (N + α))) ∧
      ∀ m, mStep αs (N + α) m = 0 ↔ N m ≤ αs - α m := by
  obtain ⟨m₀, hm₀⟩ := h
  have h₀ : αs < (N + α) m₀ := by
    rw [Pi.add_apply]
    linarith
  refine ⟨⟨fun j => div_nonneg (survivorWeight_nonneg αs (N + α) j)
    (sum_nonneg fun k _ => survivorWeight_nonneg αs (N + α) k), sum_mStep h₀⟩, ?_, fun m => ?_⟩
  · intro π hπ0 hπ1 hπpos hne
    obtain ⟨m₁, hm₁⟩ : ∃ m, π m ≠ mStep αs (N + α) m := by
      by_contra! hcon
      exact hne (funext hcon)
    have hW := sum_survivorWeight_pos h₀
    have hpos (m : ι) (hm : 0 < survivorWeight αs (N + α) m) : 0 < π m := by
      refine hπpos m ?_
      have := (lt_max_iff.1 hm).resolve_right (lt_irrefl 0)
      rw [Pi.add_apply] at this
      linarith
    have hle (m : ι) : survivorWeight αs (N + α) m * log (π m) ≤
        survivorWeight αs (N + α) m * log (mStep αs (N + α) m) +
          (∑ k, survivorWeight αs (N + α) k) * (π m - mStep αs (N + α) m) := by
      rcases eq_or_ne (π m) (mStep αs (N + α) m) with heq | hne
      · rw [heq, sub_self, mul_zero, add_zero]
      · exact (mul_log_lt (survivorWeight_nonneg _ _ _) hW (hπ0 m) (hpos m) hne).le
    have hlt := sum_lt_sum (fun m _ => hle m)
      ⟨m₁, mem_univ _, mul_log_lt (survivorWeight_nonneg _ _ _) hW (hπ0 m₁) (hpos m₁) hm₁⟩
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hπ1, sum_mStep h₀, sub_self, mul_zero,
      add_zero] at hlt
    exact hlt
  · rw [mStep_eq_zero_iff h₀, Pi.add_apply, le_sub_iff_add_le]

end Cslib.Bioinformatics.Regulatory.GEM

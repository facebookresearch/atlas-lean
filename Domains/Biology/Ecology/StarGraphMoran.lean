/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BdDbMoran
public import Domains.Biology.Ecology.BirthDeathMoran
public import Domains.Biology.Ecology.TwoColoredMoran
public import Domains.Biology.PopulationGenetics.Moran
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixation probability of the birth-death Moran process on the star graph

Each vertex of a finite simple graph holds a mutant, of fitness `r`, or a resident, of fitness
`1`. In each step of the birth-death Moran process (`BirthDeathMoran.transitionMatrix`) an
individual is chosen to reproduce with probability proportional to its fitness, and its offspring
replaces a uniformly random neighbour. `BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`
is the average over the vertices `v` of the limit of the probability that a single mutant placed
at `v` has taken over the graph `G` within `n` steps; for `r > 0` it is the fixation probability
`ρ(r, G)` of a single mutant placed at a uniformly random vertex. The star `S_N`
(`SimpleGraph.starGraph c`) joins its centre `c` to each of its other `N - 1` vertices, the
leaves; the clique `K_N` is the complete graph `⊤`.

## Main results

* `fixationProb_starGraph`: **the star and the clique** (Pavlogiannis, Tkadlec, Chatterjee and
  Nowak 2017). For `r > 0` and `N ≥ 1` vertices, `ρ(r, K_N) = moranFixation r N 1`, the fixation
  probability of the well-mixed Moran process; for `r ≠ 1`, with
  `h_c = (r (N - 1) + 1) / (r (N - 1) + r ^ 2)` and `h_l = (N - 1 + r) / (r ^ 2 (N - 1) + r)`, a
  mutant placed on a leaf fixes with probability `(h_l - 1) / (h_c h_l ^ (N - 1) - 1)` and one
  placed on the centre with probability `(h_c - 1) / (h_c h_l ^ (N - 1) - 1)`, so that `ρ(r, S_N)`
  is `(N - 1) / N` times the first plus `1 / N` times the second;
  `ρ(1, S_N) = ρ(1, K_N) = 1 / N`, the limits of the two formulas as `r → 1`; for fixed `r > 1`,
  `ρ(r, S_N) / ((1 - r⁻²) / (1 - r^{-2N})) → 1`, `ρ(r, S_N) → 1 - r⁻²` and `ρ(r, K_N) → 1 - r⁻¹`
  as `N → ∞`, while for `0 < r < 1` the ratio does not tend to `1`; and `S_2 = K_2`, while
  `ρ(2, S_3) = 7 / 12 > 4 / 7 = ρ(2, K_3)`.

## Implementation notes

`hCentre r N`, `hLeaf r N` and `starFormula r N` (the right-hand side of the star formula) are
undocumented parts of the statement.

The star is properly two-colored, with its centre green, of degree `N - 1`, and its leaves red, of
degree `1`. For mutant fitness `r` and resident fitness `1` on both colors, the constants `ζ_G`
and `ζ_R` of `TwoColoredMoran` are `h_c` and `h_l` (`zetaGreen_eq_hCentre`, `zetaRed_eq_hLeaf`),
so for `r > 0` and `r ≠ 1`, `TwoColoredMoran.fixationProbFrom_eq_prod` gives the fixation
probability `(1 - ζ_x) / (1 - h_c h_l ^ (N - 1))` from a single mutant at `x`: the candidate
`S ↦ (1 - ∏_{x ∈ S} ζ_x) / (1 - ∏_x ζ_x)`, a function of the type of the centre and the number of
mutant leaves, solves the first-step equations of the process on the mutant sets, and
`BirthDeathMoran.fixationProbFrom_eq_of_harmonic` identifies it with the fixation probability.
`TwoColoredMoran.fixationProb_eq_fixationFormula` gives `ρ(r, S_N)`, as the star formula is
`TwoColoredMoran.fixationFormula` for the star (`starFormula_eq_fixationFormula`), and
`TwoColoredMoran.fixationProb_eq_inv_card` gives the neutral case. For `r > 0` and `N ≥ 1`,
`(h_c - 1) (N - 1) / r = h_c (h_l - 1)`, so `h_c h_l ^ (N - 1) - 1 = (h_c - 1) D` with
`D = 1 + (N - 1) / r · ∑_{k < N - 1} h_l ^ k > 0`. For `r ≠ 1` also `h_c ≠ 1`, so the denominator
of the star formula does not vanish and its two quotients are `(N - 1) r h_l / D` and `1 / D`,
which are continuous at `r = 1`; this gives the limit of the star formula as `r → 1`.

On a graph without isolated vertices the birth-death process is Bd updating on the graph's unit
weights (`transitionMatrix_eq_bdMatrix`); on a connected regular graph of positive degree,
`BdDbMoran.fixationProbFrom_bd_db_of_isSymm_of_regular` then gives the fixation probability
`moranFixation r N n` from every set of `n` mutants, for `r > 0`
(`fixationProbFrom_eq_moranFixation`), and the clique on `N ≥ 2` vertices is regular of degree
`N - 1`.

For the limits as `N → ∞`, the star and the clique are taken on `Fin (N + 1)`; write `h_c` and
`h_l` for the constants `hCentre r (N + 1)` and `hLeaf r (N + 1)` of the star with `N` leaves. For
`r > 0`, `h_l → r⁻²` and `h_c → 1`; for `r > 1` and `N ≥ 1`, `0 ≤ h_c h_l ^ N ≤ r⁻¹ ^ N`. For
`0 < r < 1` and `N ≥ 1`, `1 < h_c` and `1 ≤ h_l ≤ r⁻²`, and the ratio is at least
`N / (N + 1) · (h_l - 1) / (r⁻² - 1) · (r⁻² - r ^ (2 N)) / h_c`, which tends to `r⁻² > 1`.

Supporting public results: `transitionMatrix_eq_bdMatrix`, `fixationProbFrom_eq_moranFixation`,
`fixationProb_top` (the clique), `zetaGreen_eq_hCentre`, `zetaRed_eq_hLeaf`,
`starFormula_eq_fixationFormula`, and `fixationProbFrom_starGraph` and
`fixationProb_starGraph_eq_starFormula` (the star, for `r > 0` and `r ≠ 1`).

## References

* A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, *Amplification on undirected
  population structures: Comets beat stars*, Sci. Rep. 7 (2017) 82, sections "The Generalized
  Moran Process" and "The Clique and Star graphs", <https://doi.org/10.1038/s41598-017-00107-w>.
* K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, *The Moran process on 2-chromatic graphs*,
  PLoS Comput. Biol. 16 (2020) e1008402, Theorem 1 and Example 1, Eq. (25),
  <https://doi.org/10.1371/journal.pcbi.1008402>.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.StarGraphMoran

open BirthDeathMoran (fixationProb fixationProbFrom transitionMatrix)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation moranFixation_self)
open SimpleGraph (starGraph)

/-! ### The constants of the star formula -/

-- `h_c = (r (N - 1) + 1) / (r (N - 1) + r ^ 2)`, with Lean's convention `x / 0 = 0`; for `r > 0`
-- and `N ≥ 1` the denominator is positive.
noncomputable def hCentre (r : ℝ) (N : ℕ) : ℝ :=
  (r * (N - 1) + 1) / (r * (N - 1) + r ^ 2)

-- `h_l = (N - 1 + r) / (r ^ 2 (N - 1) + r)`, with Lean's convention `x / 0 = 0`; for `r > 0` and
-- `N ≥ 1` the denominator is positive.
noncomputable def hLeaf (r : ℝ) (N : ℕ) : ℝ :=
  (N - 1 + r) / (r ^ 2 * (N - 1) + r)

-- The right-hand side
-- `(N - 1) / N · (h_l - 1) / (h_c h_l ^ (N - 1) - 1) + 1 / N · (h_c - 1) / (h_c h_l ^ (N - 1) - 1)`
-- of the star formula, with Lean's convention `x / 0 = 0`; at `r = 1`, `h_c = h_l = 1` and both
-- quotients read `0 / 0`.
noncomputable def starFormula (r : ℝ) (N : ℕ) : ℝ :=
  (N - 1) / N * ((hLeaf r N - 1) / (hCentre r N * hLeaf r N ^ (N - 1) - 1)) +
    1 / N * ((hCentre r N - 1) / (hCentre r N * hLeaf r N ^ (N - 1) - 1))

section Constants

variable {N : ℕ} {r : ℝ}

private theorem sub_one_nonneg (hN : 1 ≤ N) : (0 : ℝ) ≤ N - 1 := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private theorem hCentre_pos (hr : 0 < r) (hN : 1 ≤ N) : 0 < hCentre r N := by
  have := sub_one_nonneg hN
  rw [hCentre]
  positivity

private theorem hLeaf_pos (hr : 0 < r) (hN : 1 ≤ N) : 0 < hLeaf r N := by
  have := sub_one_nonneg hN
  rw [hLeaf]
  positivity

private theorem hCentre_one (hN : 1 ≤ N) : hCentre 1 N = 1 := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hCentre, show (1 : ℝ) * (N - 1) + 1 = N by ring, show (1 : ℝ) * (N - 1) + 1 ^ 2 = N by ring,
    div_self this.ne']

private theorem hLeaf_one (hN : 1 ≤ N) : hLeaf 1 N = 1 := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hLeaf, show (N : ℝ) - 1 + 1 = N by ring, show (1 : ℝ) ^ 2 * (N - 1) + 1 = N by ring,
    div_self this.ne']

-- For `r > 0` and `N ≥ 1`, `(h_c - 1) (N - 1) / r = h_c (h_l - 1)` and
-- `h_l - 1 = (h_c - 1) (N - 1) r h_l`.
private theorem hCentre_sub_one_mul (hr : 0 < r) (hN : 1 ≤ N) :
    (hCentre r N - 1) * ((N - 1) / r) = hCentre r N * (hLeaf r N - 1) := by
  have := sub_one_nonneg hN
  have h1 : 0 < r * (N - 1) + r ^ 2 := by positivity
  have h2 : 0 < r ^ 2 * (N - 1) + r := by positivity
  rw [hCentre, hLeaf]
  field_simp
  ring

private theorem hLeaf_sub_one (hr : 0 < r) (hN : 1 ≤ N) :
    hLeaf r N - 1 = (hCentre r N - 1) * (N - 1) * r * hLeaf r N := by
  have := sub_one_nonneg hN
  have h1 : 0 < r * (N - 1) + r ^ 2 := by positivity
  have h2 : 0 < r ^ 2 * (N - 1) + r := by positivity
  rw [hCentre, hLeaf]
  field_simp
  ring

-- The factor `D = 1 + (N - 1) / r · ∑_{k < N - 1} h_l ^ k` of the denominator is positive for
-- `r > 0` and `N ≥ 1`.
private theorem denomFactor_pos (hr : 0 < r) (hN : 1 ≤ N) :
    0 < 1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k := by
  have := sub_one_nonneg hN
  have := hLeaf_pos hr hN
  positivity

-- For `r > 0` and `N ≥ 1`, `h_c h_l ^ (N - 1) - 1 = (h_c - 1) D`.
private theorem hCentre_mul_pow_sub_one (hr : 0 < r) (hN : 1 ≤ N) :
    hCentre r N * hLeaf r N ^ (N - 1) - 1 =
      (hCentre r N - 1) * (1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k) := by
  linear_combination (-∑ k ∈ range (N - 1), hLeaf r N ^ k) * hCentre_sub_one_mul hr hN -
    hCentre r N * geom_sum_mul (hLeaf r N) (N - 1)

private theorem hCentre_ne_one (hr : 0 < r) (hr1 : r ≠ 1) (hN : 1 ≤ N) : hCentre r N ≠ 1 := by
  have := sub_one_nonneg hN
  have h1 : 0 < r * (N - 1) + r ^ 2 := by positivity
  rw [hCentre, Ne, div_eq_one_iff_eq h1.ne']
  intro h
  exact hr1 ((pow_eq_one_iff_of_nonneg hr.le two_ne_zero).mp (by linarith))

private theorem hCentre_mul_pow_ne_one (hr : 0 < r) (hr1 : r ≠ 1) (hN : 1 ≤ N) :
    hCentre r N * hLeaf r N ^ (N - 1) ≠ 1 := by
  intro h
  have h' := hCentre_mul_pow_sub_one hr hN
  rw [h, sub_self] at h'
  rcases mul_eq_zero.mp h'.symm with h0 | h0
  · exact hCentre_ne_one hr hr1 hN (sub_eq_zero.mp h0)
  · exact (denomFactor_pos hr hN).ne' h0

-- For `N ≥ 1`, `r > 0` and `r ≠ 1`, the star formula is
-- `(N - 1) / N · (N - 1) r h_l / D + 1 / N · 1 / D`.
private theorem starFormula_eq (hN : 1 ≤ N) (hr : 0 < r) (hr1 : r ≠ 1) :
    starFormula r N = (N - 1) / N * ((N - 1) * r * hLeaf r N /
        (1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k)) +
      1 / N * (1 / (1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k)) := by
  have hc := sub_ne_zero.mpr (hCentre_ne_one hr hr1 hN)
  rw [starFormula, hCentre_mul_pow_sub_one hr hN, hLeaf_sub_one hr hN]
  congr 2
  · rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hc, mul_assoc]
  · rw [div_mul_cancel_left₀ hc, one_div]

-- For `N ≥ 1`, the star formula tends to `1 / N` as `r → 1`.
private theorem tendsto_starFormula (hN : 1 ≤ N) :
    Tendsto (fun r : ℝ => starFormula r N) (𝓝[≠] 1) (𝓝 (1 / N)) := by
  set G : ℝ → ℝ := fun r => (N - 1) / N * ((N - 1) * r * hLeaf r N /
      (1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k)) +
    1 / N * (1 / (1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlc : ContinuousAt (fun r : ℝ => hLeaf r N) 1 := by
    unfold hLeaf
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
    linarith
  have hDc : ContinuousAt
      (fun r : ℝ => 1 + (N - 1) / r * ∑ k ∈ range (N - 1), hLeaf r N ^ k) 1 :=
    continuousAt_const.add ((continuousAt_const.div continuousAt_id one_ne_zero).mul
      (tendsto_finsetSum _ fun k _ => hlc.pow k))
  have hD1 : (1 : ℝ) + (N - 1) / 1 * ∑ k ∈ range (N - 1), hLeaf 1 N ^ k = 1 + (N - 1) ^ 2 := by
    simp [hLeaf_one hN, Nat.cast_sub hN]
    ring
  have hD1pos : (0 : ℝ) < 1 + (N - 1) ^ 2 := by positivity
  have hcont : ContinuousAt G 1 := by
    refine ContinuousAt.add (continuousAt_const.mul (ContinuousAt.div ?_ hDc ?_))
      (continuousAt_const.mul (continuousAt_const.div hDc ?_))
    · exact (continuousAt_const.mul continuousAt_id).mul hlc
    · rw [hD1]; exact hD1pos.ne'
    · rw [hD1]; exact hD1pos.ne'
  have hG1 : G 1 = 1 / N := by
    change (N - 1) / N * ((N - 1) * 1 * hLeaf 1 N /
        (1 + (N - 1) / 1 * ∑ k ∈ range (N - 1), hLeaf 1 N ^ k)) +
      1 / N * (1 / (1 + (N - 1) / 1 * ∑ k ∈ range (N - 1), hLeaf 1 N ^ k)) = 1 / N
    rw [hD1, hLeaf_one hN]
    field_simp
    ring
  rw [← hG1]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with r hr1 hr
  exact (starFormula_eq hN hr hr1).symm

-- For `N ≥ 1`, the clique formula tends to `1 / N` as `r → 1`.
private theorem tendsto_cliqueFormula (hN : N ≠ 0) :
    Tendsto (fun r : ℝ => (1 - r⁻¹) / (1 - r⁻¹ ^ N)) (𝓝[≠] 1) (𝓝 (1 / N)) := by
  have heq (r : ℝ) (hr : r ≠ 1) :
      (1 - r⁻¹) / (1 - r⁻¹ ^ N) = 1 / ∑ k ∈ range N, r⁻¹ ^ k := by
    have hx : 1 - r⁻¹ ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
      exact hr
    rw [show 1 - r⁻¹ ^ N = (1 - r⁻¹) * ∑ k ∈ range N, r⁻¹ ^ k by
      linear_combination geom_sum_mul r⁻¹ N, div_mul_cancel_left₀ hx, one_div]
  have hcont : ContinuousAt (fun r : ℝ => 1 / ∑ k ∈ range N, r⁻¹ ^ k) 1 :=
    continuousAt_const.div (tendsto_finsetSum _ fun k _ => (continuousAt_inv₀ one_ne_zero).pow k)
      (by simp [hN])
  have h1 : (fun r : ℝ => 1 / ∑ k ∈ range N, r⁻¹ ^ k) 1 = 1 / N := by simp
  rw [← h1]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (heq r hr).symm

end Constants

/-! ### Stars with many leaves -/

section Large

variable {r : ℝ}

private theorem hLeaf_succ (r : ℝ) (N : ℕ) : hLeaf r (N + 1) = (N + r) / (r ^ 2 * N + r) := by
  rw [hLeaf]
  push_cast
  ring_nf

private theorem hCentre_succ (r : ℝ) (N : ℕ) :
    hCentre r (N + 1) = (r * N + 1) / (r * N + r ^ 2) := by
  rw [hCentre]
  push_cast
  ring_nf

private theorem starFormula_succ (r : ℝ) (N : ℕ) :
    starFormula r (N + 1) = N / (N + 1) * ((hLeaf r (N + 1) - 1) /
        (hCentre r (N + 1) * hLeaf r (N + 1) ^ N - 1)) +
      1 / (N + 1) * ((hCentre r (N + 1) - 1) /
        (hCentre r (N + 1) * hLeaf r (N + 1) ^ N - 1)) := by
  rw [starFormula, Nat.add_sub_cancel]
  push_cast
  ring_nf

private theorem tendsto_hLeaf (hr : 0 < r) :
    Tendsto (fun N : ℕ => hLeaf r (N + 1)) atTop (𝓝 (r⁻¹ ^ 2)) := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun N : ℕ => (1 + r * (1 / (N : ℝ))) / (r ^ 2 + r * (1 / (N : ℝ))))
      atTop (𝓝 ((1 + r * 0) / (r ^ 2 + r * 0))) :=
    (tendsto_const_nhds.add (h0.const_mul r)).div (tendsto_const_nhds.add (h0.const_mul r))
      (by simp [hr.ne'])
  rw [show (1 + r * 0) / (r ^ 2 + r * 0) = r⁻¹ ^ 2 by simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hLeaf_succ]
  field_simp

private theorem tendsto_hCentre (hr : 0 < r) :
    Tendsto (fun N : ℕ => hCentre r (N + 1)) atTop (𝓝 1) := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun N : ℕ => (r + 1 / (N : ℝ)) / (r + r ^ 2 * (1 / (N : ℝ)))) atTop
      (𝓝 ((r + 0) / (r + r ^ 2 * 0))) :=
    (tendsto_const_nhds.add h0).div (tendsto_const_nhds.add (h0.const_mul _)) (by simp [hr.ne'])
  rw [show (r + 0) / (r + r ^ 2 * 0) = 1 by simp [hr.ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hCentre_succ]
  field_simp

-- For `r > 1`, `h_c h_l ^ N → 0` on the stars with `N` leaves, as `0 ≤ h_c h_l ^ N ≤ r⁻¹ ^ N` for
-- `N ≥ 1`.
private theorem tendsto_hCentre_mul_pow (hr : 1 < r) :
    Tendsto (fun N : ℕ => hCentre r (N + 1) * hLeaf r (N + 1) ^ N) atTop (𝓝 0) := by
  have hr0 : 0 < r := one_pos.trans hr
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr))
  · exact mul_nonneg (hCentre_pos hr0 (by omega)).le (pow_nonneg (hLeaf_pos hr0 (by omega)).le _)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hc1 : hCentre r (N + 1) ≤ 1 := by
      rw [hCentre_succ, div_le_one (by positivity)]
      nlinarith
    have hl : hLeaf r (N + 1) ≤ r⁻¹ := by
      rw [hLeaf_succ, div_le_iff₀ (by positivity), ← sub_nonneg]
      have : r⁻¹ * (r ^ 2 * N + r) - (N + r) = (r - 1) * (N - 1) := by
        field_simp
        ring
      rw [this]
      exact mul_nonneg (by linarith) (by linarith)
    calc hCentre r (N + 1) * hLeaf r (N + 1) ^ N ≤ 1 * r⁻¹ ^ N :=
          mul_le_mul hc1 (pow_le_pow_left₀ (hLeaf_pos hr0 (by omega)).le hl N)
            (pow_nonneg (hLeaf_pos hr0 (by omega)).le _) zero_le_one
      _ = r⁻¹ ^ N := one_mul _

private theorem tendsto_starFormula_atTop (hr : 1 < r) :
    Tendsto (fun N : ℕ => starFormula r (N + 1)) atTop (𝓝 (1 - r⁻¹ ^ 2)) := by
  have hr0 : 0 < r := one_pos.trans hr
  have hP := tendsto_hCentre_mul_pow hr
  have hden : (0 : ℝ) - 1 ≠ 0 := by norm_num
  have h := ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).mul
    (((tendsto_hLeaf hr0).sub_const 1).div (hP.sub_const 1) hden)).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
      (((tendsto_hCentre hr0).sub_const 1).div (hP.sub_const 1) hden))
  rw [show (1 : ℝ) * ((r⁻¹ ^ 2 - 1) / (0 - 1)) + 0 * ((1 - 1) / (0 - 1)) = 1 - r⁻¹ ^ 2 by ring]
    at h
  refine h.congr fun N => ?_
  rw [starFormula_succ]
  rfl

private theorem tendsto_starFormula_ratio (hr : 1 < r) :
    Tendsto (fun N : ℕ => starFormula r (N + 1) / ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (N + 1)))))
      atTop (𝓝 1) := by
  have hr0 : 0 < r := one_pos.trans hr
  have hq1 : r⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr) two_ne_zero
  have hpow : Tendsto (fun N : ℕ => r⁻¹ ^ (2 * (N + 1))) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).comp
      (tendsto_add_atTop_nat 1)
  have hne : 1 - r⁻¹ ^ 2 ≠ 0 := (sub_pos.mpr hq1).ne'
  have h := (tendsto_starFormula_atTop hr).div
    ((tendsto_const_nhds (x := 1 - r⁻¹ ^ 2)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
      (by norm_num))
    (by rw [sub_zero, div_one]; exact hne)
  rwa [sub_zero, div_one, div_self hne] at h

private theorem not_tendsto_starFormula_ratio (hr0 : 0 < r) (hr : r < 1) :
    ¬ Tendsto (fun N : ℕ => starFormula r (N + 1) / ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (N + 1)))))
      atTop (𝓝 1) := by
  intro hlim
  set q : ℝ := r⁻¹ ^ 2 with hq
  have hq1 : 1 < q := one_lt_pow₀ (one_lt_inv_iff₀.mpr ⟨hr0, hr⟩) two_ne_zero
  have hq0 : 0 < q := one_pos.trans hq1
  have hqr : q * r ^ 2 = 1 := by rw [hq, inv_pow, inv_mul_cancel₀ (by positivity)]
  -- a lower bound for the ratio, which tends to `q = r⁻² > 1`
  set LB : ℕ → ℝ := fun N => N / (N + 1) * ((hLeaf r (N + 1) - 1) / (q - 1)) * (q - q⁻¹ ^ N) /
    hCentre r (N + 1)
  have hLBlim : Tendsto LB atTop (𝓝 q) := by
    have h := (((tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).mul
      (((tendsto_hLeaf hr0).sub_const 1).div_const (q - 1))).mul
      ((tendsto_const_nhds (x := q)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq1)))).div (tendsto_hCentre hr0)
      one_ne_zero
    rwa [← hq, div_self (sub_pos.mpr hq1).ne', one_mul, one_mul, sub_zero, div_one] at h
  have hle : ∀ᶠ N : ℕ in atTop, LB N ≤
      starFormula r (N + 1) / ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (N + 1)))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr two_ne_zero
    have hl1 : 1 ≤ hLeaf r (N + 1) := by
      rw [hLeaf_succ, one_le_div (by positivity)]
      nlinarith
    have hlq : hLeaf r (N + 1) ≤ q := by
      rw [hLeaf_succ, div_le_iff₀ (by positivity), ← sub_nonneg]
      have : q * (r ^ 2 * N + r) - (N + r) = r * (q - 1) := by
        linear_combination (N : ℝ) * hqr
      rw [this]
      exact mul_nonneg hr0.le (by linarith)
    have hc1 : 1 < hCentre r (N + 1) := by
      rw [hCentre_succ, one_lt_div (by positivity)]
      linarith
    set hL := hLeaf r (N + 1) with hhL
    set hC := hCentre r (N + 1) with hhC
    have hP1 : 1 < hC * hL ^ N := by
      calc (1 : ℝ) < hC := hc1
        _ = hC * 1 := (mul_one _).symm
        _ ≤ hC * hL ^ N := mul_le_mul_of_nonneg_left (one_le_pow₀ hl1) (by linarith)
    have hPq : hC * hL ^ N ≤ hC * q ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlq N) (by linarith)
    have hA0 : (0 : ℝ) ≤ N / (N + 1) := by positivity
    have hρ : N / (N + 1) * ((hL - 1) / (hC * q ^ N)) ≤ starFormula r (N + 1) := by
      rw [starFormula_succ, ← hhL, ← hhC]
      have h1 : (hL - 1) / (hC * q ^ N) ≤ (hL - 1) / (hC * hL ^ N - 1) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have h2 : 0 ≤ 1 / ((N : ℝ) + 1) * ((hC - 1) / (hC * hL ^ N - 1)) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
    have hqN : 0 < q ^ N := pow_pos hq0 N
    have hfac : 0 ≤ (q ^ (N + 1) - 1) / (q - 1) :=
      div_nonneg (by linarith [one_lt_pow₀ hq1 (by omega : N + 1 ≠ 0)]) (by linarith)
    have hratio : starFormula r (N + 1) / ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (N + 1)))) =
        starFormula r (N + 1) * ((q ^ (N + 1) - 1) / (q - 1)) := by
      rw [pow_mul, ← hq, div_div_eq_mul_div, mul_div_assoc, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hLBeq : LB N = N / (N + 1) * ((hL - 1) / (hC * q ^ N)) *
        ((q ^ (N + 1) - 1) / (q - 1)) := by
      have hq1' : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      have hC0 : hC ≠ 0 := (one_pos.trans hc1).ne'
      have hqN' : q ^ N ≠ 0 := hqN.ne'
      change N / (N + 1) * ((hL - 1) / (q - 1)) * (q - q⁻¹ ^ N) / hC = _
      rw [inv_pow]
      field_simp
      ring
    rw [hratio, hLBeq]
    exact mul_le_mul_of_nonneg_right hρ hfac
  linarith [le_of_tendsto_of_tendsto hLBlim hlim hle]

end Large

/-! ### Regular graphs and the clique -/

section Regular

variable {V : Type*} [Fintype V] [DecidableEq V]

-- On a graph without isolated vertices, the birth-death process with mutant fitness `r` and
-- resident fitness `1` is Bd updating (`BdDbMoran.bdMatrix`) on the unit weights of the edges.
theorem transitionMatrix_eq_bdMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≠ 0) (r : ℝ) :
    transitionMatrix G (fun _ => r) (fun _ => 1) = BdDbMoran.bdMatrix (G.adjMatrix ℝ) r := by
  ext S T
  simp only [transitionMatrix, BdDbMoran.bdMatrix, BdDbMoran.replacementMatrix,
    BdDbMoran.bdWeight, Matrix.of_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hrow : ∑ l, G.adjMatrix ℝ u l = G.degree u := by
    simp [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← SimpleGraph.neighborFinset_eq_filter]
  rw [hrow]
  congr 2
  simp only [BirthDeathMoran.dispersal, hdeg u, ite_false, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

-- On a connected graph that is regular of positive degree, the birth-death process with mutant
-- fitness `r > 0` and resident fitness `1` fixes from a set of `n` mutants with the probability
-- `moranFixation r N n` of the well-mixed Moran process with `N` individuals.
theorem fixationProbFrom_eq_moranFixation {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {k : ℕ} (hk : G.IsRegularOfDegree k) (hk0 : k ≠ 0) {r : ℝ} (hr : 0 < r)
    (S : Finset V) :
    fixationProbFrom G (fun _ => r) (fun _ => 1) S = moranFixation r (Fintype.card V) #S := by
  have hdeg (v : V) : G.degree v ≠ 0 := by
    rw [hk.degree_eq v]
    exact hk0
  have hW (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hrow (i : V) : ∑ j, G.adjMatrix ℝ i j = k := by
    simp [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← SimpleGraph.neighborFinset_eq_filter,
      hk.degree_eq i]
  have hrel : SimpleGraph.fromRel (fun i j => 0 < G.adjMatrix ℝ i j) = G := by
    ext x y
    simp only [SimpleGraph.fromRel_adj, SimpleGraph.adjMatrix_apply]
    constructor
    · rintro ⟨-, h | h⟩
      · split_ifs at h with hxy
        · exact hxy
        · exact absurd h (lt_irrefl 0)
      · split_ifs at h with hxy
        · exact hxy.symm
        · exact absurd h (lt_irrefl 0)
    · intro h
      exact ⟨h.ne, Or.inl (by simp [h])⟩
  rw [fixationProbFrom, transitionMatrix_eq_bdMatrix G hdeg r]
  exact ((BdDbMoran.fixationProbFrom_bd_db_of_isSymm_of_regular hW G.isSymm_adjMatrix
    (by exact_mod_cast Nat.pos_of_ne_zero hk0) hrow (by rw [hrel]; exact hG) hr hr S).2.2.2.1).2

-- The clique on a nonempty vertex set: for `r > 0`, a single mutant placed at a uniformly random
-- vertex fixes with the probability `moranFixation r N 1` of the well-mixed Moran process.
theorem fixationProb_top [Nonempty V] {r : ℝ} (hr : 0 < r) :
    fixationProb (⊤ : SimpleGraph V) (fun _ => r) (fun _ => 1) =
      moranFixation r (Fintype.card V) 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := V)
    positivity
  have hv (v : V) : fixationProbFrom (⊤ : SimpleGraph V) (fun _ => r) (fun _ => 1) {v} =
      moranFixation r (Fintype.card V) 1 := by
    rcases Nat.lt_or_ge 1 (Fintype.card V) with h1 | h1
    · rw [fixationProbFrom_eq_moranFixation SimpleGraph.connected_top
        SimpleGraph.IsRegularOfDegree.top (by omega) hr, card_singleton]
    · have hc : Fintype.card V = 1 := le_antisymm h1 Fintype.card_pos
      have hu : ({v} : Finset V) = univ :=
        (card_eq_iff_eq_univ _).mp (by rw [card_singleton, hc])
      rw [hu, BirthDeathMoran.fixationProbFrom_univ (fun _ => hr) (fun _ => one_pos), hc,
        moranFixation_self hr one_ne_zero]
  rw [fixationProb, sum_congr rfl fun v _ => hv v, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Regular

/-! ### The star -/

section Star

variable {V : Type*} [Fintype V] [DecidableEq V]

open TwoColoredMoran (NodeColor colorFitness zetaGreen zetaRed)

-- The coloring of the star with its centre green and its leaves red.
private def starColoring (c : V) : (starGraph c).Coloring NodeColor :=
  SimpleGraph.Coloring.mk (fun v => if v = c then .green else .red) (by
    intro u v huv
    rw [SimpleGraph.starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · simp [Ne.symm hne]
    · simp [hne])

omit [Fintype V] in
private theorem starColoring_apply (c v : V) :
    starColoring c v = if v = c then .green else .red := rfl

private theorem degree_of_green (c : V) :
    ∀ v, starColoring c v = .green → (starGraph c).degree v = Fintype.card V - 1 := by
  intro v hv
  obtain rfl : v = c := by
    by_contra h
    simp [starColoring_apply, h] at hv
  exact SimpleGraph.degree_starGraph_center

private theorem degree_of_red (c : V) :
    ∀ v, starColoring c v = .red → (starGraph c).degree v = 1 := by
  intro v hv
  refine SimpleGraph.degree_starGraph_of_ne_center ?_
  rintro rfl
  simp [starColoring_apply] at hv

private theorem card_green (c : V) : #{v | starColoring c v = .green} = 1 := by
  rw [card_eq_one]
  exact ⟨c, by ext v; by_cases h : v = c <;> simp [starColoring_apply, h]⟩

private theorem card_red (c : V) : #{v | starColoring c v = .red} = Fintype.card V - 1 := by
  have h := TwoColoredMoran.card_green_add_card_red (starColoring c)
  rw [card_green] at h
  omega

omit [Fintype V] in
private theorem colorFitness_const (c : V) (x : ℝ) :
    colorFitness (starColoring c) x x = fun _ => x := by
  funext v
  simp [colorFitness]

-- For mutant fitness `r` and resident fitness `1` on both colors, the constants `ζ_G` and `ζ_R` of
-- `TwoColoredMoran` for a centre of degree `N - 1` and leaves of degree `1` are `h_c` and `h_l`,
-- for `N ≥ 1`.
theorem zetaGreen_eq_hCentre {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    zetaGreen r r 1 1 (N - 1) 1 = hCentre r N := by
  rw [zetaGreen, hCentre, Nat.cast_sub hN]
  push_cast
  ring

theorem zetaRed_eq_hLeaf {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    zetaRed r r 1 1 (N - 1) 1 = hLeaf r N := by
  rw [zetaRed, hLeaf, Nat.cast_sub hN]
  push_cast
  ring

-- For `N ≥ 1`, the star formula is the right-hand side `TwoColoredMoran.fixationFormula` of the
-- formula of Kaveh, McAvoy, Chatterjee and Nowak, for one green centre of degree `N - 1`, `N - 1`
-- red leaves of degree `1`, and fitness `r` and `1` on both colors.
theorem starFormula_eq_fixationFormula {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    starFormula r N = TwoColoredMoran.fixationFormula r r 1 1 1 (N - 1) (N - 1) 1 := by
  have hNr : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  rw [TwoColoredMoran.fixationFormula, zetaGreen_eq_hCentre hN, zetaRed_eq_hLeaf hN, starFormula,
    pow_one, Nat.cast_sub hN, Nat.cast_one, show (1 : ℝ) + (N - 1) = N by ring]
  by_cases hP : hCentre r N * hLeaf r N ^ (N - 1) = 1
  · simp [hP]
  · have h1 : hCentre r N * hLeaf r N ^ (N - 1) - 1 ≠ 0 := sub_ne_zero.mpr hP
    have h2 : 1 - hCentre r N * hLeaf r N ^ (N - 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hP)
    field_simp
    ring

-- On the star with centre `c`, for `r > 0` and `r ≠ 1`, a single mutant at the centre fixes with
-- probability `(h_c - 1) / (h_c h_l ^ (N - 1) - 1)` and one on a leaf with probability
-- `(h_l - 1) / (h_c h_l ^ (N - 1) - 1)`.
theorem fixationProbFrom_starGraph (c : V) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (v : V) :
    fixationProbFrom (starGraph c) (fun _ => r) (fun _ => 1) {v} =
      ((if v = c then hCentre r (Fintype.card V) else hLeaf r (Fintype.card V)) - 1) /
        (hCentre r (Fintype.card V) * hLeaf r (Fintype.card V) ^ (Fintype.card V - 1) - 1) := by
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  have hZ : ∏ x, colorFitness (starColoring c) (zetaGreen r r 1 1 (Fintype.card V - 1) 1)
      (zetaRed r r 1 1 (Fintype.card V - 1) 1) x ≠ 1 := by
    rw [TwoColoredMoran.prod_colorFitness, card_green, card_red, pow_one, zetaGreen_eq_hCentre hN,
      zetaRed_eq_hLeaf hN]
    exact hCentre_mul_pow_ne_one hr hr1 hN
  have h := TwoColoredMoran.fixationProbFrom_eq_prod (SimpleGraph.connected_starGraph c)
    (degree_of_green c) (degree_of_red c) hr hr one_pos one_pos hZ {v}
  rw [colorFitness_const, colorFitness_const] at h
  rw [h, TwoColoredMoran.prod_colorFitness, card_green, card_red, pow_one, zetaGreen_eq_hCentre hN,
    zetaRed_eq_hLeaf hN, prod_singleton, ← neg_div_neg_eq, neg_sub, neg_sub]
  congr 2
  simp [colorFitness, starColoring_apply]

-- On the star, for `r > 0` and `r ≠ 1`, `ρ(r, S_N)` is the star formula.
theorem fixationProb_starGraph_eq_starFormula (c : V) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    fixationProb (starGraph c) (fun _ => r) (fun _ => 1) = starFormula r (Fintype.card V) := by
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  have hD : r * r ≠ 1 * 1 := by
    intro h
    exact hr1 ((pow_eq_one_iff_of_nonneg hr.le two_ne_zero).mp (by nlinarith))
  have h := TwoColoredMoran.fixationProb_eq_fixationFormula (SimpleGraph.connected_starGraph c)
    (degree_of_green c) (degree_of_red c) hr hr one_pos one_pos hD
  rw [colorFitness_const, colorFitness_const, card_green, card_red] at h
  rw [h, starFormula_eq_fixationFormula hN]

private theorem fixationProb_starGraph_one (c : V) :
    fixationProb (starGraph c) (fun _ => 1) (fun _ => 1) = 1 / Fintype.card V := by
  have h := TwoColoredMoran.fixationProb_eq_inv_card (SimpleGraph.connected_starGraph c)
    (degree_of_green c) (degree_of_red c) one_pos one_pos one_pos one_pos (by norm_num)
  rwa [colorFitness_const] at h

omit [DecidableEq V] in
private theorem starGraph_eq_top_of_card_eq_two (c : V) (h2 : Fintype.card V = 2) :
    starGraph c = ⊤ := by
  classical
  ext x y
  simp only [SimpleGraph.starGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h => h.1, fun hxy => ⟨hxy, ?_⟩⟩
  by_contra! h
  have h3 : #({x, y, c} : Finset V) = 3 := card_eq_three.mpr ⟨x, y, c, hxy, h.1, h.2, rfl⟩
  have := card_le_univ ({x, y, c} : Finset V)
  omega

end Star

/-! ### The theorem -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Birth-death Moran fixation on the star graph and on the clique** (Pavlogiannis, Tkadlec,
Chatterjee and Nowak 2017). Let `V` be a finite vertex set of `N = |V|` vertices and `c ∈ V`. The
star `S_N = starGraph c` joins its centre `c` to each of the other `N - 1` vertices, the leaves,
and the clique `K_N = ⊤` joins every two distinct vertices. Each vertex of a graph `G` holds a
mutant, of fitness `r`, or a resident, of fitness `1`; in each step of the birth-death Moran process
(`BirthDeathMoran.transitionMatrix`) an individual is chosen to reproduce with probability
proportional to its fitness, and its offspring replaces a uniformly random neighbour. Write
`ρ_v(r, G) = BirthDeathMoran.fixationProbFrom G (fun _ => r) (fun _ => 1) {v}`, the limit as
`n → ∞` of the entry `Pⁿ({v}, V)` of the powers of the transition matrix
`P = BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)` on the mutant sets, and
`ρ(r, G) = BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`, the average of `ρ_v(r, G)`
over the vertices `v`. For `r > 0`, `Pⁿ({v}, V)` is the probability that a single mutant placed at
`v` has taken over `G` within `n` steps (`BirthDeathMoran.fixationProbFrom_spec`), so `ρ_v(r, G)`
is the probability that it takes over `G`, and `ρ(r, G)` the probability that a single mutant
placed at a uniformly random vertex takes over `G`. Let
`h_c = (r (N - 1) + 1) / (r (N - 1) + r ^ 2)` (`hCentre r N`),
`h_l = (N - 1 + r) / (r ^ 2 (N - 1) + r)` (`hLeaf r N`), and let `F(r, N)` (`starFormula r N`) be
`(N - 1) / N · (h_l - 1) / (h_c h_l ^ (N - 1) - 1) + 1 / N · (h_c - 1) / (h_c h_l ^ (N - 1) - 1)`.
For `r > 0`:

1. (the clique) `ρ(r, K_N) = moranFixation r N 1`, the fixation probability of the well-mixed
   Moran process: `ρ(r, K_N) = (1 - r⁻¹) / (1 - r⁻¹ ^ N)` if `r ≠ 1`, and `ρ(1, K_N) = 1 / N`,
   which is the limit of `(1 - s⁻¹) / (1 - s⁻¹ ^ N)` as `s → 1`, `s ≠ 1`;
2. (the star) if `r ≠ 1`, then `h_c h_l ^ (N - 1) ≠ 1`, a single mutant on a leaf `v ≠ c` fixes
   with probability `ρ_v(r, S_N) = (h_l - 1) / (h_c h_l ^ (N - 1) - 1)`, one on the centre with
   probability `ρ_c(r, S_N) = (h_c - 1) / (h_c h_l ^ (N - 1) - 1)`, and so `ρ(r, S_N) = F(r, N)`;
3. (the neutral case) if `r = 1`, then `h_c = h_l = 1` (both quotients of `F(1, N)` read `0 / 0`)
   and `ρ(1, S_N) = 1 / N`, which is the limit of `F(s, N)` as `s → 1`, `s ≠ 1`;
4. (large populations) for the star `S_{M+1} = starGraph 0` and the clique `K_{M+1} = ⊤` on
   `Fin (M + 1)`: if `r > 1`, then as `M → ∞`,
   `ρ(r, S_{M+1}) / ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 (M + 1)))) → 1`, where
   `(1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 (M + 1))) = moranFixation (r ^ 2) (M + 1) 1` for every `M`, the
   clique formula with `r ^ 2` in place of `r`; moreover `ρ(r, S_{M+1}) → 1 - r⁻¹ ^ 2`,
   `ρ(r, K_{M+1}) → 1 - r⁻¹`, and `1 - r⁻¹ < 1 - r⁻¹ ^ 2`. If `r < 1`, the same ratio does not
   tend to `1`. If `r = 1`, then `1 - r⁻¹ ^ 2 = 0` and `1 - r⁻¹ ^ (2 M) = 0` for every `M`;
5. (small stars) if `N = 2`, then `S_N = K_N`, and so `ρ(r, S_N) = ρ(r, K_N)`; if `N = 3`, then
   `ρ(2, S_N) = 7 / 12`, `ρ(2, K_N) = 4 / 7` and `4 / 7 < 7 / 12`.

Source: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Amplification on undirected
population structures: Comets beat stars", Sci. Rep. 7 (2017) 82: the section "The Generalized
Moran Process" (the process and `ρ(r, G)`), the section "The Clique and Star graphs" (item 1 for
`r ≠ 1`, and `ρ(r, S_N) = F(r, N)`, which the source quotes from T. Monk, P. Green and M. Paulin,
Proc. R. Soc. A 470 (2014) 20130730), and the Introduction (the limits `1 - r⁻²` of `ρ(r, S_N)`
and `1 - r⁻¹` of `ρ(r, K_N)`, and `ρ(r, S_N) ≃ (1 - r⁻²) / (1 - r^{-2N})` for large `N`). With
the same fitness on both colors, K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran
process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402, Eq. (16) gives the leaf and
centre terms of item 2, and its Example 1, Eq. (25), gives `ρ(r, S_N) = F(r, N)`. Derived here:
`h_c h_l ^ (N - 1) ≠ 1` in item 2, items 3 and 5, item 1 for `r = 1`, the ratio limit of item 4
as stated, and its cases `r < 1` and `r = 1`. -/
theorem fixationProb_starGraph (c : V) {r : ℝ} (hr : 0 < r) :
    -- 1. the clique
    (fixationProb (⊤ : SimpleGraph V) (fun _ => r) (fun _ => 1) =
        moranFixation r (Fintype.card V) 1 ∧
      (r ≠ 1 → fixationProb (⊤ : SimpleGraph V) (fun _ => r) (fun _ => 1) =
        (1 - r⁻¹) / (1 - r⁻¹ ^ Fintype.card V)) ∧
      fixationProb (⊤ : SimpleGraph V) (fun _ => 1) (fun _ => 1) = 1 / Fintype.card V ∧
      Tendsto (fun s : ℝ => (1 - s⁻¹) / (1 - s⁻¹ ^ Fintype.card V)) (𝓝[≠] 1)
        (𝓝 (1 / Fintype.card V))) ∧
    -- 2. the star
    (r ≠ 1 →
      hCentre r (Fintype.card V) * hLeaf r (Fintype.card V) ^ (Fintype.card V - 1) ≠ 1 ∧
      (∀ v, v ≠ c → fixationProbFrom (starGraph c) (fun _ => r) (fun _ => 1) {v} =
        (hLeaf r (Fintype.card V) - 1) /
          (hCentre r (Fintype.card V) * hLeaf r (Fintype.card V) ^ (Fintype.card V - 1) - 1)) ∧
      fixationProbFrom (starGraph c) (fun _ => r) (fun _ => 1) {c} =
        (hCentre r (Fintype.card V) - 1) /
          (hCentre r (Fintype.card V) * hLeaf r (Fintype.card V) ^ (Fintype.card V - 1) - 1) ∧
      fixationProb (starGraph c) (fun _ => r) (fun _ => 1) = starFormula r (Fintype.card V)) ∧
    -- 3. the neutral case
    (r = 1 → hCentre r (Fintype.card V) = 1 ∧ hLeaf r (Fintype.card V) = 1 ∧
      fixationProb (starGraph c) (fun _ => r) (fun _ => 1) = 1 / Fintype.card V) ∧
    Tendsto (fun s : ℝ => starFormula s (Fintype.card V)) (𝓝[≠] 1)
      (𝓝 (1 / Fintype.card V)) ∧
    -- 4. large populations
    (1 < r →
      Tendsto (fun M : ℕ => fixationProb (starGraph (0 : Fin (M + 1))) (fun _ => r) (fun _ => 1) /
        ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (M + 1))))) atTop (𝓝 1) ∧
      (∀ M : ℕ, (1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (M + 1))) = moranFixation (r ^ 2) (M + 1) 1) ∧
      Tendsto (fun M : ℕ => fixationProb (starGraph (0 : Fin (M + 1))) (fun _ => r) (fun _ => 1))
        atTop (𝓝 (1 - r⁻¹ ^ 2)) ∧
      Tendsto (fun M : ℕ => fixationProb (⊤ : SimpleGraph (Fin (M + 1))) (fun _ => r)
        (fun _ => 1)) atTop (𝓝 (1 - r⁻¹)) ∧
      1 - r⁻¹ < 1 - r⁻¹ ^ 2) ∧
    (r < 1 → ¬ Tendsto (fun M : ℕ =>
      fixationProb (starGraph (0 : Fin (M + 1))) (fun _ => r) (fun _ => 1) /
        ((1 - r⁻¹ ^ 2) / (1 - r⁻¹ ^ (2 * (M + 1))))) atTop (𝓝 1)) ∧
    (r = 1 → 1 - r⁻¹ ^ 2 = 0 ∧ ∀ M : ℕ, 1 - r⁻¹ ^ (2 * M) = 0) ∧
    -- 5. small stars
    (Fintype.card V = 2 → starGraph c = ⊤ ∧
      fixationProb (starGraph c) (fun _ => r) (fun _ => 1) =
        fixationProb (⊤ : SimpleGraph V) (fun _ => r) (fun _ => 1)) ∧
    (Fintype.card V = 3 → fixationProb (starGraph c) (fun _ => 2) (fun _ => 1) = 7 / 12 ∧
      fixationProb (⊤ : SimpleGraph V) (fun _ => 2) (fun _ => 1) = 4 / 7 ∧
      (4 / 7 : ℝ) < 7 / 12) := by
  have : Nonempty V := ⟨c⟩
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  -- the stars on `Fin (M + 1)`
  have hfam {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) (M : ℕ) :
      fixationProb (starGraph (0 : Fin (M + 1))) (fun _ => s) (fun _ => 1) =
        starFormula s (M + 1) := by
    rw [fixationProb_starGraph_eq_starFormula 0 hs hs1, Fintype.card_fin]
  refine ⟨⟨fixationProb_top hr, fun hr1 => ?_, ?_, tendsto_cliqueFormula (by omega)⟩,
    fun hr1 => ⟨hCentre_mul_pow_ne_one hr hr1 hN, fun v hv => ?_, ?_,
      fixationProb_starGraph_eq_starFormula c hr hr1⟩,
    fun hr1 => ?_, tendsto_starFormula hN, fun hr1 => ⟨?_, fun M => ?_, ?_, ?_, ?_⟩,
    fun hr1 => ?_, fun hr1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · -- the clique for `r ≠ 1`
    rw [fixationProb_top hr, moranFixation, ite_eq_right hr1, pow_one]
  · -- the neutral clique
    rw [fixationProb_top one_pos, moranFixation, ite_eq_left rfl, Nat.cast_one]
  · -- a mutant on a leaf
    rw [fixationProbFrom_starGraph c hr hr1, ite_eq_right hv]
  · -- a mutant on the centre
    rw [fixationProbFrom_starGraph c hr hr1, ite_eq_left rfl]
  · -- the neutral star
    subst hr1
    exact ⟨hCentre_one hN, hLeaf_one hN, fixationProb_starGraph_one c⟩
  · -- the ratio for `r > 1`
    simpa only [hfam hr (ne_of_gt hr1)] using tendsto_starFormula_ratio hr1
  · -- the clique formula with `r ^ 2` in place of `r`
    have hr2 : r ^ 2 ≠ 1 := fun h => by nlinarith
    rw [moranFixation, ite_eq_right hr2, pow_one, ← inv_pow, pow_mul]
  · -- the limit of the star
    simpa only [hfam hr (ne_of_gt hr1)] using tendsto_starFormula_atTop hr1
  · -- the limit of the clique
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr.le)
      (inv_lt_one_of_one_lt₀ hr1)).comp (tendsto_add_atTop_nat 1)
    have h := (tendsto_const_nhds (x := 1 - r⁻¹)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow) (by norm_num)
    rw [sub_zero, div_one] at h
    refine h.congr fun M => ?_
    rw [fixationProb_top hr, moranFixation, ite_eq_right (ne_of_gt hr1), pow_one,
      Fintype.card_fin]
    rfl
  · -- amplification in the limit
    have hri : 0 < r⁻¹ := inv_pos.mpr hr
    have hri1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    nlinarith
  · -- the ratio for `r < 1`
    simpa only [hfam hr (ne_of_lt hr1)] using not_tendsto_starFormula_ratio hr hr1
  · -- `r = 1`
    subst hr1
    simp
  · -- two vertices
    have h := starGraph_eq_top_of_card_eq_two c h2
    exact ⟨h, by simp only [h]⟩
  · -- three vertices
    refine ⟨?_, ?_, by norm_num⟩
    · rw [fixationProb_starGraph_eq_starFormula c two_pos (by norm_num), h3]
      norm_num [starFormula, hCentre, hLeaf]
    · rw [fixationProb_top two_pos, h3]
      norm_num [moranFixation]

end Main

end Domains.Biology.Ecology.StarGraphMoran

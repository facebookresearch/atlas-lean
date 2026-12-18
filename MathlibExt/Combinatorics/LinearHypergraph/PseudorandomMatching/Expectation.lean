/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Expected trackers after one nibble round

For an `r`-uniform linear hypergraph `H` whose degrees are at most `D`, one round of the nibble
with edge probability `p` (see `PseudorandomMatching.RoundLaw`) has, for every weight function
`w` on edges,

* `integral_sum_roundMatching`: `E[∑_{e ∈ M} w(e)] = p (1 - p) ^ (r (D - 1)) ∑_{e ∈ H} w(e)`
  for the round matching `M`;
* `integral_sum_survivors`: `E[∑_{e surviving} w(e)] = (1 - p) (1 - p) ^ (r (D - 1)) ∑_{e ∈ H}
  w(e)`;
* `integral_degree_survivors`: `E[d(v)] = (1 - p) (1 - p) ^ (r (D - 1)) d_H(v)` after the round.

With `w(e) = |S ∩ e|` these are the expected number of covered vertices of `S` and the expected
surviving weight of `S`, the two trackers of the nibble for Corollary 4.3 of D. Y. Kang,
T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*,
Ann. of Math. 198 (2023), 537–618.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

-- **Expectation of a random sub-sum.** On a finite probability space with measurable
-- singletons, if every `F ω` is a subset of `H`, then
-- $E\bigl[\sum_{e \in F(\omega)} w(e)\bigr] = \sum_{e \in H} w(e)\, P(e \in F(\omega))$.
theorem integral_sum_mem_eq {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Finset ι) (F : Ω → Finset ι) (hF : ∀ ω, F ω ⊆ H) (w : ι → ℝ) :
    ∫ ω, ∑ e ∈ F ω, w e ∂μ = ∑ e ∈ H, w e * μ.real {ω | e ∈ F ω} := by
  classical
  have h1 : (fun ω => ∑ e ∈ F ω, w e) =
      fun ω => ∑ e ∈ H, Set.indicator {ω | e ∈ F ω} (fun _ => w e) ω := by
    funext ω
    have hfil : H.filter (· ∈ F ω) = F ω := by
      rw [filter_mem_eq_inter, inter_eq_right.2 (hF ω)]
    rw [← hfil, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ F ω <;> simp [h]
  rw [h1, integral_finsetSum _ fun e _ => Integrable.of_finite]
  refine sum_congr rfl fun e _ => ?_
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm]

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}

-- **Expected weight of the round matching.** For an `r`-uniform linear hypergraph `H` with all
-- degrees at most `D`, $0 \le p < 1$ and any weights `w`,
-- $E\bigl[\sum_{e \in M} w(e)\bigr] = p (1 - p)^{r (D - 1)} \sum_{e \in H} w(e)$ for the round
-- matching `M`.
theorem integral_sum_roundMatching (hH : IsLinear H) {r : ℕ} (hr : ∀ e ∈ H, e.card = r)
    {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D)
    (w : Finset V → ℝ) :
    ∫ ω, ∑ e ∈ roundMatching (selOf H ω) (firedOf H ω), w e ∂(roundLaw H p D) =
      p * (1 - p) ^ ((r : ℝ) * (D - 1)) * ∑ e ∈ H, w e := by
  rw [integral_sum_mem_eq _ H _ (fun ω => (roundMatching_subset _ _).trans (selOf_subset ω)) w,
    mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [roundLaw_real_roundMatching hH he hp0 hp1 hD, hr e he]
  ring

-- **Expected surviving weight.** For an `r`-uniform linear hypergraph `H` with `r ≥ 1`, all
-- degrees at most `D`, $0 \le p < 1$ and any weights `w`,
-- $E\bigl[\sum_{e \text{ surviving}} w(e)\bigr] = (1 - p)(1 - p)^{r (D - 1)} \sum_{e \in H} w(e)$.
theorem integral_sum_survivors (hH : IsLinear H) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ∀ e ∈ H, e.card = r) {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hD : ∀ v, (degree H v : ℝ) ≤ D) (w : Finset V → ℝ) :
    ∫ ω, ∑ e ∈ survivors H (selOf H ω) (firedOf H ω), w e ∂(roundLaw H p D) =
      (1 - p) * (1 - p) ^ ((r : ℝ) * (D - 1)) * ∑ e ∈ H, w e := by
  rw [integral_sum_mem_eq _ H _ (fun ω => survivors_subset _ _ _) w, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hne : e.Nonempty := card_pos.1 (by rw [hr e he]; omega)
  rw [roundLaw_real_survives hH he hne hp0 hp1 hD, hr e he]
  ring

-- **Expected degree after a round.** For an `r`-uniform linear hypergraph `H` with `r ≥ 1`,
-- all degrees at most `D` and $0 \le p < 1$, the degree of `v` among the surviving edges has
-- expectation $(1 - p)(1 - p)^{r (D - 1)} d_H(v)$.
theorem integral_degree_survivors (hH : IsLinear H) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ∀ e ∈ H, e.card = r) {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hD : ∀ v, (degree H v : ℝ) ≤ D) (v : V) :
    ∫ ω, (degree (survivors H (selOf H ω) (firedOf H ω)) v : ℝ) ∂(roundLaw H p D) =
      (1 - p) * (1 - p) ^ ((r : ℝ) * (D - 1)) * degree H v := by
  have hdeg : ∀ G : Finset (Finset V),
      (degree G v : ℝ) = ∑ e ∈ G, (if v ∈ e then (1 : ℝ) else 0) := fun G => by
    rw [sum_boole]
    rfl
  simp_rw [hdeg]
  exact integral_sum_survivors hH hr1 hr hp0 hp1 hD _

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

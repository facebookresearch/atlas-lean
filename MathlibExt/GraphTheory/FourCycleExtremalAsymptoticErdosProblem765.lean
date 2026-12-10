/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.NumberTheory.PrimeCounting
import MathlibExt.Combinatorics.SimpleGraph.ExtremalSampledOrders
import MathlibExt.Combinatorics.SimpleGraph.FourCycleProjectivePlaneExtremal
import MathlibExt.NumberTheory.PrimeCounting.PrimePrimeRatio

/-!
# Asymptotics of the extremal number of the four-cycle

For natural orders $n$ tending to infinity, the largest number of edges of a simple graph on $n$
vertices with no (not necessarily induced) four-cycle is asymptotic to $n^{3/2}/2$.
We use the exact values at projective-plane orders $p^2+p+1$ for primes $p>13$, sampling the
prime-indexed primes. Successive sampled orders have ratio tending to one by the prime number
theorem, so monotonicity of the extremal number gives the same asymptotic at all orders.

## References

- T. F. Bloom, *Erdős Problems*, Problem #765. https://www.erdosproblems.com/765
- I. Reiman, *Über ein Problem von K. Zarankiewicz*, Acta Math. Acad. Sci. Hungar. 9 (1958),
  pp. 269–273 (historical upper bound).
- W. G. Brown, *On graphs that do not contain a Thomsen graph*, Canad. Math. Bull. 9 (1966),
  pp. 281–285 (polarity construction).
- P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar.
  1 (1966), pp. 215–235 (polarity construction).
  https://static.renyi.hu/renyi_cikkek/1966_on_a_problem_of_graph_theory.pdf
- Z. Füredi, *On the number of edges of quadrilateral-free graphs*, J. Combin. Theory Ser. B
  68 (1996), pp. 1–6 (the exact extremal number at projective-plane orders).
- We use `extremalNumber_cycleGraph_four_projectivePlane_order` from
  `MathlibExt.Combinatorics.SimpleGraph.FourCycleProjectivePlaneExtremal`,
  `extremalNumber_le_of_le_of_no_isolated` from
  `MathlibExt.Combinatorics.SimpleGraph.ExtremalSampledOrders`, and `primePrimes_ratio_tendsto_one'`
  from `MathlibExt.NumberTheory.PrimeCounting.PrimePrimeRatio`
  (via `nth_prime_isEquivalent_mul_log`).

Source: T. F. Bloom, Erdős Problems, Problem #765, https://www.erdosproblems.com/765 (status SOLVED
(LEAN)). UnsolvedMath record UM-30007023 (`EP-765`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765Wanted

open Asymptotics Filter _root_.SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.FourCycleExtremalValuesWanted
  (extremalNumber_cycleGraph_four_projectivePlane_order)
open scoped Topology

@[expose] public section

/-- Erdős Problem 765: `ex(n; C₄) ∼ n^{3/2} / 2`, where `ex(n; C₄)` is the largest number of edges
of a graph on `n` vertices containing no `4`-cycle. -/
def fourCycleExtremalAsymptotic : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ))
    (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2) / 2)

end

private noncomputable abbrev edgeCount (n : ℕ) : ℝ := extremalNumber n (cycleGraph 4)

private noncomputable abbrev scale (n : ℕ) : ℝ := (n : ℝ) ^ ((3 : ℝ) / 2) / 2

private theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  dsimp only [scale]
  positivity

/-- **Ratio formulation of Erdős Problem 765.** The asymptotic formula for the extremal number
of the four-cycle is equivalent to its ratio to $n^{3/2}/2$ tending to $1$. -/
public theorem fourCycleExtremalAsymptotic_iff_tendsto : fourCycleExtremalAsymptotic ↔
    Tendsto (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2) / 2))
      atTop (𝓝 1) :=
  isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun _ hn => (scale_pos hn).ne')

private def planeOrder (q : ℕ) : ℕ := q ^ 2 + q + 1

private theorem cast_planeOrder (q : ℕ) : (planeOrder q : ℝ) = (q : ℝ) ^ 2 + q + 1 := by
  simp [planeOrder]

private theorem planeOrder_equiv :
    (fun q : ℝ => q ^ 2 + q + 1) ~[atTop] (fun q : ℝ => q ^ 2) := by
  have h₁ : (fun q : ℝ => q) =o[atTop] (fun q : ℝ => q ^ 2) := by
    simpa only [pow_one] using
      (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (p := 1) (q := 2) (by decide))
  have h₀ : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun q : ℝ => q ^ 2) := by
    simpa only [pow_zero] using
      (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (p := 0) (q := 2) (by decide))
  exact (IsEquivalent.refl.add_isLittleO h₁).add_isLittleO h₀

private theorem planeScale_equiv :
    (fun q : ℝ => (q ^ 2 + q + 1) ^ ((3 : ℝ) / 2) / 2) ~[atTop]
      (fun q : ℝ => q ^ 3 / 2) := by
  have h := (planeOrder_equiv.rpow (fun q => sq_nonneg q) (r := (3 : ℝ) / 2)).div
    (IsEquivalent.refl (u := fun _ : ℝ => (2 : ℝ)) (l := atTop))
  refine h.congr_right ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  change (q ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) / 2 = q ^ (3 : ℕ) / 2
  rw [← Real.rpow_natCast_mul hq 2, show ((2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat]

private theorem planeEdges_equiv :
    (fun q : ℝ => q * (q + 1) ^ 2 / 2) ~[atTop] (fun q : ℝ => q ^ 3 / 2) := by
  have h : (fun q : ℝ => q + 1) ~[atTop] (fun q : ℝ => q) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop tendsto_norm_atTop_atTop
  refine ((IsEquivalent.refl.mul (h.pow 2)).div
    (IsEquivalent.refl (u := fun _ : ℝ => (2 : ℝ)) (l := atTop))).congr_right ?_
  exact Eventually.of_forall fun q => congrArg (· / 2) (pow_succ' q 2).symm

private theorem edgeCount_monotone : Monotone edgeCount := by
  have hcycle : ∀ v, ∃ w, (cycleGraph 4).Adj v w := by
    intro v
    refine ⟨v + 1, cycleGraph_adj.mpr (Or.inr ?_)⟩
    simp
  intro m n hmn
  exact_mod_cast extremalNumber_le_of_le_of_no_isolated (cycleGraph 4) hcycle hmn

/-- **Erdős Problem 765 on the four-cycle extremal number, as a statement.** For simple graphs on
$n$ vertices with no copy of $C_4$, the greatest possible number of edges is asymptotic to
$n^{3/2}/2$ as $n$ tends to infinity. This is Erdős Problem 765.

Sources: I. Reiman, *Über ein Problem von K. Zarankiewicz*, Acta Math. Acad. Sci. Hungar. 9 (1958),
269–273; W. G. Brown, *On graphs that do not contain a Thomsen graph*, Canad. Math. Bull. 9 (1966),
281–285; P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar.
1 (1966), 215–235. -/
public theorem fourCycleExtremalAsymptotic_holds : fourCycleExtremalAsymptotic := by
  let prime := Nat.nth Nat.Prime
  let p := prime ∘ prime
  let N := planeOrder ∘ p
  have hprime : Tendsto prime atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp : Tendsto p atTop atTop := hprime.comp hprime
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hp
  have hpN (k : ℕ) : p k ≤ N k := by
    change p k ≤ p k ^ 2 + p k + 1
    omega
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hpN hp
  have hNpos (k : ℕ) : 0 < N k := by
    change 0 < p k ^ 2 + p k + 1
    omega
  have hshift : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have horder : (fun k => (N k : ℝ)) ~[atTop] (fun k => (p k : ℝ) ^ 2) := by
    simpa only [Function.comp_def, N, cast_planeOrder] using planeOrder_equiv.comp_tendsto hpR
  have hprimeGap : (fun k => (p (k + 1) : ℝ)) ~[atTop] (fun k => (p k : ℝ)) :=
    (isEquivalent_of_tendsto_one MetaMathlibExt.primePrimes_ratio_tendsto_one').symm
  have hgap : (fun k => (N (k + 1) : ℝ)) ~[atTop] (fun k => (N k : ℝ)) :=
    ((horder.comp_tendsto hshift).trans (hprimeGap.pow 2)).trans horder.symm
  have hscale : (fun k => scale (N (k + 1))) ~[atTop] (fun k => scale (N k)) :=
    (hgap.rpow (fun k => Nat.cast_nonneg (N k))).div IsEquivalent.refl
  have hsample : (fun k => edgeCount (N k)) ~[atTop] (fun k => scale (N k)) := by
    have h := (planeEdges_equiv.trans planeScale_equiv.symm).comp_tendsto hpR
    refine (h.congr_left ?_).congr_right ?_
    · filter_upwards [hp.eventually (eventually_gt_atTop 13)] with k hk
      have hdiv : 2 ∣ p k * (p k + 1) ^ 2 := by
        rw [pow_two, ← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.even_mul_succ_self (p k)).two_dvd _
      change (p k : ℝ) * ((p k : ℝ) + 1) ^ 2 / 2 =
        (extremalNumber (p k ^ 2 + p k + 1) (cycleGraph 4) : ℝ)
      have hprime : (p k).Prime := Nat.prime_nth_prime _
      rw [extremalNumber_cycleGraph_four_projectivePlane_order _ hprime.isPrimePow hk,
        Nat.cast_div_charZero hdiv]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    · exact Eventually.of_forall fun k => by
        change ((p k : ℝ) ^ 2 + (p k : ℝ) + 1) ^ ((3 : ℝ) / 2) / 2 = scale (N k)
        rw [scale, show (N k : ℝ) = _ from cast_planeOrder (p k)]
  have hlo := (isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun k => (scale_pos (hNpos (k + 1))).ne')).mp (hsample.trans hscale.symm)
  have hhi := (isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun k => (scale_pos (hNpos k)).ne')).mp
      ((hsample.comp_tendsto hshift).trans hscale)
  have hmono : Monotone scale := by
    intro m n hmn
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) (by norm_num)) (by norm_num)
  apply fourCycleExtremalAsymptotic_iff_tendsto.mpr
  change Tendsto (fun n => edgeCount n / scale n) atTop (𝓝 1)
  refine (nhds_basis_Ioo (1 : ℝ)).tendsto_right_iff.mpr fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((hlo.eventually (Ioo_mem_nhds ha hb)).and (hhi.eventually (Ioo_mem_nhds ha hb)))
  filter_upwards [eventually_ge_atTop (N j)] with n hn
  obtain ⟨k, hjk, hkn, hnk⟩ := hN.exists_le_lt_succ hn
  exact Set.ordConnected_Ioo.out (hj k hjk).1 (hj k hjk).2
    ⟨div_le_div₀ (Nat.cast_nonneg _) (edgeCount_monotone hkn) (scale_pos ((hNpos k).trans_le hkn))
        (hmono hnk.le),
      div_le_div₀ (Nat.cast_nonneg _) (edgeCount_monotone hnk.le) (scale_pos (hNpos k)) (hmono hkn)⟩

end MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765Wanted

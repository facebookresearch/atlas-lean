/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# An unbounded series summable by Cesàro averaging

Place a spike of height $k$ in the partial sum at time $k^3$, and take consecutive differences.
The terms and the partial sums are unbounded, but their partial-sum averages tend to zero.
-/

@[expose] public section

open Finset Filter Topology
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

namespace RealSeries

/-- **Spikes at the cubes.** At index $j=k^3$ the real sequence has value $k$, and at every
noncube it has value zero. Indices $j,k$ are nonnegative integers, so the initial value is zero.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.11(c), p. 111. This is the
partial-sum sequence obtained from the stated terms. -/
noncomputable def cubeSpike (j : ℕ) : ℝ :=
  if (Nat.nthRoot 3 j) ^ 3 = j then (Nat.nthRoot 3 j : ℝ) else 0

/-- **Series with successive cancelling spikes.** For $j\ge 0$ put $a_{j+1}=s_{j+1}-s_j$,
where $s_{k^3}=k$ for $k\ge 0$ and all other $s_j$ are zero. Thus the term with zero-based
index $j$ is the difference between the spike values at $j+1$ and $j$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6,
Exercise 2.6.11(c) (posed as an exercise), p. 111, gives $+k$ at the positive cubes $k^3$ and $-k$
one place later; the definition here records the same terms by differences. -/
noncomputable def cubeSpikeTerm (j : ℕ) : ℝ := cubeSpike (j + 1) - cubeSpike j

private theorem spike_cube (k : ℕ) : cubeSpike (k ^ 3) = k := by
  simp [cubeSpike, Nat.nthRoot_pow (by decide : 3 ≠ 0)]

private theorem spike_zero : cubeSpike 0 = 0 := by simpa using spike_cube 0

private theorem spike_nonneg (n : ℕ) : 0 ≤ cubeSpike n := by
  unfold cubeSpike
  split <;> positivity

private theorem before_cube {k : ℕ} (hk : 0 < k) : cubeSpike (k ^ 3 - 1) = 0 := by
  unfold cubeSpike
  split_ifs with h
  · let j := Nat.nthRoot 3 (k ^ 3 - 1)
    change (j : ℝ) = 0
    change j ^ 3 = k ^ 3 - 1 at h
    have hk3 : 0 < k ^ 3 := pow_pos hk _
    have he : j ^ 3 + 1 = k ^ 3 := by omega
    have hjk : j < k := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 3
      omega
    have hnext := Nat.pow_le_pow_left (Nat.succ_le_of_lt hjk) 3
    by_cases hj : j = 0
    · simp [hj]
    · exfalso
      nlinarith [show 1 ≤ j by omega, Nat.zero_le (j ^ 2)]
  · rfl

/-- **Partial sums of the cube-spike series.** Number the terms from one, with $+k$ at $k^3$ and
$-k$ at $k^3+1$ for positive integers $k$, and zero elsewhere. For each nonnegative integer $N$,
the first $N$ terms sum to $k$ if $N=k^3$ for a positive integer $k$, and to zero otherwise.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.11(c), p. 111. The
partial-sum formula is derived here. -/
theorem sum_range_cubeSpikeTerm (N : ℕ) : ∑ k ∈ range N, cubeSpikeTerm k = cubeSpike N := by
  simp only [cubeSpikeTerm, sum_range_sub, spike_zero, sub_zero]

/-- **Unbounded terms and partial sums despite cancellation.** The terms of the series with
$+k$ at $k^3$ and $-k$ at $k^3+1$ for positive integers $k$ are unbounded above, as are its
ordered partial sums. The partial sums do not have a finite real limit.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.11(c), p. 111. The stronger
assertion of unboundedness above is derived here. -/
private theorem cubeSpikeTerm_unbounded_and_divergent : ¬ BddAbove (Set.range cubeSpikeTerm) ∧
    ¬ BddAbove (Set.range fun N => ∑ k ∈ range N, cubeSpikeTerm k) ∧
    ¬ ∃ L : ℝ, Tendsto (fun N => ∑ k ∈ range N, cubeSpikeTerm k) atTop (𝓝 L) := by
  have hp : ¬ BddAbove (Set.range fun N => ∑ k ∈ range N, cubeSpikeTerm k) := by
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have h := hM (Set.mem_range_self (k ^ 3))
    exact hk.not_ge (by simpa only [sum_range_cubeSpikeTerm, spike_cube] using h)
  refine ⟨?_, hp, fun ⟨_, h⟩ => hp h.bddAbove_range⟩
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  have hpos : 0 < k := by exact_mod_cast (le_max_right M 0).trans_lt hk
  have hc : k ^ 3 - 1 + 1 = k ^ 3 := Nat.sub_add_cancel (pow_pos hpos _)
  have h := hM (Set.mem_range_self (k ^ 3 - 1))
  exact ((le_max_left M 0).trans_lt hk).not_ge
    (by simpa only [cubeSpikeTerm, hc, before_cube hpos, spike_cube, sub_zero] using h)

private theorem mass_le (N : ℕ) : (∑ j ∈ range (N + 1), cubeSpike j) ≤
    (Nat.nthRoot 3 N + 1 : ℕ) * (Nat.nthRoot 3 N : ℝ) := by
  let R := Nat.nthRoot 3 N
  calc
    _ ≤ ∑ j ∈ range (N + 1), ∑ k ∈ range (R + 1), if j = k^3 then (k : ℝ) else 0 := by
      apply sum_le_sum
      intro j hj
      unfold cubeSpike
      split_ifs with he
      · let k := Nat.nthRoot 3 j
        have hk : k ≤ R := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
          (he.trans_le (by have := mem_range.mp hj; omega))
        have hs := single_le_sum (f := fun t : ℕ => if j = t^3 then (t : ℝ) else 0)
          (fun t _ => by split <;> positivity) (mem_range_succ_iff.mpr hk)
        simpa [k, he] using hs
      · exact sum_nonneg fun k _ => by split <;> positivity
    _ = ∑ k ∈ range (R+1), if k^3 ∈ range (N+1) then (k : ℝ) else 0 := by
      rw [sum_comm]
      simp [sum_ite_eq']
    _ ≤ ∑ _k ∈ range (R+1), (R : ℝ) := by
      apply sum_le_sum
      intro k hk
      split
      · exact_mod_cast (mem_range_succ_iff.mp hk)
      · positivity
    _ = _ := by simp [R, nsmul_eq_mul]

/-- **Cesàro summability of the series with cube spikes.** For the series with terms $+k$ at
$k^3$, $-k$ at $k^3+1$ for positive integers $k$, and zero elsewhere, write $s_j$ for the sum
of the first $j$ terms. The means $(s_1+\cdots+s_N)/N$ tend to zero as $N\to\infty$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.11(c), p. 111. -/
private theorem tendsto_cesaroMean_cubeSpikeTerm :
    Tendsto (cesaroMean (fun j => ∑ k ∈ range (j+1), cubeSpikeTerm k)) atTop (𝓝 0) := by
  let R (n : ℕ) := Nat.nthRoot 3 (n+1)
  have hR : Tendsto R atTop atTop := tendsto_atTop.mpr fun m => by
    filter_upwards [eventually_ge_atTop (m^3)] with n hn
    exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by omega)
  simp only [sum_range_cubeSpikeTerm]
  apply squeeze_zero (fun n => div_nonneg (sum_nonneg fun k _ => spike_nonneg _) (by positivity))
    (g := fun n => 2 / (R n : ℝ))
  · intro n
    have hr : 1 ≤ R n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by simp)
    have hpos : (0 : ℝ) < R n := by exact_mod_cast (show 0 < R n by omega)
    have hc : (R n : ℝ)^3 ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Nat.pow_nthRoot_le (n := 3) (a := n+1) (Or.inl (by decide)))
    have hm := mass_le (n+1)
    rw [sum_range_succ', spike_zero, add_zero] at hm
    push_cast at hm
    apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1) hpos).mpr
    calc
      _ ≤ (((R n : ℝ) + 1) * R n) * R n := mul_le_mul_of_nonneg_right hm hpos.le
      _ ≤ 2 * (R n : ℝ)^3 := by
        have hr' : (1 : ℝ) ≤ R n := by exact_mod_cast hr
        nlinarith [mul_nonneg (sq_nonneg (R n : ℝ)) (sub_nonneg.mpr hr')]
      _ ≤ _ := by linarith
  · exact (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hR

/-- **An unbounded divergent series with Cesàro sum zero.** Consider the real series whose
terms, numbered from one, equal $k$ at $k^3$ and $-k$ at $k^3+1$ for every positive integer
$k$, and zero at all other indices. Its terms and its partial sums $s_N$ are unbounded above,
and $s_N$ has no finite real limit. Nevertheless $(s_1+\cdots+s_N)/N$ tends to zero as
$N\to\infty$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6,
Exercise 2.6.11(c) (posed as an exercise), p. 111, asks for unboundedness; unboundedness above is
derived here from the spikes. -/
theorem cubeSpikeTerm_divergent_cesaro_zero :
    ¬ BddAbove (Set.range cubeSpikeTerm) ∧
    ¬ BddAbove (Set.range fun N => ∑ k ∈ range N, cubeSpikeTerm k) ∧
    (¬ ∃ L : ℝ, Tendsto (fun N => ∑ k ∈ range N, cubeSpikeTerm k) atTop (𝓝 L)) ∧
    Tendsto (cesaroMean (fun j => ∑ k ∈ range (j + 1), cubeSpikeTerm k)) atTop (𝓝 0) := by
  obtain ⟨ht, hs, hd⟩ := cubeSpikeTerm_unbounded_and_divergent
  exact ⟨ht, hs, hd, tendsto_cesaroMean_cubeSpikeTerm⟩

end RealSeries

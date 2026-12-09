/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Approach to random-mating equilibrium in an autotetraploid population

Gamete frequencies in generation `n` are `x n, 2 * y n, z n` for `AA, Aa, aa`,
assumed nonnegative and normalized by `x n + 2 * y n + z n = 1`. Random union of
gametes gives the zygote frequencies (`zygoteFrequencies`), and
frequency-proportional pooling with Haldane's segregation table (`segregation`)
gives the next generation's gametes. The disequilibrium
`t n = (y n)^2 - x n * z n` decays by a factor of `1 / 3` per generation, both
allele frequencies stay constant, and the explicit gamete frequencies converge to
`p^2, 2 * p * (1 - p), (1 - p)^2` with `p = x 0 + y 0`. With
`u = (x 0 + y 0) / (y 0 + z 0)` and `0 < y 0 + z 0`, `x n + y n = u / (u + 1)`
and `y n + z n = 1 / (u + 1)`, while `x n = u^2 / (u + 1)^2 - (1 / 3)^n * t 0`,
`y n = u / (u + 1)^2 + (1 / 3)^n * t 0` and
`z n = 1 / (u + 1)^2 - (1 / 3)^n * t 0`. The proof computes the zygote
convolution, the
one-generation updates, the decay of `t`, the closed forms by induction, the
limits from `(1 / 3)^n → 0`, and the `u` reparameterization by field simplification.

## Main results

* `zygoteFrequencies`: random union of gametes, indexed by copies of `a`.
* `segregation`: Haldane's tetraploid gametic output table, no double reduction.
* `autotetraploid_equilibrium`: zygote frequencies, one-generation updates, decay
  of `t`, closed forms, convergence, and the finite-ratio `u` formulas.

## References

* J. B. S. Haldane, "Theoretical genetics of autopolyploids",
  Journal of Genetics 22 (1930), 359–372, Table I on p. 360 and the rate of
  approach on p. 365, https://doi.org/10.1007/BF02984197.
-/

@[expose] public section

namespace WantedExt.Biology.AutotetraploidEquilibriumWanted

open Filter
open scoped BigOperators

/-- Random union of gametes with frequencies `x, 2 * y, z` for `AA, Aa, aa`.
The index counts copies of `a`, so the five entries describe
`AAAA, AAAa, AAaa, Aaaa, aaaa`. -/
noncomputable def zygoteFrequencies (x y z : ℝ) (k : Fin 5) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    if i.val + j.val = k.val then ![x, 2 * y, z] i * ![x, 2 * y, z] j else 0

/-- Gametic output of an autotetraploid zygote under random chromosome
segregation (no double reduction): each gamete receives two of the zygote's
four homologous chromosomes, all six pairs being equally likely. Row `k`
(`k = 0, …, 4` copies of `a`, that is `AAAA, AAAa, AAaa, Aaaa, aaaa`) gives the
proportions of the gametes `AA, Aa, aa`: `1, 0, 0`; `1/2, 1/2, 0`;
`1/6, 2/3, 1/6`; `0, 1/2, 1/2`; `0, 0, 1`. These are the tetraploid series of
Haldane's Table I. -/
noncomputable def segregation : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![1 / 6, 2 / 3, 1 / 6],
    ![0, 1 / 2, 1 / 2], ![0, 0, 1]]

/-- Approach to random-mating equilibrium in a large autotetraploid population
with two alleles at one locus. Gamete frequencies are `x n, 2 * y n, z n`;
random union and frequency-proportional pooling use Haldane's segregation table.
The disequilibrium `t n = (y n)^2 - x n * z n` decays by a factor of `1 / 3`
per generation, while both allele frequencies remain constant. The explicit
gamete frequencies converge to `p^2, 2 * p * (1 - p), (1 - p)^2`, where
`p = x 0 + y 0`. This parameterization includes both monomorphic endpoints.
The formulas using the finite allele ratio `u` require positive initial
frequency of allele `a`, namely `0 < y 0 + z 0`.

Source: J. B. S. Haldane, "Theoretical genetics of autopolyploids",
Journal of Genetics 22 (1930), 359–372, Table I on p. 360 and the rate of
approach on p. 365, https://doi.org/10.1007/BF02984197. -/
public theorem autotetraploid_equilibrium (x y z : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n)
    (h_normalized : ∀ n : ℕ, x n + 2 * y n + z n = 1)
    (h_pool : ∀ (n : ℕ) (j : Fin 3),
      ![x (n + 1), 2 * y (n + 1), z (n + 1)] j =
        ∑ k : Fin 5, zygoteFrequencies (x n) (y n) (z n) k * segregation k j) :
    let t : ℕ → ℝ := fun n => (y n) ^ 2 - x n * z n
    let p : ℝ := x 0 + y 0
    (∀ n : ℕ,
      zygoteFrequencies (x n) (y n) (z n) =
        ![(x n) ^ 2, 4 * x n * y n, 4 * (y n) ^ 2 + 2 * x n * z n,
          4 * y n * z n, (z n) ^ 2] ∧
      x (n + 1) = x n + (2 / 3 : ℝ) * t n ∧
      y (n + 1) = y n - (2 / 3 : ℝ) * t n ∧
      z (n + 1) = z n + (2 / 3 : ℝ) * t n ∧
      t (n + 1) = (1 / 3 : ℝ) * t n ∧
      t n = (1 / 3 : ℝ) ^ n * t 0 ∧
      x n + y n = x 0 + y 0 ∧
      y n + z n = y 0 + z 0 ∧
      t n = y n - p * (1 - p) ∧
      x n = p ^ 2 - (1 / 3 : ℝ) ^ n * t 0 ∧
      y n = p * (1 - p) + (1 / 3 : ℝ) ^ n * t 0 ∧
      z n = (1 - p) ^ 2 - (1 / 3 : ℝ) ^ n * t 0) ∧
    Tendsto x atTop (nhds (p ^ 2)) ∧
    Tendsto y atTop (nhds (p * (1 - p))) ∧
    Tendsto z atTop (nhds ((1 - p) ^ 2)) ∧
    (∀ u : ℝ, 0 < y 0 + z 0 → u = (x 0 + y 0) / (y 0 + z 0) →
      ∀ n : ℕ,
        x n + y n = u / (u + 1) ∧
        y n + z n = 1 / (u + 1) ∧
        t n = y n - u / (u + 1) ^ 2 ∧
        x n = u ^ 2 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 ∧
        y n = u / (u + 1) ^ 2 + (1 / 3 : ℝ) ^ n * t 0 ∧
        z n = 1 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0) := by
  intro t p
  have _hn0 := h_nonneg 0
  have ht_eq : ∀ n, t n = (y n) ^ 2 - x n * z n := fun n => rfl
  have hp_eq : p = x 0 + y 0 := rfl
  have hZ : ∀ n : ℕ, zygoteFrequencies (x n) (y n) (z n) =
      ![(x n) ^ 2, 4 * x n * y n, 4 * (y n) ^ 2 + 2 * x n * z n,
        4 * y n * z n, (z n) ^ 2] := by
    intro n
    funext k
    fin_cases k <;> simp [zygoteFrequencies, Fin.sum_univ_three] <;> ring
  have hx_upd : ∀ n : ℕ, x (n + 1) = x n + (2 / 3 : ℝ) * t n := by
    intro n
    have h0 := h_pool n 0
    simp [Fin.sum_univ_five, hZ n, segregation] at h0
    rw [ht_eq n]
    linear_combination h0 + x n * h_normalized n
  have hy_upd : ∀ n : ℕ, y (n + 1) = y n - (2 / 3 : ℝ) * t n := by
    intro n
    have h1 := h_pool n 1
    simp [Fin.sum_univ_five, hZ n, segregation] at h1
    rw [ht_eq n]
    linear_combination (1 / 2 : ℝ) * h1 + y n * h_normalized n
  have hz_upd : ∀ n : ℕ, z (n + 1) = z n + (2 / 3 : ℝ) * t n := by
    intro n
    have h2 := h_pool n 2
    simp [Fin.sum_univ_five, hZ n, segregation] at h2
    rw [ht_eq n]
    linear_combination h2 + z n * h_normalized n
  have ht_upd : ∀ n : ℕ, t (n + 1) = (1 / 3 : ℝ) * t n := by
    intro n
    rw [ht_eq, ht_eq, hx_upd n, hy_upd n, hz_upd n]
    linear_combination (-(2 / 3 : ℝ)) * ((y n) ^ 2 - x n * z n) * h_normalized n
  have ht_closed : ∀ n : ℕ, t n = (1 / 3 : ℝ) ^ n * t 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ht_upd n, ih, pow_succ]
      ring
  have hxy : ∀ n : ℕ, x n + y n = x 0 + y 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hx_upd n, hy_upd n]
      linear_combination ih
  have hyz : ∀ n : ℕ, y n + z n = y 0 + z 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hy_upd n, hz_upd n]
      linear_combination ih
  have hq0 : y 0 + z 0 = 1 - p := by
    rw [hp_eq]
    linear_combination h_normalized 0
  have ht_eq2 : ∀ n : ℕ, t n = y n - p * (1 - p) := by
    intro n
    have hpx : x n = p - y n := by rw [hp_eq]; linear_combination hxy n
    have hqz : z n = (y 0 + z 0) - y n := by linear_combination hyz n
    rw [ht_eq, hpx, hqz, hq0]
    ring
  have hy_closed : ∀ n : ℕ, y n = p * (1 - p) + (1 / 3 : ℝ) ^ n * t 0 := by
    intro n
    linear_combination ht_closed n - ht_eq2 n
  have hx_closed : ∀ n : ℕ, x n = p ^ 2 - (1 / 3 : ℝ) ^ n * t 0 := by
    intro n
    have hpx : x n = p - y n := by rw [hp_eq]; linear_combination hxy n
    linear_combination hpx - hy_closed n
  have hz_closed : ∀ n : ℕ, z n = (1 - p) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 := by
    intro n
    have hqz : z n = (y 0 + z 0) - y n := by linear_combination hyz n
    linear_combination hqz + hq0 - hy_closed n
  have hpow : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n * t 0) atTop (nhds 0) := by
    simpa using hpow.mul_const (t 0)
  have hx_lim : Filter.Tendsto x atTop (nhds (p ^ 2)) := by
    have hsub : Filter.Tendsto (fun n : ℕ => p ^ 2 - (1 / 3 : ℝ) ^ n * t 0)
        atTop (nhds (p ^ 2 - 0)) := tendsto_const_nhds.sub hmul
    have heq : x = (fun n : ℕ => p ^ 2 - (1 / 3 : ℝ) ^ n * t 0) := funext hx_closed
    rw [heq]
    simpa using hsub
  have hy_lim : Filter.Tendsto y atTop (nhds (p * (1 - p))) := by
    have hadd : Filter.Tendsto (fun n : ℕ => p * (1 - p) + (1 / 3 : ℝ) ^ n * t 0)
        atTop (nhds (p * (1 - p) + 0)) := tendsto_const_nhds.add hmul
    have heq : y = (fun n : ℕ => p * (1 - p) + (1 / 3 : ℝ) ^ n * t 0) := funext hy_closed
    rw [heq]
    simpa using hadd
  have hz_lim : Filter.Tendsto z atTop (nhds ((1 - p) ^ 2)) := by
    have hsub : Filter.Tendsto (fun n : ℕ => (1 - p) ^ 2 - (1 / 3 : ℝ) ^ n * t 0)
        atTop (nhds ((1 - p) ^ 2 - 0)) := tendsto_const_nhds.sub hmul
    have heq : z = (fun n : ℕ => (1 - p) ^ 2 - (1 / 3 : ℝ) ^ n * t 0) := funext hz_closed
    rw [heq]
    simpa using hsub
  have hall : ∀ n : ℕ,
      zygoteFrequencies (x n) (y n) (z n) =
        ![(x n) ^ 2, 4 * x n * y n, 4 * (y n) ^ 2 + 2 * x n * z n,
          4 * y n * z n, (z n) ^ 2] ∧
      x (n + 1) = x n + (2 / 3 : ℝ) * t n ∧
      y (n + 1) = y n - (2 / 3 : ℝ) * t n ∧
      z (n + 1) = z n + (2 / 3 : ℝ) * t n ∧
      t (n + 1) = (1 / 3 : ℝ) * t n ∧
      t n = (1 / 3 : ℝ) ^ n * t 0 ∧
      x n + y n = x 0 + y 0 ∧
      y n + z n = y 0 + z 0 ∧
      t n = y n - p * (1 - p) ∧
      x n = p ^ 2 - (1 / 3 : ℝ) ^ n * t 0 ∧
      y n = p * (1 - p) + (1 / 3 : ℝ) ^ n * t 0 ∧
      z n = (1 - p) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 := by
    intro n
    exact ⟨hZ n, hx_upd n, hy_upd n, hz_upd n, ht_upd n, ht_closed n, hxy n, hyz n,
      ht_eq2 n, hx_closed n, hy_closed n, hz_closed n⟩
  have hu_all : ∀ u : ℝ, 0 < y 0 + z 0 → u = (x 0 + y 0) / (y 0 + z 0) →
      ∀ n : ℕ,
        x n + y n = u / (u + 1) ∧
        y n + z n = 1 / (u + 1) ∧
        t n = y n - u / (u + 1) ^ 2 ∧
        x n = u ^ 2 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 ∧
        y n = u / (u + 1) ^ 2 + (1 / 3 : ℝ) ^ n * t 0 ∧
        z n = 1 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 := by
    intro u hu_pos hu_def n
    have hq0_ne : y 0 + z 0 ≠ 0 := ne_of_gt hu_pos
    have hpq : x 0 + y 0 + (y 0 + z 0) = 1 := by linear_combination h_normalized 0
    have hu1_eq : u + 1 = 1 / (y 0 + z 0) := by
      rw [hu_def]
      field_simp
      linear_combination hpq
    have hu1_ne : u + 1 ≠ 0 := by
      rw [hu1_eq]
      exact one_div_ne_zero hq0_ne
    have hpu : x 0 + y 0 = u / (u + 1) := by
      rw [hu1_eq, hu_def]
      field_simp
    have hqu : y 0 + z 0 = 1 / (u + 1) := by
      rw [hu1_eq]
      field_simp
    have h1p : 1 - (x 0 + y 0) = y 0 + z 0 := by linear_combination -hpq
    have hp2 : p ^ 2 = u ^ 2 / (u + 1) ^ 2 := by
      rw [hp_eq, hpu]
      field_simp
    have hpq2 : p * (1 - p) = u / (u + 1) ^ 2 := by
      rw [hp_eq, h1p, hpu, hqu]
      field_simp
    have hq2 : (1 - p) ^ 2 = 1 / (u + 1) ^ 2 := by
      rw [hp_eq, h1p, hqu]
      field_simp
    have e1 : x n + y n = u / (u + 1) := by linear_combination hxy n + hpu
    have e2 : y n + z n = 1 / (u + 1) := by linear_combination hyz n + hqu
    have e3 : t n = y n - u / (u + 1) ^ 2 := by linear_combination ht_eq2 n - hpq2
    have e4 : x n = u ^ 2 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 := by
      linear_combination hx_closed n + hp2
    have e5 : y n = u / (u + 1) ^ 2 + (1 / 3 : ℝ) ^ n * t 0 := by
      linear_combination hy_closed n + hpq2
    have e6 : z n = 1 / (u + 1) ^ 2 - (1 / 3 : ℝ) ^ n * t 0 := by
      linear_combination hz_closed n + hq2
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  exact ⟨hall, hx_lim, hy_lim, hz_lim, hu_all⟩

end WantedExt.Biology.AutotetraploidEquilibriumWanted

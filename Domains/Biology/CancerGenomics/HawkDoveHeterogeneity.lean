/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvolutionaryGame
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hawk–dove games in heterogeneous tumours

A tumour of `n ≥ 2` cells is a population whose cells meet in random pairs and contest a
resource of value `v`; a fight costs the loser `c`, with `0 < v < c`. A cell that is aggressive
with probability `a` against an opponent aggressive with probability `b` has expected payoff
`u(a, b) = (v / 2) (1 - b) + (c / 2) (v / c - b) a` (Laruelle et al. 2023, Eq. (1)).

In a heterogeneous tumour the cells are of finitely many types, in proportions `x I` summing to
`1`. A cell recognizes the type of its opponent but not its own, so a strategy is a vector `α`
of aggression levels `α J ∈ [0, 1]`, one for each type `J` of opponent. A cell of type `I`
meets a cell of type `J` with probability `(n x J - 1[J = I]) / (n - 1)`, so against an
opponent strategy `β` it earns `U_I(α, β) = ∑ J, (n x J - 1[J = I]) / (n - 1) · u(α J, β I)`
(Eq. (3)), and a cell that does not know its own type maximizes the population average
`U(α, β) = ∑ I, x I · U_I(α, β)` (Eq. (4)). Evolutionary stability is Maynard Smith's condition
`MathlibExt.GameTheory.EvolutionaryGame.IsEvolutionarilyStable` for `U` on these strategies:
every other strategy earns strictly less against it, or as much against it and strictly less
against itself. This is the condition that `MathlibExt.Biology.Dynamics.Replicator.IsESS`
states for the mixed strategies of a matrix game, here on the cube `[0, 1]^types`.

## Main definitions

* `pairPayoff v c a b`: the hawk–dove payoff `u(a, b)` of Eq. (1).
* `meetProb n x I J`, `typePayoff`, `payoff`, `game`: the encounter probabilities, the type
  payoffs `U_I` of Eq. (3), the average payoff `U` of Eq. (4), and `U` on strategies with values
  in `unitInterval`.
* `aggressionGain v c n x β J`: the coefficient `f_J(β)` of `α J` in `U(α, β)`, Eq. (5).
* `xbarA n v c = (1 - v / c) (1 - 1 / n)` and `xbarE n v c = (v / c) (1 - 1 / n)`: the
  thresholds of the source.
* `twoTypeProportions xA = (x_A, 1 - x_A)` and `threeTypeProportions xA xE =
  (x_A, 1 - x_A - x_E, x_E)`; `alphaB2`, `alphaB3`, `alphaAHigh`: the aggression levels at the
  evolutionarily stable strategies; `bestOffPayoffTwo` and `bestOffPayoffThree`: the payoffs
  `U_A**` of Eq. (2) and `U_A***` of Eq. (7).

## Main results

* `isEvolutionarilyStable_pairPayoff_iff`: in a homogeneous population `v / c` is the unique
  evolutionarily stable strategy.
* `payoff_eq`: the expansion `U(α, β) = (v / 2) (1 - ∑ I, x I β I) + ∑ J, f_J(β) α J`, Eq. (5).
* `typePayoff_lt_typePayoff_iff`: when both cells use the same strategy, `U_J < U_I` if and only
  if `α I < α J` (Appendix B).
* `twoType_isEvolutionarilyStable_iff`, `alphaB2_xbarA`, `bestOffPayoffTwo_strictMonoOn`,
  `bestOffPayoffTwo_strictConvexOn`, `typePayoff_twoType_eq_bestOffPayoffTwo`: two types with
  `x_A < x̄_A`.
* `threeType_isEvolutionarilyStable_iff`, `threeType_exists_isEvolutionarilyStable_iff`,
  `typePayoff_threeType_eq_bestOffPayoffThree`, `bestOffPayoffThree_strictMonoOn`,
  `bestOffPayoffThree_strictAntiOn`: three types with `U_A > U_B > U_E` (Proposition 1).
* `threeType_isEvolutionarilyStable_high`, `twoType_isEvolutionarilyStable_high`,
  `typePayoff_threeType_eq_twoType`: for `x_A > x̄_A`, the evolutionarily stable strategy with
  `α_B = α_E = 1` reproduces the two-type game (Proposition 2).
* `bestOffPayoffThree_lt_bestOffPayoffTwo`, `typePayoff_threeType_lt_twoType`: the best-off
  type earns more with two types than with three (Proposition 3).
* `bestOffPayoff_twoType_vs_threeType`: all of the above together.

## Conventions

* Two types are indexed by `Fin 2`, with `0` the type A and `1` the type B; three types by
  `Fin 3`, with `0` the type A, `1` the type B and `2` the type E.
* "At least one cell of each type" is `1 ≤ n * x I`. The proportions are real numbers; the
  results use only these inequalities, so they need not be multiples of `1 / n`.
* With Lean's `t / 0 = 0`, `meetProb` is `0` when `n = 1` and `v / c = 0` when `c = 0`; every
  result assumes `n ≥ 2` and `0 < v < c`.

## References

* A. Laruelle, A. Rocha, C. Manini, J. I. López and E. Inarra, "Effects of heterogeneity on
  cancer: a game theory perspective", Bulletin of Mathematical Biology 85 (2023) 72,
  Eqs. (1)–(7), Propositions 1–3 and Appendices A–F, open access as PMC10279587,
  <https://doi.org/10.1007/s11538-023-01178-9>. Its two-type equilibrium and Eq. (2) restate
  E. Inarra and A. Laruelle, "Artificial distinction and real discrimination", Journal of
  Theoretical Biology 305 (2012) 110–117.
* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press (1982).
-/

@[expose] public section

open Finset MathlibExt.GameTheory

namespace Domains.Biology.CancerGenomics.HawkDoveHeterogeneity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Hawk–dove payoff.** The expected payoff of a cell that is aggressive with probability `a`
against an opponent aggressive with probability `b`, contesting a resource of value `v` with
fighting cost `c`: `u(a, b) = (v / 2) (1 - b) + (c / 2) (v / c - b) a`. Two aggressive cells
fight and each wins `v` with probability `1 / 2` at cost `c` to the loser, an aggressive cell
takes the resource from a passive one, and of two passive cells one withdraws, each with
probability `1 / 2`, and the other takes the resource. The formula is defined for all real
arguments; it is this expectation for `a, b ∈ [0, 1]` and `c > 0`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (1). -/
noncomputable def pairPayoff (v c a b : ℝ) : ℝ :=
  v / 2 * (1 - b) + c / 2 * (v / c - b) * a

/-- **Probability of meeting a type.** In a tumour of `n` cells with type proportions `x`, the
probability that a cell of type `I` meets a cell of type `J`, drawn uniformly from the other
`n - 1` cells: `(n x J - 1[J = I]) / (n - 1)`. It is a probability for `n ≥ 2` when every
`n x J` is the number of cells of type `J`; with Lean's `t / 0 = 0` it is `0` when `n = 1`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (3). -/
noncomputable def meetProb (n : ℕ) (x : ι → ℝ) (I J : ι) : ℝ :=
  ((n : ℝ) * x J - if J = I then 1 else 0) / ((n : ℝ) - 1)

/-- **Expected payoff of a type.** The expected payoff `U_I` of a cell of type `I` that uses the
strategy `α` (aggression `α J` toward a cell of type `J`) against opponents using `β`, in a
tumour of `n` cells with type proportions `x`:
`U_I(α, β) = ∑ J, (n x J - 1[J = I]) / (n - 1) · u(α J, β I)`, where `u` is `pairPayoff v c`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (3). -/
noncomputable def typePayoff (v c : ℝ) (n : ℕ) (x α β : ι → ℝ) (I : ι) : ℝ :=
  ∑ J, meetProb n x I J * pairPayoff v c (α J) (β I)

/-- **Expected payoff of a cell of unknown type.** The expected payoff of a cell that does not
know its own type, using the strategy `α` against opponents using `β`, in a tumour of `n` cells
with type proportions `x`: `U(α, β) = ∑ I, x I · U_I(α, β)`, where `U_I` is `typePayoff`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (4). -/
noncomputable def payoff (v c : ℝ) (n : ℕ) (x α β : ι → ℝ) : ℝ :=
  ∑ I, x I * typePayoff v c n x α β I

/-- **The heterogeneous hawk–dove game.** The payoff `U(α, β)` of `payoff v c n x` on strategies
`α, β : ι → unitInterval`, which give the probability of aggression toward each type.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eqs. (3)–(4). -/
noncomputable def game (v c : ℝ) (n : ℕ) (x : ι → ℝ) (α β : ι → unitInterval) : ℝ :=
  payoff v c n x (fun i => (α i : ℝ)) (fun i => (β i : ℝ))

/-- **Gain from aggression toward a type.** For opponents using `β`,
`f_J(β) = (c / 2) (n x J / (n - 1)) (v / c (1 - 1 / n) - ∑ K, x K β K + β J / n)`, the function
`f_J` of Eq. (5) of the source. With Lean's `t / 0 = 0` it is `0` when `n = 1`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (5). -/
noncomputable def aggressionGain (v c : ℝ) (n : ℕ) (x β : ι → ℝ) (J : ι) : ℝ :=
  c / 2 * ((n : ℝ) * x J / ((n : ℝ) - 1)) *
    (v / c * (1 - 1 / (n : ℝ)) - ∑ K, x K * β K + β J / (n : ℝ))

/-- **Threshold for the best-off type.** `x̄_A = (1 - v / c) (1 - 1 / n)`, the threshold on the
proportion `x_A` of type A in Eq. (2) of the source. With Lean's `t / 0 = 0`, `v / c` is `0`
when `c = 0` and `1 / n` is `0` when `n = 0`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (2). -/
noncomputable def xbarA (n : ℕ) (v c : ℝ) : ℝ := (1 - v / c) * (1 - 1 / (n : ℝ))

/-- **Threshold for the worst-off type.** `x̄_E = (v / c) (1 - 1 / n)`, the threshold on the
proportion `x_E` of type E in Proposition 1 of the source. With Lean's `t / 0 = 0`, `v / c` is
`0` when `c = 0` and `1 / n` is `0` when `n = 0`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 1. -/
noncomputable def xbarE (n : ℕ) (v c : ℝ) : ℝ := v / c * (1 - 1 / (n : ℝ))

/-- **Proportions of a two-type tumour.** The type proportions `(x_A, 1 - x_A)` of a tumour of
A-cells and B-cells, with `0` the type A and `1` the type B.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, 2-type population game. -/
def twoTypeProportions (xA : ℝ) : Fin 2 → ℝ := ![xA, 1 - xA]

/-- **Proportions of a three-type tumour.** The type proportions `(x_A, 1 - x_A - x_E, x_E)` of a
tumour of A-cells, B-cells and E-cells, with `0` the type A, `1` the type B and `2` the type E.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, 3-type population game. -/
def threeTypeProportions (xA xE : ℝ) : Fin 3 → ℝ := ![xA, 1 - xA - xE, xE]

/-- **Aggression on B with two types.** `α_B = ((n - 1) / (n - n x_A - 1)) (v / c)`, the
aggression on type B in the display before Eq. (2) of the source. With Lean's `t / 0 = 0` it is
`0` when `n - n x_A - 1 = 0` or `c = 0`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, the display before Eq. (2). -/
noncomputable def alphaB2 (n : ℕ) (v c xA : ℝ) : ℝ :=
  ((n : ℝ) - 1) / ((n : ℝ) - n * xA - 1) * (v / c)

/-- **Aggression on B with three types.** `α_B = ((n - 1) v / c - n x_E) / (n - n x_A - n x_E - 1)`,
the aggression on type B of Eq. (6) of the source, for types A, B, E in proportions `x_A`,
`1 - x_A - x_E` and `x_E`. With Lean's `t / 0 = 0` it is `0` when `n - n x_A - n x_E - 1 = 0`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (6). -/
noncomputable def alphaB3 (n : ℕ) (v c xA xE : ℝ) : ℝ :=
  (((n : ℝ) - 1) * v / c - n * xE) / ((n : ℝ) - n * xA - n * xE - 1)

/-- **Aggression on A above the threshold.** The aggression on type A at the evolutionarily
stable strategies `(α_A, 1)` of the two-type game and `(α_A, 1, 1)` of the three-type game for
`x_A > x̄_A`: `α_A = 0` if `x_A ≤ x̄_A + 1 / n`, and
`α_A = ((n - 1) v / c - n (1 - x_A)) / (n x_A - 1)` otherwise. The source states the two cases
with `x_A < x̄_A + 1 / n` and `x_A > x̄_A + 1 / n`; both formulas give `0` at
`x_A = x̄_A + 1 / n`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
the displays before Eq. (2) and in Proposition 2. -/
noncomputable def alphaAHigh (n : ℕ) (v c xA : ℝ) : ℝ :=
  if xA ≤ xbarA n v c + 1 / (n : ℝ) then 0
  else (((n : ℝ) - 1) * v / c - n * (1 - xA)) / (n * xA - 1)

/-- **Best-off payoff with two types.** The function
`U_A**(x_A) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A) - 1) / (n - n x_A - 1)`, the
first case of Eq. (2) of the source. It is defined for all real `x_A`; with Lean's `t / 0 = 0`
its last term is `0` when `n - n x_A - 1 = 0`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (2), first case. -/
noncomputable def bestOffPayoffTwo (n : ℕ) (v c xA : ℝ) : ℝ :=
  v / 2 * (1 - v / c) + v ^ 2 / (2 * c) * ((2 * (n : ℝ) * (1 - xA) - 1) / ((n : ℝ) - n * xA - 1))

/-- **Best-off payoff with three types.** The function
`U_A***(x_A, x_E) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A - x_E) - 1) / D -
(v / 2) n x_E / (D (n - 1))` with `D = n - n x_A - n x_E - 1`, Eq. (7) of the source. It is
defined for all real `x_A`, `x_E`; with Lean's `t / 0 = 0` both fractions are `0` when `D = 0`,
and the last one is `0` when `n = 1`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (7). -/
noncomputable def bestOffPayoffThree (n : ℕ) (v c xA xE : ℝ) : ℝ :=
  v / 2 * (1 - v / c) +
      v ^ 2 / (2 * c) * ((2 * (n : ℝ) * (1 - xA - xE) - 1) / ((n : ℝ) - n * xA - n * xE - 1)) -
    v / 2 * ((n : ℝ) * xE / (((n : ℝ) - n * xA - n * xE - 1) * ((n : ℝ) - 1)))

variable {v c : ℝ} {n : ℕ} {x : ι → ℝ}

/- `n - 1` is positive for `n ≥ 2`. -/
theorem cast_sub_one_pos (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/- Sums of the four shapes the payoffs take. -/
omit [DecidableEq ι] in
theorem sum_lin (x α β : ι → ℝ) (a b d e : ℝ) :
    ∑ I, (a * x I + b * (x I * α I) + d * (x I * β I) + e * (x I * (β I * α I))) =
      a * ∑ I, x I + b * ∑ I, x I * α I + d * ∑ I, x I * β I + e * ∑ I, x I * (β I * α I) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/- The payoff of a type in closed form. -/
theorem typePayoff_eq (hn : 2 ≤ n) (hc : c ≠ 0) (hx : ∑ J, x J = 1) (α β : ι → ℝ) (I : ι) :
    typePayoff v c n x α β I = v / 2 * (1 - β I) +
      (v - c * β I) / 2 * (((n : ℝ) * ∑ J, x J * α J - α I) / ((n : ℝ) - 1)) := by
  have hn1 := (cast_sub_one_pos hn).ne'
  have key : ∀ J, meetProb n x I J * pairPayoff v c (α J) (β I) =
      ((n : ℝ) / ((n : ℝ) - 1) * (v / 2 * (1 - β I))) * x J +
        ((n : ℝ) / ((n : ℝ) - 1) * ((v - c * β I) / 2)) * (x J * α J) -
          if J = I then (v / 2 * (1 - β I) + (v - c * β I) / 2 * α I) / ((n : ℝ) - 1) else 0 := by
    intro J
    unfold meetProb pairPayoff
    split_ifs with h
    · subst h; field_simp
    · field_simp; ring
  unfold typePayoff
  rw [Finset.sum_congr rfl fun J _ => key J, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ← Finset.mul_sum, ← Finset.mul_sum, hx]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp
  ring

/- The difference of two type payoffs when both cells use the same strategy (Appendix B). -/
theorem typePayoff_sub_typePayoff (hn : 2 ≤ n) (hc : c ≠ 0) (hx : ∑ K, x K = 1) (α : ι → ℝ)
    (I J : ι) :
    typePayoff v c n x α α I - typePayoff v c n x α α J =
      (α J - α I) / (2 * ((n : ℝ) - 1)) *
        ((n : ℝ) * v + c * ((n : ℝ) * ∑ K, x K * α K - α I - α J)) := by
  have hn1 := (cast_sub_one_pos hn).ne'
  rw [typePayoff_eq hn hc hx, typePayoff_eq hn hc hx]
  field_simp
  ring

/-- **The best-off type is the least attacked.** In a tumour of `n ≥ 2` cells with
nonnegative type proportions `x` summing to `1`, at least one cell of each of the distinct types
`I` and `J` (`1 ≤ n x I`, `1 ≤ n x J`), resource value `v > 0` and fighting cost `c > 0`, when
both cells use the same strategy `α` with values in `[0, 1]` the type `I` earns strictly more
than the type `J`, `U_J(α, α) < U_I(α, α)`, if and only if it receives strictly less aggression,
`α I < α J`. It rests on `U_I - U_J = (α J - α I) / (2 (n - 1)) · (n v + c (n ∑ K, x K α K -
α I - α J))`, whose last factor is positive.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Appendix B. -/
theorem typePayoff_lt_typePayoff_iff (hn : 2 ≤ n) (hv : 0 < v) (hc : 0 < c)
    (hx : ∑ K, x K = 1) (hx0 : ∀ K, 0 ≤ x K) {I J : ι} (hIJ : I ≠ J) (hI : 1 ≤ (n : ℝ) * x I)
    (hJ : 1 ≤ (n : ℝ) * x J) (α : ι → unitInterval) :
    typePayoff v c n x (fun i => (α i : ℝ)) (fun i => (α i : ℝ)) J <
        typePayoff v c n x (fun i => (α i : ℝ)) (fun i => (α i : ℝ)) I ↔
      (α I : ℝ) < α J := by
  have hn1 := cast_sub_one_pos hn
  have hpair : x I * (α I : ℝ) + x J * α J ≤ ∑ K, x K * (α K : ℝ) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {I, J})
      (f := fun K => x K * (α K : ℝ)) (Finset.subset_univ _)
      (fun K _ _ => mul_nonneg (hx0 K) (α K).2.1)
    rwa [Finset.sum_pair hIJ] at this
  have h0 : 0 ≤ (n : ℝ) * ∑ K, x K * (α K : ℝ) - α I - α J := by
    nlinarith [mul_nonneg (sub_nonneg.2 hI) (α I).2.1, mul_nonneg (sub_nonneg.2 hJ) (α J).2.1,
      mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg (α := ℝ) n)]
  have hbr : 0 < (n : ℝ) * v + c * ((n : ℝ) * ∑ K, x K * (α K : ℝ) - α I - α J) := by
    have : (0 : ℝ) < n := by linarith
    positivity
  rw [← sub_pos, typePayoff_sub_typePayoff hn hc.ne' hx, mul_pos_iff_of_pos_right hbr,
    div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- **The payoff is affine in the cell's own strategy.** For `n ≥ 2`, `c ≠ 0` and type
proportions `x` summing to `1`, the payoff of a cell of unknown type using `α` against `β` is
`U(α, β) = (v / 2) (1 - ∑ K, x K β K) + ∑ J, f_J(β) α J`, where `f_J` is `aggressionGain`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (5). -/
theorem payoff_eq (hn : 2 ≤ n) (hc : c ≠ 0) (hx : ∑ K, x K = 1) (α β : ι → ℝ) :
    payoff v c n x α β =
      v / 2 * (1 - ∑ K, x K * β K) + ∑ J, aggressionGain v c n x β J * α J := by
  have hn1 := (cast_sub_one_pos hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  calc payoff v c n x α β
      = ∑ I, ((v / 2 + (n : ℝ) * (∑ K, x K * α K) * v / (2 * ((n : ℝ) - 1))) * x I +
          (-v / (2 * ((n : ℝ) - 1))) * (x I * α I) +
          (-v / 2 - (n : ℝ) * (∑ K, x K * α K) * c / (2 * ((n : ℝ) - 1))) *
            (x I * β I) +
          (c / (2 * ((n : ℝ) - 1))) * (x I * (β I * α I))) := by
        unfold payoff
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [typePayoff_eq hn hc hx]
        field_simp
        ring
    _ = v / 2 * (1 - ∑ K, x K * β K) +
        ∑ J, (0 * x J +
          (((n : ℝ) * (v * (1 - 1 / (n : ℝ))) - (n : ℝ) * c * ∑ K, x K * β K) /
            (2 * ((n : ℝ) - 1))) * (x J * α J) + 0 * (x J * β J) +
          (c / (2 * ((n : ℝ) - 1))) * (x J * (β J * α J))) := by
        rw [sum_lin, sum_lin, hx]
        field_simp
        ring
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun J _ => ?_
        unfold aggressionGain
        field_simp
        ring

/- The gain from aggression changes linearly with the opponent's aggression toward the type. -/
omit [DecidableEq ι] in
theorem aggressionGain_sub_of_eq (a b : ι → ℝ) (K : ι) (hab : ∀ J, J ≠ K → a J = b J) :
    aggressionGain v c n x a K - aggressionGain v c n x b K =
      c / 2 * ((n : ℝ) * x K / ((n : ℝ) - 1)) * ((1 / (n : ℝ) - x K) * (a K - b K)) := by
  have hS : ∑ L, x L * a L - ∑ L, x L * b L = x K * (a K - b K) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single K]
    · ring
    · intro L _ hL; rw [hab L hL]; ring
    · intro h; exact absurd (Finset.mem_univ K) h
  unfold aggressionGain
  rw [← mul_sub]
  congr 1
  linear_combination (-1 : ℝ) * hS

/- Payoff differences against a fixed opponent. -/
theorem game_sub_game (hn : 2 ≤ n) (hc : c ≠ 0) (hx : ∑ K, x K = 1)
    (α α' β : ι → unitInterval) :
    game v c n x α β - game v c n x α' β =
      ∑ J, aggressionGain v c n x (fun i => (β i : ℝ)) J * ((α J : ℝ) - α' J) := by
  unfold game
  rw [payoff_eq hn hc hx, payoff_eq hn hc hx, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

/- Payoff differences between strategies that differ only in the aggression toward one type. -/
theorem game_sub_game_of_eq (hn : 2 ≤ n) (hc : c ≠ 0) (hx : ∑ K, x K = 1)
    (s t : ι → unitInterval) (K : ι) (hts : ∀ J, J ≠ K → (t J : ℝ) = s J) :
    game v c n x t s - game v c n x s s =
        aggressionGain v c n x (fun i => (s i : ℝ)) K * ((t K : ℝ) - s K) ∧
      game v c n x s t - game v c n x t t =
        (aggressionGain v c n x (fun i => (s i : ℝ)) K +
          c / 2 * ((n : ℝ) * x K / ((n : ℝ) - 1)) * ((1 / (n : ℝ) - x K) * ((t K : ℝ) - s K))) *
          ((s K : ℝ) - t K) := by
  have single : ∀ f : ι → ℝ, ∀ a b : ι → unitInterval, (∀ J, J ≠ K → (a J : ℝ) = b J) →
      ∑ J, f J * ((a J : ℝ) - b J) = f K * ((a K : ℝ) - b K) := by
    intro f a b hab
    rw [Finset.sum_eq_single K]
    · intro J _ hJ; rw [hab J hJ, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ K) h
  refine ⟨by rw [game_sub_game hn hc hx, single _ _ _ hts], ?_⟩
  rw [game_sub_game hn hc hx, single _ _ _ fun J hJ => (hts J hJ).symm]
  congr 1
  linear_combination aggressionGain_sub_of_eq (v := v) (c := c) (n := n) (x := x)
    (fun i => (t i : ℝ)) (fun i => (s i : ℝ)) K hts

/- A sufficient condition for evolutionary stability: every type but `K` is attacked fully
where aggression gains and not at all where it loses, and `K` either is too, or is a type on
which aggression neither gains nor loses and that has more than one cell. -/
theorem isEvolutionarilyStable_of_aggressionGain (hn : 2 ≤ n) (hc : 0 < c)
    (hx : ∑ K, x K = 1) (s : ι → unitInterval) (K : ι)
    (hs : ∀ J, J ≠ K →
      (aggressionGain v c n x (fun i => (s i : ℝ)) J < 0 ∧ (s J : ℝ) = 0) ∨
        (0 < aggressionGain v c n x (fun i => (s i : ℝ)) J ∧ (s J : ℝ) = 1))
    (hK : (aggressionGain v c n x (fun i => (s i : ℝ)) K < 0 ∧ (s K : ℝ) = 0) ∨
      (0 < aggressionGain v c n x (fun i => (s i : ℝ)) K ∧ (s K : ℝ) = 1) ∨
      (aggressionGain v c n x (fun i => (s i : ℝ)) K = 0 ∧ 1 < (n : ℝ) * x K)) :
    EvolutionaryGame.IsEvolutionarilyStable (game v c n x) s := by
  intro t hts
  have strict : ∀ J, ((aggressionGain v c n x (fun i => (s i : ℝ)) J < 0 ∧ (s J : ℝ) = 0) ∨
      (0 < aggressionGain v c n x (fun i => (s i : ℝ)) J ∧ (s J : ℝ) = 1)) →
      aggressionGain v c n x (fun i => (s i : ℝ)) J * ((t J : ℝ) - s J) ≤ 0 := by
    rintro J (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h2]; nlinarith [(t J).2.1]
    · rw [h2]; nlinarith [(t J).2.2]
  have hterm : ∀ J, aggressionGain v c n x (fun i => (s i : ℝ)) J * ((t J : ℝ) - s J) ≤ 0 := by
    intro J
    by_cases hJ : J = K
    · subst hJ
      rcases hK with h | h | ⟨h1, -⟩
      · exact strict J (Or.inl h)
      · exact strict J (Or.inr h)
      · rw [h1, zero_mul]
    · exact strict J (hs J hJ)
  have hΔ := game_sub_game (v := v) hn hc.ne' hx t s s
  rcases (Finset.sum_nonpos fun J _ => hterm J).lt_or_eq with hlt | heq
  · left; linarith
  · have hz := (Finset.sum_eq_zero_iff_of_nonpos fun J _ => hterm J).1 heq
    have hoff : ∀ J, J ≠ K → (t J : ℝ) = s J := by
      intro J hJ
      have h0 := hz J (Finset.mem_univ J)
      rcases hs J hJ with ⟨h1, -⟩ | ⟨h1, -⟩
      · have := (mul_eq_zero.1 h0).resolve_left h1.ne; linarith
      · have := (mul_eq_zero.1 h0).resolve_left h1.ne'; linarith
    have hKne : (t K : ℝ) ≠ s K := by
      intro h; apply hts; funext J; apply Subtype.ext
      by_cases hJ : J = K
      · subst hJ; exact h
      · exact hoff J hJ
    have hzK := hz K (Finset.mem_univ K)
    rcases hK with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, hxK⟩
    · exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 hzK).resolve_left h1.ne)) hKne
    · exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 hzK).resolve_left h1.ne')) hKne
    · right
      refine ⟨by linarith, ?_⟩
      have h2 := (game_sub_game_of_eq (v := v) hn hc.ne' hx s t K hoff).2
      rw [h1, zero_add] at h2
      have hn1 := cast_sub_one_pos hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hxK0 : 0 < x K := by
        by_contra hneg
        push Not at hneg
        nlinarith
      have hd : 0 < ((t K : ℝ) - s K) ^ 2 := by
        have := sub_ne_zero.2 hKne
        positivity
      have hk : 0 < c / 2 * ((n : ℝ) * x K / ((n : ℝ) - 1)) := by positivity
      have hq : 0 < x K - 1 / (n : ℝ) := by
        rw [sub_pos, div_lt_iff₀ hn0]; linarith
      nlinarith [mul_pos (mul_pos hk hq) hd]

/- An evolutionarily stable strategy is a best response to itself. -/
theorem game_le_of_isEvolutionarilyStable {s : ι → unitInterval}
    (h : EvolutionaryGame.IsEvolutionarilyStable (game v c n x) s) (t : ι → unitInterval) :
    game v c n x t s ≤ game v c n x s s := by
  by_cases hts : t = s
  · rw [hts]
  · rcases h t hts with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le

/- At an evolutionarily stable strategy, a type on which aggression gains is fully attacked, and a
type on which it loses is not attacked. -/
theorem coord_eq_of_isEvolutionarilyStable (hn : 2 ≤ n) (hc : c ≠ 0) (hx : ∑ K, x K = 1)
    {s : ι → unitInterval} (h : EvolutionaryGame.IsEvolutionarilyStable (game v c n x) s) (J : ι) :
    (0 < aggressionGain v c n x (fun i => (s i : ℝ)) J → (s J : ℝ) = 1) ∧
      (aggressionGain v c n x (fun i => (s i : ℝ)) J < 0 → (s J : ℝ) = 0) := by
  have upd : ∀ γ : unitInterval,
      aggressionGain v c n x (fun i => (s i : ℝ)) J * ((γ : ℝ) - s J) ≤ 0 := fun γ => by
      have h1 := (game_sub_game_of_eq (v := v) hn hc hx s (Function.update s J γ) J
        fun L hL => by rw [Function.update_of_ne hL]).1
      rw [Function.update_self] at h1
      linarith [game_le_of_isEvolutionarilyStable h (Function.update s J γ)]
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have := upd ⟨1, zero_le_one, le_rfl⟩
    have h1 : (1 : ℝ) - s J ≤ 0 := by
      by_contra hc'; push Not at hc'; nlinarith
    linarith [(s J).2.2]
  · have := upd ⟨0, le_rfl, zero_le_one⟩
    have h1 : (0 : ℝ) - s J ≥ 0 := by
      by_contra hc'; push Not at hc'; nlinarith
    linarith [(s J).2.1]

/- At an evolutionarily stable strategy, a type on which aggression neither gains nor loses has
more than one cell. -/
theorem one_lt_of_isEvolutionarilyStable (hn : 2 ≤ n) (hc : 0 < c) (hx : ∑ K, x K = 1)
    {s : ι → unitInterval} (h : EvolutionaryGame.IsEvolutionarilyStable (game v c n x) s) {K : ι}
    (hK : aggressionGain v c n x (fun i => (s i : ℝ)) K = 0) (hxK : 0 < x K) :
    1 < (n : ℝ) * x K := by
  obtain ⟨γ, hγ⟩ : ∃ γ : unitInterval, (γ : ℝ) ≠ s K := by
    by_cases h0 : (s K : ℝ) = 0
    · exact ⟨⟨1, zero_le_one, le_rfl⟩, by simp [h0]⟩
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, fun e => h0 (by simpa using e.symm)⟩
  have hts : Function.update s K γ ≠ s := by
    intro e; apply hγ; have := congrArg (fun f => (f K : ℝ)) e; simpa using this
  have hd := game_sub_game_of_eq (v := v) hn hc.ne' hx s (Function.update s K γ) K
    fun L hL => by rw [Function.update_of_ne hL]
  simp only [Function.update_self, hK, zero_mul, zero_add] at hd
  rcases h _ hts with h1 | ⟨-, h1⟩
  · linarith [hd.1]
  · have hn1 := cast_sub_one_pos hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hk : 0 < c / 2 * ((n : ℝ) * x K / ((n : ℝ) - 1)) := by positivity
    have hsq : 0 < ((γ : ℝ) - s K) ^ 2 := by
      have := sub_ne_zero.2 hγ
      positivity
    have hpos : 0 < c / 2 * ((n : ℝ) * x K / ((n : ℝ) - 1)) *
        ((1 / (n : ℝ) - x K) * ((γ : ℝ) - s K)) * ((s K : ℝ) - γ) := by linarith [hd.2]
    have hq : 0 < x K - 1 / (n : ℝ) := by
      by_contra hq; push Not at hq
      nlinarith [mul_nonneg hk.le (mul_nonneg (sub_nonneg.2 hq) hsq.le)]
    rw [sub_pos, div_lt_iff₀ hn0] at hq
    linarith

/-! ### The homogeneous population -/

/- **Homogeneous hawk–dove game.** For a resource of value `v > 0` and a fighting cost `c > v`,
the aggression level `α ∈ [0, 1]` is an evolutionarily stable strategy of the game with payoff
`u(a, b) = (v / 2) (1 - b) + (c / 2) (v / c - b) a` if and only if `α = v / c`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, homogeneous population, citing Maynard Smith (1982). -/
theorem isEvolutionarilyStable_pairPayoff_iff (hv : 0 < v) (hvc : v < c) (α : unitInterval) :
    EvolutionaryGame.IsEvolutionarilyStable (fun a b : unitInterval => pairPayoff v c a b) α ↔
      (α : ℝ) = v / c := by
  have hc : 0 < c := hv.trans hvc
  have hr0 : 0 < v / c := div_pos hv hc
  have hr1 : v / c < 1 := (div_lt_one hc).2 hvc
  have hd : ∀ a a' b : ℝ,
      pairPayoff v c a b - pairPayoff v c a' b = c / 2 * (v / c - b) * (a - a') :=
    fun a a' b => by unfold pairPayoff; ring
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (⟨1, zero_le_one, le_rfl⟩ : unitInterval) ≠ α := fun e => by
        have := congrArg Subtype.val e; simp only at this; linarith
      have key := hd 1 α α
      have hpos : 0 < c / 2 * (v / c - α) * (1 - α) := by
        have : 0 < v / c - α := by linarith
        have : 0 < 1 - (α : ℝ) := by linarith
        positivity
      rcases h _ h1 with h2 | ⟨h2, -⟩ <;> simp only at h2 <;> linarith
    · have h1 : (⟨0, le_rfl, zero_le_one⟩ : unitInterval) ≠ α := fun e => by
        have := congrArg Subtype.val e; simp only at this; linarith
      have key := hd 0 α α
      have hpos : 0 < c / 2 * (v / c - α) * (0 - α) := by
        have h1 : 0 < (α : ℝ) - v / c := by linarith
        have h2 : 0 < (α : ℝ) := by linarith
        have e : c / 2 * (v / c - α) * (0 - α) = c / 2 * (((α : ℝ) - v / c) * α) := by ring
        rw [e]; positivity
      rcases h _ h1 with h2 | ⟨h2, -⟩ <;> simp only at h2 <;> linarith
  · intro h t ht
    have htα : (t : ℝ) - α ≠ 0 := sub_ne_zero.2 fun e => ht (Subtype.ext e)
    right
    refine ⟨?_, ?_⟩
    · have := hd t α α
      have h0 : v / c - (α : ℝ) = 0 := by rw [h, sub_self]
      rw [h0, mul_zero, zero_mul] at this
      exact sub_eq_zero.1 this
    · have := hd α t t
      have e : c / 2 * (v / c - t) * ((α : ℝ) - t) = c / 2 * (((α : ℝ) - t) ^ 2) := by
        rw [h]; ring
      have hsq : 0 < c / 2 * (((α : ℝ) - t) ^ 2) := by
        have : (α : ℝ) - t ≠ 0 := fun e' => htα (by linarith)
        positivity
      change pairPayoff v c t t < pairPayoff v c α t
      linarith

/-! ### Thresholds and proportions -/

/- The thresholds times `n`. -/
theorem n_mul_xbarA (hn : 2 ≤ n) : (n : ℝ) * xbarA n v c = ((n : ℝ) - 1) * (1 - v / c) := by
  have : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  unfold xbarA; field_simp

theorem n_mul_xbarE (hn : 2 ≤ n) : (n : ℝ) * xbarE n v c = ((n : ℝ) - 1) * (v / c) := by
  have : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  unfold xbarE; field_simp

@[simp] theorem twoTypeProportions_zero (xA : ℝ) : twoTypeProportions xA 0 = xA := rfl
@[simp] theorem twoTypeProportions_one (xA : ℝ) : twoTypeProportions xA 1 = 1 - xA := rfl
@[simp] theorem threeTypeProportions_zero (xA xE : ℝ) : threeTypeProportions xA xE 0 = xA := rfl
@[simp] theorem threeTypeProportions_one (xA xE : ℝ) :
    threeTypeProportions xA xE 1 = 1 - xA - xE := rfl
@[simp] theorem threeTypeProportions_two (xA xE : ℝ) : threeTypeProportions xA xE 2 = xE := rfl

theorem sum_twoTypeProportions (xA : ℝ) : ∑ K, twoTypeProportions xA K = 1 := by
  rw [Fin.sum_univ_two]; simp

theorem sum_threeTypeProportions (xA xE : ℝ) : ∑ K, threeTypeProportions xA xE K = 1 := by
  rw [Fin.sum_univ_three]; simp; ring

theorem aggressionGain_two (xA : ℝ) (b : Fin 2 → ℝ) (J : Fin 2) :
    aggressionGain v c n (twoTypeProportions xA) b J =
      c / 2 * ((n : ℝ) * twoTypeProportions xA J / ((n : ℝ) - 1)) *
        (v / c * (1 - 1 / (n : ℝ)) - (xA * b 0 + (1 - xA) * b 1) + b J / n) := by
  unfold aggressionGain; rw [Fin.sum_univ_two]; simp

theorem aggressionGain_three (xA xE : ℝ) (b : Fin 3 → ℝ) (J : Fin 3) :
    aggressionGain v c n (threeTypeProportions xA xE) b J =
      c / 2 * ((n : ℝ) * threeTypeProportions xA xE J / ((n : ℝ) - 1)) *
        (v / c * (1 - 1 / (n : ℝ)) - (xA * b 0 + (1 - xA - xE) * b 1 + xE * b 2) + b J / n) := by
  unfold aggressionGain; rw [Fin.sum_univ_three]; simp

/-! ### Three types, `U_A > U_B > U_E` -/

/-- **Three types: the evolutionarily stable strategy with `U_A > U_B > U_E`.** In a tumour of
`n ≥ 2` cells of types A, B, E in proportions `x_A`, `x_B = 1 - x_A - x_E`, `x_E`, with at least
one cell of each type (`1 ≤ n x_A`, `1 ≤ n x_B`, `1 ≤ n x_E`), resource value `v > 0` and fighting
cost `c > v`, a strategy `α = (α_A, α_B, α_E)` with values in `[0, 1]` is an evolutionarily stable
strategy with `U_A > U_B > U_E` at `(α, α)` if and only if `x_A < x̄_A`, `x_E < x̄_E` and
`α = (0, ((n - 1) v / c - n x_E) / (n - n x_A - n x_E - 1), 1)`. Here
`x̄_A = (1 - v / c) (1 - 1 / n)` and `x̄_E = (v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 1 and Eq. (6), proved in Appendices B and C. -/
theorem threeType_isEvolutionarilyStable_iff (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA xE : ℝ}
    (hA : 1 ≤ (n : ℝ) * xA) (hB : 1 ≤ (n : ℝ) * (1 - xA - xE)) (hE : 1 ≤ (n : ℝ) * xE)
    (s : Fin 3 → unitInterval) :
    (EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 2 <
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
            (fun i => (s i : ℝ)) 1 ∧
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 <
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
            (fun i => (s i : ℝ)) 0) ↔
      xA < xbarA n v c ∧ xE < xbarE n v c ∧
        (s 0 : ℝ) = 0 ∧ (s 1 : ℝ) = alphaB3 n v c xA xE ∧ (s 2 : ℝ) = 1 := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < v / c := div_pos hv hc
  have hr1 : v / c < 1 := (div_lt_one hc).2 hvc
  have hx := sum_threeTypeProportions xA xE
  have hxA0 : 0 < xA := by nlinarith
  have hxB0 : 0 < 1 - xA - xE := by nlinarith
  have hxE0 : 0 < xE := by nlinarith
  have hx0 : ∀ K, 0 ≤ threeTypeProportions xA xE K := by
    intro K; fin_cases K <;> simp <;> linarith
  have hnx : ∀ K, 1 ≤ (n : ℝ) * threeTypeProportions xA xE K := by
    intro K; fin_cases K <;> simpa
  have hA' := n_mul_xbarA (v := v) (c := c) hn
  have hE' := n_mul_xbarE (v := v) (c := c) hn
  have hk0 : 0 < c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) := by positivity
  have hk1 : 0 < c / 2 * ((n : ℝ) * (1 - xA - xE) / ((n : ℝ) - 1)) := by positivity
  have hk2 : 0 < c / 2 * ((n : ℝ) * xE / ((n : ℝ) - 1)) := by positivity
  obtain ⟨g0, hg0, f0⟩ : ∃ g, g = v / c * (1 - 1 / (n : ℝ)) -
      (xA * (s 0 : ℝ) + (1 - xA - xE) * s 1 + xE * s 2) + (s 0 : ℝ) / n ∧
      aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 0 =
        c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) * g :=
    ⟨_, rfl, by rw [aggressionGain_three]; simp⟩
  obtain ⟨g1, hg1, f1⟩ : ∃ g, g = v / c * (1 - 1 / (n : ℝ)) -
      (xA * (s 0 : ℝ) + (1 - xA - xE) * s 1 + xE * s 2) + (s 1 : ℝ) / n ∧
      aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 1 =
        c / 2 * ((n : ℝ) * (1 - xA - xE) / ((n : ℝ) - 1)) * g :=
    ⟨_, rfl, by rw [aggressionGain_three]; simp⟩
  obtain ⟨g2, hg2, f2⟩ : ∃ g, g = v / c * (1 - 1 / (n : ℝ)) -
      (xA * (s 0 : ℝ) + (1 - xA - xE) * s 1 + xE * s 2) + (s 2 : ℝ) / n ∧
      aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 2 =
        c / 2 * ((n : ℝ) * xE / ((n : ℝ) - 1)) * g :=
    ⟨_, rfl, by rw [aggressionGain_three]; simp⟩
  have e01 : g0 = g1 + ((s 0 : ℝ) - s 1) / n := by rw [hg0, hg1]; ring
  have e21 : g2 = g1 + ((s 2 : ℝ) - s 1) / n := by rw [hg2, hg1]; ring
  have hD : ∀ b : ℝ, (s 0 : ℝ) = 0 → (s 2 : ℝ) = 1 → (s 1 : ℝ) = b →
      b * ((n : ℝ) - n * xA - n * xE - 1) = ((n : ℝ) - 1) * (v / c) - n * xE - n * g1 := by
    intro b h0 h2 h1
    rw [hg1, h0, h2, h1]
    field_simp
    ring
  constructor
  · rintro ⟨hess, h21, h10⟩
    have o10 := (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 0) (hnx 1) s).1 h10
    have o21 := (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 1) (hnx 2) s).1 h21
    have c0 := coord_eq_of_isEvolutionarilyStable hn hc.ne' hx hess 0
    have c1 := coord_eq_of_isEvolutionarilyStable hn hc.ne' hx hess 1
    have c2 := coord_eq_of_isEvolutionarilyStable hn hc.ne' hx hess 2
    have hg1z : g1 = 0 := by
      rcases lt_trichotomy g1 0 with h | h | h
      · exfalso
        have := c1.2 (by rw [f1]; exact mul_neg_of_pos_of_neg hk1 h)
        linarith [(s 0).2.1]
      · exact h
      · exfalso
        have := c1.1 (by rw [f1]; exact mul_pos hk1 h)
        linarith [(s 2).2.2]
    have hs0 : (s 0 : ℝ) = 0 := c0.2 (by
      rw [f0]; refine mul_neg_of_pos_of_neg hk0 ?_
      rw [e01, hg1z, zero_add]; exact div_neg_of_neg_of_pos (by linarith) hn0)
    have hs2 : (s 2 : ℝ) = 1 := c2.1 (by
      rw [f2]; refine mul_pos hk2 ?_
      rw [e21, hg1z, zero_add]; exact div_pos (by linarith) hn0)
    have hB1 : 1 < (n : ℝ) * (1 - xA - xE) := by
      have := one_lt_of_isEvolutionarilyStable hn hc hx hess (K := 1)
        (by rw [f1, hg1z, mul_zero]) (by simpa using hxB0)
      simpa using this
    have hlin := hD _ hs0 hs2 rfl
    rw [hg1z, mul_zero, sub_zero] at hlin
    have hDpos : 0 < (n : ℝ) - n * xA - n * xE - 1 := by
      have : (n : ℝ) * (1 - xA - xE) = n - n * xA - n * xE := by ring
      linarith
    have hpos1 : 0 < (s 1 : ℝ) := by linarith
    have hlt1 : (s 1 : ℝ) < 1 := by linarith
    refine ⟨?_, ?_, hs0, ?_, hs2⟩
    · have h1 : (s 1 : ℝ) * ((n : ℝ) - n * xA - n * xE - 1) <
          1 * ((n : ℝ) - n * xA - n * xE - 1) := mul_lt_mul_of_pos_right hlt1 hDpos
      have : (n : ℝ) * xA < (n : ℝ) * xbarA n v c := by rw [hA']; linarith
      exact lt_of_mul_lt_mul_left this hn0.le
    · have h1 : 0 < (s 1 : ℝ) * ((n : ℝ) - n * xA - n * xE - 1) := mul_pos hpos1 hDpos
      have : (n : ℝ) * xE < (n : ℝ) * xbarE n v c := by rw [hE']; linarith
      exact lt_of_mul_lt_mul_left this hn0.le
    · unfold alphaB3
      rw [eq_div_iff hDpos.ne', hlin]
      ring
  · rintro ⟨hxa, hxe, hs0, hs1, hs2⟩
    have hxa' : (n : ℝ) * xA < ((n : ℝ) - 1) * (1 - v / c) := by
      rw [← hA']; exact mul_lt_mul_of_pos_left hxa hn0
    have hxe' : (n : ℝ) * xE < ((n : ℝ) - 1) * (v / c) := by
      rw [← hE']; exact mul_lt_mul_of_pos_left hxe hn0
    have hDpos : 0 < (n : ℝ) - n * xA - n * xE - 1 := by
      have : ((n : ℝ) - 1) * (1 - v / c) + ((n : ℝ) - 1) * (v / c) = n - 1 := by ring
      linarith
    have hb : (s 1 : ℝ) * ((n : ℝ) - n * xA - n * xE - 1) =
        ((n : ℝ) - 1) * (v / c) - n * xE := by
      rw [hs1]; unfold alphaB3; rw [div_mul_cancel₀ _ hDpos.ne']; ring
    have hg1z : g1 = 0 := by
      have := hD _ hs0 hs2 rfl
      have h' : (n : ℝ) * g1 = 0 := by linarith
      exact (mul_eq_zero.1 h').resolve_left hn0.ne'
    have hpos1 : 0 < (s 1 : ℝ) := (mul_pos_iff_of_pos_right hDpos).1 (by rw [hb]; linarith)
    have hlt1 : (s 1 : ℝ) < 1 := (mul_lt_iff_lt_one_left hDpos).1 (by rw [hb]; linarith)
    have hf0 : aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 0 < 0 := by
      rw [f0]; refine mul_neg_of_pos_of_neg hk0 ?_
      rw [e01, hg1z, zero_add, hs0]; exact div_neg_of_neg_of_pos (by linarith) hn0
    have hf2 : 0 < aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 2 := by
      rw [f2]; refine mul_pos hk2 ?_
      rw [e21, hg1z, zero_add, hs2]; exact div_pos (by linarith) hn0
    refine ⟨isEvolutionarilyStable_of_aggressionGain hn hc hx s 1 ?_ ?_, ?_, ?_⟩
    · intro J hJ
      fin_cases J
      · exact Or.inl ⟨hf0, hs0⟩
      · exact absurd rfl hJ
      · exact Or.inr ⟨hf2, hs2⟩
    · right; right
      refine ⟨by rw [f1, hg1z, mul_zero], ?_⟩
      simp only [threeTypeProportions_one]; linarith
    · exact (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 1) (hnx 2) s).2
        (by linarith)
    · exact (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 0) (hnx 1) s).2
        (by linarith)

/-! ### Two types, `U_A > U_B`, below the threshold -/

/-- **Two types: the evolutionarily stable strategy in which A is best off.** In a tumour of
`n ≥ 2` cells of types A and B in proportions `x_A` and `1 - x_A`, with at least one A-cell
(`1 ≤ n x_A`) and `x_A < x̄_A = (1 - v / c) (1 - 1 / n)`, resource value `v > 0` and fighting
cost `c > v`, a strategy `α = (α_A, α_B)` with values in `[0, 1]` is an evolutionarily stable
strategy with `U_A > U_B` at `(α, α)` if and only if
`α = (0, ((n - 1) / (n - n x_A - 1)) (v / c))`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, the display before Eq. (2), first case. -/
theorem twoType_isEvolutionarilyStable_iff (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA : ℝ}
    (hA : 1 ≤ (n : ℝ) * xA) (hxA : xA < xbarA n v c) (s : Fin 2 → unitInterval) :
    (EvolutionaryGame.IsEvolutionarilyStable (game v c n (twoTypeProportions xA)) s ∧
        typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 <
          typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 0) ↔
      (s 0 : ℝ) = 0 ∧ (s 1 : ℝ) = alphaB2 n v c xA := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < v / c := div_pos hv hc
  have hr1 : v / c < 1 := (div_lt_one hc).2 hvc
  have hx := sum_twoTypeProportions xA
  have hA' := n_mul_xbarA (v := v) (c := c) hn
  have hxa' : (n : ℝ) * xA < ((n : ℝ) - 1) * (1 - v / c) := by
    rw [← hA']; exact mul_lt_mul_of_pos_left hxA hn0
  have hD2 : 0 < (n : ℝ) - n * xA - 1 := by nlinarith
  have hB : 1 < (n : ℝ) * (1 - xA) := by nlinarith
  have hxA0 : 0 < xA := by nlinarith
  have hxB0 : 0 < 1 - xA := by nlinarith
  have hx0 : ∀ K, 0 ≤ twoTypeProportions xA K := by
    intro K; fin_cases K <;> simp <;> linarith
  have hnx : ∀ K, 1 ≤ (n : ℝ) * twoTypeProportions xA K := by
    intro K; fin_cases K <;> simp <;> linarith
  have hk0 : 0 < c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) := by positivity
  have hk1 : 0 < c / 2 * ((n : ℝ) * (1 - xA) / ((n : ℝ) - 1)) := by positivity
  obtain ⟨g0, hg0, f0⟩ : ∃ g, g = v / c * (1 - 1 / (n : ℝ)) -
      (xA * (s 0 : ℝ) + (1 - xA) * s 1) + (s 0 : ℝ) / n ∧
      aggressionGain v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) 0 =
        c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) * g :=
    ⟨_, rfl, by rw [aggressionGain_two]; simp⟩
  obtain ⟨g1, hg1, f1⟩ : ∃ g, g = v / c * (1 - 1 / (n : ℝ)) -
      (xA * (s 0 : ℝ) + (1 - xA) * s 1) + (s 1 : ℝ) / n ∧
      aggressionGain v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) 1 =
        c / 2 * ((n : ℝ) * (1 - xA) / ((n : ℝ) - 1)) * g :=
    ⟨_, rfl, by rw [aggressionGain_two]; simp⟩
  have e01 : g0 = g1 + ((s 0 : ℝ) - s 1) / n := by rw [hg0, hg1]; ring
  have hD : (s 0 : ℝ) = 0 →
      (s 1 : ℝ) * ((n : ℝ) - n * xA - 1) = ((n : ℝ) - 1) * (v / c) - n * g1 := by
    intro h0
    rw [hg1, h0]
    field_simp
    ring
  constructor
  · rintro ⟨hess, h10⟩
    have o10 := (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 0) (hnx 1) s).1 h10
    have c0 := coord_eq_of_isEvolutionarilyStable hn hc.ne' hx hess 0
    have c1 := coord_eq_of_isEvolutionarilyStable hn hc.ne' hx hess 1
    have hg1z : g1 = 0 := by
      rcases lt_trichotomy g1 0 with h | h | h
      · exfalso
        have := c1.2 (by rw [f1]; exact mul_neg_of_pos_of_neg hk1 h)
        linarith [(s 0).2.1]
      · exact h
      · exfalso
        have hs1 := c1.1 (by rw [f1]; exact mul_pos hk1 h)
        have e : (n : ℝ) * g1 = ((n : ℝ) - 1) * (v / c) - n * xA * s 0 - n * (1 - xA) + 1 := by
          rw [hg1, hs1]; field_simp; ring
        nlinarith [mul_nonneg (mul_nonneg hn0.le hxA0.le) (s 0).2.1, mul_pos hn0 h]
    have hs0 : (s 0 : ℝ) = 0 := c0.2 (by
      rw [f0]; refine mul_neg_of_pos_of_neg hk0 ?_
      rw [e01, hg1z, zero_add]; exact div_neg_of_neg_of_pos (by linarith) hn0)
    have hlin := hD hs0
    rw [hg1z, mul_zero, sub_zero] at hlin
    refine ⟨hs0, ?_⟩
    unfold alphaB2
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hD2.ne']
    linarith
  · rintro ⟨hs0, hs1⟩
    have hb : (s 1 : ℝ) * ((n : ℝ) - n * xA - 1) = ((n : ℝ) - 1) * (v / c) := by
      rw [hs1]; unfold alphaB2; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hD2.ne']
    have hg1z : g1 = 0 := by
      have := hD hs0
      have h' : (n : ℝ) * g1 = 0 := by linarith
      exact (mul_eq_zero.1 h').resolve_left hn0.ne'
    have hpos1 : 0 < (s 1 : ℝ) := (mul_pos_iff_of_pos_right hD2).1 (by rw [hb]; positivity)
    have hf0 : aggressionGain v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) 0 < 0 := by
      rw [f0]; refine mul_neg_of_pos_of_neg hk0 ?_
      rw [e01, hg1z, zero_add, hs0]; exact div_neg_of_neg_of_pos (by linarith) hn0
    refine ⟨isEvolutionarilyStable_of_aggressionGain hn hc hx s 1 ?_ ?_, ?_⟩
    · intro J hJ
      fin_cases J
      · exact Or.inl ⟨hf0, hs0⟩
      · exact absurd rfl hJ
    · right; right
      exact ⟨by rw [f1, hg1z, mul_zero], by simpa using hB⟩
    · exact (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 0) (hnx 1) s).2
        (by linarith)

/-! ### The aggression on `B` and the best-off payoffs -/

/- Below the threshold the aggression on B with two types lies strictly between `0` and `1`. -/
theorem alphaB2_pos_lt_one (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA : ℝ}
    (hxA : xA < xbarA n v c) : 0 < alphaB2 n v c xA ∧ alphaB2 n v c xA < 1 := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < v / c := div_pos hv hc
  have hxa' : (n : ℝ) * xA < ((n : ℝ) - 1) * (1 - v / c) := by
    rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hxA hn0
  have hD2 : 0 < (n : ℝ) - n * xA - 1 := by nlinarith
  unfold alphaB2
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_one hD2]
  nlinarith

/-- **The aggression on B saturates at the threshold.** For `n ≥ 2`, `v > 0` and `c > 0`, the
aggression `((n - 1) / (n - n x_A - 1)) (v / c)` on type B of the two-type game equals `1` at
`x_A = x̄_A = (1 - v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, 2-type population game. -/
theorem alphaB2_xbarA (hn : 2 ≤ n) (hv : 0 < v) (hc : 0 < c) : alphaB2 n v c (xbarA n v c) = 1 := by
  have hn1 := cast_sub_one_pos hn
  have hr0 : 0 < v / c := div_pos hv hc
  have h : (n : ℝ) - n * xbarA n v c - 1 = ((n : ℝ) - 1) * (v / c) := by
    rw [n_mul_xbarA hn]; ring
  unfold alphaB2
  rw [h, div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)]

/- alphaB2 equals one exactly at the threshold. -/
theorem alphaB2_eq_one_iff (hn : 2 ≤ n) {xA : ℝ} (hD : (n : ℝ) - n * xA - 1 ≠ 0) :
    alphaB2 n v c xA = 1 ↔ xA = xbarA n v c := by
  have hn0 : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  unfold alphaB2
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hD]
  constructor <;> intro h
  · apply mul_left_cancel₀ hn0; rw [n_mul_xbarA hn]; linarith
  · rw [h, n_mul_xbarA hn]; ring

/- alphaB3 equals one exactly at `xbarA`, and zero exactly at `xbarE`. -/
theorem alphaB3_eq_one_iff (hn : 2 ≤ n) {xA xE : ℝ}
    (hD : (n : ℝ) - n * xA - n * xE - 1 ≠ 0) : alphaB3 n v c xA xE = 1 ↔ xA = xbarA n v c := by
  have hn0 : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  unfold alphaB3
  rw [mul_div_assoc, div_eq_one_iff_eq hD]
  constructor <;> intro h
  · apply mul_left_cancel₀ hn0; rw [n_mul_xbarA hn]; linarith
  · rw [h, n_mul_xbarA hn]; ring

theorem alphaB3_eq_zero_iff (hn : 2 ≤ n) {xA xE : ℝ}
    (hD : (n : ℝ) - n * xA - n * xE - 1 ≠ 0) : alphaB3 n v c xA xE = 0 ↔ xE = xbarE n v c := by
  have hn0 : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  unfold alphaB3
  rw [mul_div_assoc, div_eq_zero_iff, or_iff_left hD, sub_eq_zero]
  constructor <;> intro h
  · apply mul_left_cancel₀ hn0; rw [n_mul_xbarE hn]; linarith
  · rw [h, n_mul_xbarE hn]

/- The best-off payoffs in a form without the paper's offset terms. -/
theorem bestOffPayoffTwo_eq (hc : c ≠ 0) {xA : ℝ} (hD : (n : ℝ) - n * xA - 1 ≠ 0) :
    bestOffPayoffTwo n v c xA =
      v / 2 + v ^ 2 / (2 * c) + v ^ 2 / (2 * c) / ((n : ℝ) - n * xA - 1) := by
  unfold bestOffPayoffTwo
  obtain ⟨D, hDe⟩ : ∃ D, (n : ℝ) - n * xA - 1 = D := ⟨_, rfl⟩
  have h1 : 2 * (n : ℝ) * (1 - xA) - 1 = 2 * D + 1 := by rw [← hDe]; ring
  rw [h1, hDe]
  rw [hDe] at hD
  field_simp
  ring

theorem bestOffPayoffThree_eq (hn : 2 ≤ n) (hc : c ≠ 0) {xA xE : ℝ}
    (hD : (n : ℝ) - n * xA - n * xE - 1 ≠ 0) :
    bestOffPayoffThree n v c xA xE = v / 2 + v ^ 2 / (2 * c) +
      v / (2 * ((n : ℝ) - 1)) *
        ((((n : ℝ) - 1) * (v / c) - n * xE) / ((n : ℝ) - n * xA - n * xE - 1)) := by
  have hn1 := (cast_sub_one_pos hn).ne'
  unfold bestOffPayoffThree
  obtain ⟨D, hDe⟩ : ∃ D, (n : ℝ) - n * xA - n * xE - 1 = D := ⟨_, rfl⟩
  have h1 : 2 * (n : ℝ) * (1 - xA - xE) - 1 = 2 * D + 1 := by rw [← hDe]; ring
  rw [h1, hDe]
  rw [hDe] at hD
  field_simp
  ring

/-- **The best-off payoff with two types.** For `n ≥ 2`, `c ≠ 0` and
`n - n x_A - 1 ≠ 0`, at the strategy `α = (0, ((n - 1) / (n - n x_A - 1)) (v / c))` used by both
cells, the payoff of a cell of type A is
`U_A**(x_A) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A) - 1) / (n - n x_A - 1)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (2), first case. -/
theorem typePayoff_twoType_eq_bestOffPayoffTwo (hn : 2 ≤ n) (hc : c ≠ 0) {xA : ℝ}
    (hD : (n : ℝ) - n * xA - 1 ≠ 0) (s : Fin 2 → unitInterval) (hs0 : (s 0 : ℝ) = 0)
    (hs1 : (s 1 : ℝ) = alphaB2 n v c xA) :
    typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 0 =
      bestOffPayoffTwo n v c xA := by
  have hn1 := (cast_sub_one_pos hn).ne'
  rw [typePayoff_eq hn hc (sum_twoTypeProportions xA), Fin.sum_univ_two, bestOffPayoffTwo_eq hc hD]
  simp only [twoTypeProportions_zero, twoTypeProportions_one, hs0, hs1]
  unfold alphaB2
  have hn0 : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  obtain ⟨D, hDe⟩ : ∃ D, (n : ℝ) - n * xA - 1 = D := ⟨_, rfl⟩
  have hxA : xA = ((n : ℝ) - 1 - D) / n := by rw [← hDe]; field_simp; ring
  rw [hDe]
  rw [hDe] at hD
  rw [hxA]
  field_simp
  ring

/-- **The best-off payoff with three types.** For `n ≥ 2`, `c ≠ 0` and
`D = n - n x_A - n x_E - 1 ≠ 0`, at the strategy `α = (0, ((n - 1) v / c - n x_E) / D, 1)` used
by both cells, the payoff of a cell of type A is
`U_A***(x_A, x_E) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A - x_E) - 1) / D -
(v / 2) n x_E / (D (n - 1))`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eq. (7). -/
theorem typePayoff_threeType_eq_bestOffPayoffThree (hn : 2 ≤ n) (hc : c ≠ 0) {xA xE : ℝ}
    (hD : (n : ℝ) - n * xA - n * xE - 1 ≠ 0) (s : Fin 3 → unitInterval) (hs0 : (s 0 : ℝ) = 0)
    (hs1 : (s 1 : ℝ) = alphaB3 n v c xA xE) (hs2 : (s 2 : ℝ) = 1) :
    typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 0 =
      bestOffPayoffThree n v c xA xE := by
  have hn1 := (cast_sub_one_pos hn).ne'
  rw [typePayoff_eq hn hc (sum_threeTypeProportions xA xE), Fin.sum_univ_three,
    bestOffPayoffThree_eq hn hc hD]
  simp only [threeTypeProportions_zero, threeTypeProportions_one, threeTypeProportions_two, hs0,
    hs1, hs2]
  unfold alphaB3
  have hn0 : (n : ℝ) ≠ 0 := by have := cast_sub_one_pos hn; positivity
  obtain ⟨D, hDe⟩ : ∃ D, (n : ℝ) - n * xA - n * xE - 1 = D := ⟨_, rfl⟩
  have hxA : xA = ((n : ℝ) - 1 - n * xE - D) / n := by rw [← hDe]; field_simp; ring
  rw [hDe]
  rw [hDe] at hD
  rw [hxA]
  field_simp
  ring

/-- **The best-off payoff with two types increases.** For `n ≥ 2` and `0 < v < c`,
`U_A**(x_A) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A) - 1) / (n - n x_A - 1)` is
strictly increasing in `x_A` on `x_A < x̄_A = (1 - v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Appendix A. -/
theorem bestOffPayoffTwo_strictMonoOn (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) :
    StrictMonoOn (bestOffPayoffTwo n v c) (Set.Iio (xbarA n v c)) := by
  have hc : 0 < c := hv.trans hvc
  have hn0 : (0 : ℝ) < n := by have := cast_sub_one_pos hn; linarith
  have hr0 : 0 < v / c := div_pos hv hc
  have hD : ∀ x ∈ Set.Iio (xbarA n v c), 0 < (n : ℝ) - n * x - 1 := fun x hx => by
    have : (n : ℝ) * x < ((n : ℝ) - 1) * (1 - v / c) := by
      rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hx hn0
    nlinarith [cast_sub_one_pos hn]
  intro a ha b hb hab
  have hDa := hD a ha
  have hDb := hD b hb
  rw [bestOffPayoffTwo_eq hc.ne' hDa.ne', bestOffPayoffTwo_eq hc.ne' hDb.ne']
  have hK : 0 < v ^ 2 / (2 * c) := by positivity
  have : v ^ 2 / (2 * c) / ((n : ℝ) - n * a - 1) < v ^ 2 / (2 * c) / ((n : ℝ) - n * b - 1) := by
    rw [div_lt_div_iff₀ hDa hDb]
    nlinarith [mul_pos hK hn0, mul_lt_mul_of_pos_left hab (mul_pos hK hn0)]
  linarith

/-- **The best-off payoff with two types is convex.** For `n ≥ 2` and `0 < v < c`,
`U_A**(x_A) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A) - 1) / (n - n x_A - 1)` is
strictly convex in `x_A` on `x_A < x̄_A = (1 - v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, discussion of Fig. 1 (positive second derivative). -/
theorem bestOffPayoffTwo_strictConvexOn (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) :
    StrictConvexOn ℝ (Set.Iio (xbarA n v c)) (bestOffPayoffTwo n v c) := by
  have hc : 0 < c := hv.trans hvc
  have hn0 : (0 : ℝ) < n := by have := cast_sub_one_pos hn; linarith
  have hr0 : 0 < v / c := div_pos hv hc
  have hD : ∀ x ∈ Set.Iio (xbarA n v c), 0 < (n : ℝ) - n * x - 1 := fun x hx => by
    have : (n : ℝ) * x < ((n : ℝ) - 1) * (1 - v / c) := by
      rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hx hn0
    nlinarith [cast_sub_one_pos hn]
  refine ⟨convex_Iio _, fun a ha b hb hab p q hp hq hpq => ?_⟩
  obtain rfl : q = 1 - p := by linarith
  simp only [smul_eq_mul]
  have hDa := hD a ha
  have hDb := hD b hb
  have hab' : (n : ℝ) - n * a - 1 ≠ (n : ℝ) - n * b - 1 := fun e =>
    hab (mul_left_cancel₀ hn0.ne' (by linarith))
  have hDpq : (n : ℝ) - n * (p * a + (1 - p) * b) - 1 =
      p * ((n : ℝ) - n * a - 1) + (1 - p) * ((n : ℝ) - n * b - 1) := by ring
  have hDpq0 : 0 < p * ((n : ℝ) - n * a - 1) + (1 - p) * ((n : ℝ) - n * b - 1) := by positivity
  rw [bestOffPayoffTwo_eq hc.ne' hDa.ne', bestOffPayoffTwo_eq hc.ne' hDb.ne',
    bestOffPayoffTwo_eq hc.ne' (by rw [hDpq]; exact hDpq0.ne'), hDpq]
  have key : 1 / (p * ((n : ℝ) - n * a - 1) + (1 - p) * ((n : ℝ) - n * b - 1)) <
      p / ((n : ℝ) - n * a - 1) + (1 - p) / ((n : ℝ) - n * b - 1) := by
    rw [div_add_div _ _ hDa.ne' hDb.ne', div_lt_div_iff₀ hDpq0 (mul_pos hDa hDb)]
    nlinarith [mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.2 hab'))]
  have hK : 0 < v ^ 2 / (2 * c) := by positivity
  have e : p * (v / 2 + v ^ 2 / (2 * c) + v ^ 2 / (2 * c) / ((n : ℝ) - n * a - 1)) +
      (1 - p) * (v / 2 + v ^ 2 / (2 * c) + v ^ 2 / (2 * c) / ((n : ℝ) - n * b - 1)) -
      (v / 2 + v ^ 2 / (2 * c) + v ^ 2 / (2 * c) /
        (p * ((n : ℝ) - n * a - 1) + (1 - p) * ((n : ℝ) - n * b - 1))) =
      v ^ 2 / (2 * c) * (p / ((n : ℝ) - n * a - 1) + (1 - p) / ((n : ℝ) - n * b - 1) -
        1 / (p * ((n : ℝ) - n * a - 1) + (1 - p) * ((n : ℝ) - n * b - 1))) := by ring
  nlinarith [mul_pos hK (sub_pos.2 key)]

/-- **The best-off payoff with three types increases in `x_A`.** For `n ≥ 2`, `0 < v < c` and
`x_E < x̄_E = (v / c) (1 - 1 / n)`, the payoff `U_A***(x_A, x_E)` of `bestOffPayoffThree` is
strictly increasing in `x_A` on `x_A < x̄_A = (1 - v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Appendix E. -/
theorem bestOffPayoffThree_strictMonoOn (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xE : ℝ}
    (hxE : xE < xbarE n v c) :
    StrictMonoOn (fun xA => bestOffPayoffThree n v c xA xE) (Set.Iio (xbarA n v c)) := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN : 0 < ((n : ℝ) - 1) * (v / c) - n * xE := by
    rw [← n_mul_xbarE hn]; nlinarith
  have hD : ∀ x ∈ Set.Iio (xbarA n v c), 0 < (n : ℝ) - n * x - n * xE - 1 := fun x hx => by
    have : (n : ℝ) * x < ((n : ℝ) - 1) * (1 - v / c) := by
      rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hx hn0
    nlinarith
  intro a ha b hb hab
  have hDa := hD a ha
  have hDb := hD b hb
  simp only
  rw [bestOffPayoffThree_eq hn hc.ne' hDa.ne', bestOffPayoffThree_eq hn hc.ne' hDb.ne']
  have hK : 0 < v / (2 * ((n : ℝ) - 1)) := by positivity
  have : (((n : ℝ) - 1) * (v / c) - n * xE) / ((n : ℝ) - n * a - n * xE - 1) <
      (((n : ℝ) - 1) * (v / c) - n * xE) / ((n : ℝ) - n * b - n * xE - 1) := by
    rw [div_lt_div_iff₀ hDa hDb]
    nlinarith [mul_lt_mul_of_pos_left hab (mul_pos hN hn0)]
  nlinarith [mul_lt_mul_of_pos_left this hK]

/-- **The best-off payoff with three types decreases in `x_E`.** For `n ≥ 2`, `0 < v < c` and
`x_A < x̄_A = (1 - v / c) (1 - 1 / n)`, the payoff `U_A***(x_A, x_E)` of `bestOffPayoffThree`
is strictly decreasing in `x_E` on `x_E < x̄_E = (v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Appendix E. -/
theorem bestOffPayoffThree_strictAntiOn (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA : ℝ}
    (hxA : xA < xbarA n v c) :
    StrictAntiOn (fun xE => bestOffPayoffThree n v c xA xE) (Set.Iio (xbarE n v c)) := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hP : 0 < (n : ℝ) - n * xA - 1 - ((n : ℝ) - 1) * (v / c) := by
    have : (n : ℝ) * xA < ((n : ℝ) - 1) * (1 - v / c) := by
      rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hxA hn0
    nlinarith
  have hD : ∀ e ∈ Set.Iio (xbarE n v c), 0 < (n : ℝ) - n * xA - n * e - 1 := fun e he => by
    have : (n : ℝ) * e < ((n : ℝ) - 1) * (v / c) := by
      rw [← n_mul_xbarE hn]; exact mul_lt_mul_of_pos_left he hn0
    nlinarith
  intro a ha b hb hab
  have hDa := hD a ha
  have hDb := hD b hb
  simp only
  rw [bestOffPayoffThree_eq hn hc.ne' hDa.ne', bestOffPayoffThree_eq hn hc.ne' hDb.ne']
  have hK : 0 < v / (2 * ((n : ℝ) - 1)) := by positivity
  have : (((n : ℝ) - 1) * (v / c) - n * b) / ((n : ℝ) - n * xA - n * b - 1) <
      (((n : ℝ) - 1) * (v / c) - n * a) / ((n : ℝ) - n * xA - n * a - 1) := by
    rw [div_lt_div_iff₀ hDb hDa]
    nlinarith [mul_pos (mul_pos hn0 (sub_pos.2 hab)) hP]
  nlinarith [mul_lt_mul_of_pos_left this hK]

/-- **Heterogeneity penalizes the best-off type (closed forms).** For `n ≥ 2`, `0 < v < c`,
`y < x̄_A = (1 - v / c) (1 - 1 / n)` and `0 < x_E < x̄_E = (v / c) (1 - 1 / n)`, the best-off
payoff with three types is strictly smaller than with two: `U_A***(y, x_E) < U_A**(y)`. At
`x_E = 0` the two are equal.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 3, proved in Appendix F. -/
theorem bestOffPayoffThree_lt_bestOffPayoffTwo (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c)
    {y xE : ℝ} (hy : y < xbarA n v c) (hE0 : 0 < xE) (hxE : xE < xbarE n v c) :
    bestOffPayoffThree n v c y xE < bestOffPayoffTwo n v c y := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hy' : (n : ℝ) * y < ((n : ℝ) - 1) * (1 - v / c) := by
    rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hy hn0
  have hxE' : (n : ℝ) * xE < ((n : ℝ) - 1) * (v / c) := by
    rw [← n_mul_xbarE hn]; exact mul_lt_mul_of_pos_left hxE hn0
  have hD2 : 0 < (n : ℝ) - n * y - 1 := by nlinarith
  have hD3 : 0 < (n : ℝ) - n * y - n * xE - 1 := by nlinarith
  have e : bestOffPayoffTwo n v c y - bestOffPayoffThree n v c y xE =
      v / 2 * ((n : ℝ) * xE * (((n : ℝ) - 1) * (1 - v / c) - n * y)) /
        (((n : ℝ) - 1) * ((n : ℝ) - n * y - 1) * ((n : ℝ) - n * y - n * xE - 1)) := by
    rw [bestOffPayoffTwo_eq hc.ne' hD2.ne', bestOffPayoffThree_eq hn hc.ne' hD3.ne']
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    have hn1' : (n : ℝ) - 1 ≠ 0 := hn1.ne'
    obtain ⟨D2, hD2e⟩ : ∃ D, (n : ℝ) - n * y - 1 = D := ⟨_, rfl⟩
    obtain ⟨D3, hD3e⟩ : ∃ D, (n : ℝ) - n * y - n * xE - 1 = D := ⟨_, rfl⟩
    have hy : y = ((n : ℝ) - 1 - D2) / n := by rw [← hD2e]; field_simp; ring
    have hxE : xE = (D2 - D3) / n := by rw [← hD2e, ← hD3e]; field_simp; ring
    have hD2' : D2 ≠ 0 := hD2e ▸ hD2.ne'
    have hD3' : D3 ≠ 0 := hD3e ▸ hD3.ne'
    rw [hD2e, hD3e, hy, hxE]
    field_simp
    ring
  have : 0 < v / 2 * ((n : ℝ) * xE * (((n : ℝ) - 1) * (1 - v / c) - n * y)) /
      (((n : ℝ) - 1) * ((n : ℝ) - n * y - 1) * ((n : ℝ) - n * y - n * xE - 1)) := by
    have : 0 < ((n : ℝ) - 1) * (1 - v / c) - n * y := by linarith
    positivity
  linarith

/-! ### Above the threshold: `α_B = α_E = 1` -/

/- The aggression on `A` above the threshold, and the gains it leaves. -/
theorem alphaAHigh_spec (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA : ℝ}
    (hxA : xbarA n v c < xA) :
    0 ≤ alphaAHigh n v c xA ∧ alphaAHigh n v c xA < 1 ∧
      0 < v / c * (1 - 1 / (n : ℝ)) - (xA * alphaAHigh n v c xA + (1 - xA)) + 1 / n ∧
      ((v / c * (1 - 1 / (n : ℝ)) - (xA * alphaAHigh n v c xA + (1 - xA)) +
          alphaAHigh n v c xA / n < 0 ∧ alphaAHigh n v c xA = 0) ∨
        (v / c * (1 - 1 / (n : ℝ)) - (xA * alphaAHigh n v c xA + (1 - xA)) +
          alphaAHigh n v c xA / n = 0 ∧ 1 < (n : ℝ) * xA)) := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < v / c := div_pos hv hc
  have hr1 : v / c < 1 := (div_lt_one hc).2 hvc
  have hA' := n_mul_xbarA (v := v) (c := c) hn
  have hxa' : ((n : ℝ) - 1) * (1 - v / c) < (n : ℝ) * xA := by
    rw [← hA']; exact mul_lt_mul_of_pos_left hxA hn0
  have hG : ∀ a : ℝ, (n : ℝ) * (v / c * (1 - 1 / (n : ℝ)) - (xA * a + (1 - xA)) + a / n) =
      ((n : ℝ) - 1) * (v / c) - n * (1 - xA) - a * ((n : ℝ) * xA - 1) := fun a => by
    field_simp; ring
  have hG1 : ∀ a : ℝ, (n : ℝ) * (v / c * (1 - 1 / (n : ℝ)) - (xA * a + (1 - xA)) + 1 / n) =
      ((n : ℝ) - 1) * (v / c) - n * (1 - xA) - a * ((n : ℝ) * xA - 1) + (1 - a) := fun a => by
    field_simp; ring
  unfold alphaAHigh
  split_ifs with h
  · refine ⟨le_rfl, zero_lt_one, ?_, ?_⟩
    · have : 0 < (n : ℝ) * (v / c * (1 - 1 / (n : ℝ)) - (xA * 0 + (1 - xA)) + 1 / n) := by
        rw [hG1]; nlinarith
      exact (mul_pos_iff_of_pos_left hn0).1 this
    have h' : (n : ℝ) * xA ≤ ((n : ℝ) - 1) * (1 - v / c) + 1 := by
      have := mul_le_mul_of_nonneg_left h hn0.le
      rw [mul_add, hA', mul_one_div_cancel hn0.ne'] at this
      exact this
    rcases h'.lt_or_eq with hlt | heq
    · left
      refine ⟨?_, rfl⟩
      have : (n : ℝ) * (v / c * (1 - 1 / (n : ℝ)) - (xA * 0 + (1 - xA)) + 0 / n) < 0 := by
        rw [hG]; nlinarith
      exact neg_of_mul_neg_right this hn0.le
    · right
      refine ⟨?_, ?_⟩
      · have : (n : ℝ) * (v / c * (1 - 1 / (n : ℝ)) - (xA * 0 + (1 - xA)) + 0 / n) = 0 := by
          rw [hG]; nlinarith
        exact (mul_eq_zero.1 this).resolve_left hn0.ne'
      · nlinarith
  · push Not at h
    have h' : ((n : ℝ) - 1) * (1 - v / c) + 1 < (n : ℝ) * xA := by
      have := mul_lt_mul_of_pos_left h hn0
      rw [mul_add, hA', mul_one_div_cancel hn0.ne'] at this
      exact this
    have hm : 0 < (n : ℝ) * xA - 1 := by nlinarith
    have hN : 0 < ((n : ℝ) - 1) * v / c - n * (1 - xA) := by
      rw [mul_div_assoc]; nlinarith
    have hlt : (((n : ℝ) - 1) * v / c - n * (1 - xA)) / (n * xA - 1) < 1 := by
      rw [div_lt_one hm, mul_div_assoc]; nlinarith
    have hz : ((n : ℝ) - 1) * (v / c) - n * (1 - xA) -
        (((n : ℝ) - 1) * v / c - n * (1 - xA)) / (n * xA - 1) * ((n : ℝ) * xA - 1) = 0 := by
      rw [div_mul_cancel₀ _ hm.ne', mul_div_assoc, sub_self]
    refine ⟨(div_pos hN hm).le, hlt, ?_, Or.inr ⟨?_, by linarith⟩⟩
    · have := hG1 ((((n : ℝ) - 1) * v / c - n * (1 - xA)) / (n * xA - 1))
      rw [hz, zero_add] at this
      exact (mul_pos_iff_of_pos_left hn0).1 (by rw [this]; linarith)
    · have := hG ((((n : ℝ) - 1) * v / c - n * (1 - xA)) / (n * xA - 1))
      rw [hz] at this
      exact (mul_eq_zero.1 this).resolve_left hn0.ne'

/-- **Three types above the threshold: B and E are attacked alike.** In a tumour of `n ≥ 2`
cells of types A, B, E in proportions `x_A`, `1 - x_A - x_E`, `x_E`, with at least one cell of
each type, resource value `v > 0`, fighting cost `c > v` and `x_A > x̄_A = (1 - v / c) (1 - 1 / n)`,
the strategy `(α_A, 1, 1)` is evolutionarily stable, with `U_A > U_B = U_E` at it. Here
`α_A = 0` if `x_A ≤ x̄_A + 1 / n` and `α_A = ((n - 1) v / c - n (1 - x_A)) / (n x_A - 1)`
otherwise (`alphaAHigh`).

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 2. -/
theorem threeType_isEvolutionarilyStable_high (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c)
    {xA xE : ℝ} (hA : 1 ≤ (n : ℝ) * xA) (hB : 1 ≤ (n : ℝ) * (1 - xA - xE))
    (hE : 1 ≤ (n : ℝ) * xE) (hxA : xbarA n v c < xA) (s : Fin 3 → unitInterval)
    (hs0 : (s 0 : ℝ) = alphaAHigh n v c xA) (hs1 : (s 1 : ℝ) = 1) (hs2 : (s 2 : ℝ) = 1) :
    EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
      typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 =
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
          (fun i => (s i : ℝ)) 2 ∧
      typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 <
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
          (fun i => (s i : ℝ)) 0 := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx := sum_threeTypeProportions xA xE
  have hxA0 : 0 < xA := by nlinarith
  have hxB0 : 0 < 1 - xA - xE := by nlinarith
  have hxE0 : 0 < xE := by nlinarith
  have hx0 : ∀ K, 0 ≤ threeTypeProportions xA xE K := by
    intro K; fin_cases K <;> simp <;> linarith
  have hnx : ∀ K, 1 ≤ (n : ℝ) * threeTypeProportions xA xE K := by
    intro K; fin_cases K <;> simpa
  obtain ⟨-, ha1, hG1, hcase⟩ := alphaAHigh_spec hn hv hvc hxA
  have hk0 : 0 < c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) := by positivity
  have hk1 : 0 < c / 2 * ((n : ℝ) * (1 - xA - xE) / ((n : ℝ) - 1)) := by positivity
  have hk2 : 0 < c / 2 * ((n : ℝ) * xE / ((n : ℝ) - 1)) := by positivity
  have hS : xA * (s 0 : ℝ) + (1 - xA - xE) * s 1 + xE * s 2 =
      xA * alphaAHigh n v c xA + (1 - xA) := by
    rw [hs0, hs1, hs2]; ring
  have f0 : aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 0 =
      c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) *
        (v / c * (1 - 1 / (n : ℝ)) - (xA * alphaAHigh n v c xA + (1 - xA)) +
          alphaAHigh n v c xA / n) := by
    rw [aggressionGain_three, hS]; simp [hs0]
  have f1 : 0 < aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 1 := by
    rw [aggressionGain_three, hS]; simp only [threeTypeProportions_one, hs1]
    exact mul_pos hk1 hG1
  have f2 : 0 < aggressionGain v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) 2 := by
    rw [aggressionGain_three, hS]; simp only [threeTypeProportions_two, hs2]
    exact mul_pos hk2 hG1
  refine ⟨isEvolutionarilyStable_of_aggressionGain hn hc hx s 0 ?_ ?_, ?_, ?_⟩
  · intro J hJ
    fin_cases J
    · exact absurd rfl hJ
    · exact Or.inr ⟨f1, hs1⟩
    · exact Or.inr ⟨f2, hs2⟩
  · rw [f0, hs0]
    rcases hcase with ⟨h, h0⟩ | ⟨h, h1⟩
    · exact Or.inl ⟨mul_neg_of_pos_of_neg hk0 h, h0⟩
    · exact Or.inr (Or.inr ⟨by rw [h, mul_zero], by simpa using h1⟩)
  · have := typePayoff_sub_typePayoff (v := v) hn hc.ne' hx (fun i => (s i : ℝ)) 1 2
    simp only [hs1, hs2, sub_self, zero_div, zero_mul] at this
    linarith
  · exact (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 0) (hnx 1) s).2
      (by rw [hs0, hs1]; exact ha1)

/-- **Two types above the threshold.** In a tumour of `n ≥ 2` cells of types A and B in
proportions `x_A` and `1 - x_A`, with at least one cell of each type, resource value `v > 0`,
fighting cost `c > v` and `x_A > x̄_A = (1 - v / c) (1 - 1 / n)`, the strategy `(α_A, 1)` is
evolutionarily stable, with `U_A > U_B` at it, where `α_A = 0` if `x_A ≤ x̄_A + 1 / n` and
`α_A = ((n - 1) v / c - n (1 - x_A)) / (n x_A - 1)` otherwise (`alphaAHigh`).

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Sect. 3, the display before Eq. (2), second and third cases. -/
theorem twoType_isEvolutionarilyStable_high (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA : ℝ}
    (hA : 1 ≤ (n : ℝ) * xA) (hB : 1 ≤ (n : ℝ) * (1 - xA)) (hxA : xbarA n v c < xA)
    (s : Fin 2 → unitInterval) (hs0 : (s 0 : ℝ) = alphaAHigh n v c xA) (hs1 : (s 1 : ℝ) = 1) :
    EvolutionaryGame.IsEvolutionarilyStable (game v c n (twoTypeProportions xA)) s ∧
      typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 <
        typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 0 := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx := sum_twoTypeProportions xA
  have hxA0 : 0 < xA := by nlinarith
  have hxB0 : 0 < 1 - xA := by nlinarith
  have hx0 : ∀ K, 0 ≤ twoTypeProportions xA K := by
    intro K; fin_cases K <;> simp <;> linarith
  have hnx : ∀ K, 1 ≤ (n : ℝ) * twoTypeProportions xA K := by
    intro K; fin_cases K <;> simpa
  obtain ⟨-, ha1, hG1, hcase⟩ := alphaAHigh_spec hn hv hvc hxA
  have hk0 : 0 < c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) := by positivity
  have hk1 : 0 < c / 2 * ((n : ℝ) * (1 - xA) / ((n : ℝ) - 1)) := by positivity
  have hS : xA * (s 0 : ℝ) + (1 - xA) * s 1 = xA * alphaAHigh n v c xA + (1 - xA) := by
    rw [hs0, hs1]; ring
  have f0 : aggressionGain v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) 0 =
      c / 2 * ((n : ℝ) * xA / ((n : ℝ) - 1)) *
        (v / c * (1 - 1 / (n : ℝ)) - (xA * alphaAHigh n v c xA + (1 - xA)) +
          alphaAHigh n v c xA / n) := by
    rw [aggressionGain_two, hS]; simp [hs0]
  have f1 : 0 < aggressionGain v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) 1 := by
    rw [aggressionGain_two, hS]; simp only [twoTypeProportions_one, hs1]
    exact mul_pos hk1 hG1
  refine ⟨isEvolutionarilyStable_of_aggressionGain hn hc hx s 0 ?_ ?_, ?_⟩
  · intro J hJ
    fin_cases J
    · exact absurd rfl hJ
    · exact Or.inr ⟨f1, hs1⟩
  · rw [f0, hs0]
    rcases hcase with ⟨h, h0⟩ | ⟨h, h1⟩
    · exact Or.inl ⟨mul_neg_of_pos_of_neg hk0 h, h0⟩
    · exact Or.inr (Or.inr ⟨by rw [h, mul_zero], by simpa using h1⟩)
  · exact (typePayoff_lt_typePayoff_iff hn hv hc hx hx0 (by decide) (hnx 0) (hnx 1) s).2
      (by rw [hs0, hs1]; exact ha1)

/-- **Strategies that do not tell B from E play the two-type game.** For `n ≥ 2` and `c ≠ 0`, if
`α` and `β` give the same aggression to types B and E (`α 1 = α 2`, `β 1 = β 2`), the payoffs of
the three-type game with proportions `(x_A, 1 - x_A - x_E, x_E)` are those of the two-type game
with proportions `(x_A, 1 - x_A)` at the strategies `α' = (α 0, α 1)` and `β' = (β 0, β 1)`: the
A-cells earn `U_A(α', β')`, and the B-cells and the E-cells both earn `U_B(α', β')`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 2 and the remark after it. -/
theorem typePayoff_threeType_eq_twoType (hn : 2 ≤ n) (hc : c ≠ 0) (xA xE : ℝ)
    (α β : Fin 3 → ℝ) (α' β' : Fin 2 → ℝ) (hα0 : α 0 = α' 0) (hα1 : α 1 = α' 1)
    (hα2 : α 2 = α' 1) (hβ0 : β 0 = β' 0) (hβ1 : β 1 = β' 1) (hβ2 : β 2 = β' 1) :
    typePayoff v c n (threeTypeProportions xA xE) α β 0 =
        typePayoff v c n (twoTypeProportions xA) α' β' 0 ∧
      typePayoff v c n (threeTypeProportions xA xE) α β 1 =
        typePayoff v c n (twoTypeProportions xA) α' β' 1 ∧
      typePayoff v c n (threeTypeProportions xA xE) α β 2 =
        typePayoff v c n (twoTypeProportions xA) α' β' 1 := by
  simp only [typePayoff_eq hn hc (sum_threeTypeProportions xA xE),
    typePayoff_eq hn hc (sum_twoTypeProportions xA), Fin.sum_univ_three, Fin.sum_univ_two,
    threeTypeProportions_zero, threeTypeProportions_one, threeTypeProportions_two,
    twoTypeProportions_zero, twoTypeProportions_one, hα0, hα1, hα2, hβ0, hβ1, hβ2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/- The aggression on `B` with three types lies strictly between `0` and `1` below both
thresholds. -/
theorem alphaB3_pos_lt_one (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {xA xE : ℝ}
    (hxA : xA < xbarA n v c) (hxE : xE < xbarE n v c) :
    0 < alphaB3 n v c xA xE ∧ alphaB3 n v c xA xE < 1 := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hxa' : (n : ℝ) * xA < ((n : ℝ) - 1) * (1 - v / c) := by
    rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hxA hn0
  have hxe' : (n : ℝ) * xE < ((n : ℝ) - 1) * (v / c) := by
    rw [← n_mul_xbarE hn]; exact mul_lt_mul_of_pos_left hxE hn0
  have hD : 0 < (n : ℝ) - n * xA - n * xE - 1 := by nlinarith
  unfold alphaB3
  rw [mul_div_assoc]
  exact ⟨div_pos (by linarith) hD, (div_lt_one hD).2 (by nlinarith)⟩

/-- **Three types: existence of an evolutionarily stable strategy with `U_A > U_B > U_E`.** In a
tumour of `n ≥ 2` cells of types A, B, E in proportions `x_A`, `1 - x_A - x_E`, `x_E`, with at
least one cell of each type, resource value `v > 0` and fighting cost `c > v`, there is an
evolutionarily stable strategy with `U_A > U_B > U_E` if and only if
`x_A < x̄_A = (1 - v / c) (1 - 1 / n)` and `x_E < x̄_E = (v / c) (1 - 1 / n)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 1, proved in Appendices B and C. -/
theorem threeType_exists_isEvolutionarilyStable_iff (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c)
    {xA xE : ℝ} (hA : 1 ≤ (n : ℝ) * xA) (hB : 1 ≤ (n : ℝ) * (1 - xA - xE))
    (hE : 1 ≤ (n : ℝ) * xE) :
    (∃ s : Fin 3 → unitInterval,
      EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 2 <
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
            (fun i => (s i : ℝ)) 1 ∧
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 <
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
            (fun i => (s i : ℝ)) 0) ↔
      xA < xbarA n v c ∧ xE < xbarE n v c := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h1, h2, -⟩ := (threeType_isEvolutionarilyStable_iff hn hv hvc hA hB hE s).1 hs
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hb0, hb1⟩ := alphaB3_pos_lt_one hn hv hvc h1 h2
    refine ⟨![⟨0, le_rfl, zero_le_one⟩, ⟨alphaB3 n v c xA xE, hb0.le, hb1.le⟩,
      ⟨1, zero_le_one, le_rfl⟩], ?_⟩
    exact (threeType_isEvolutionarilyStable_iff hn hv hvc hA hB hE _).2
      ⟨h1, h2, rfl, rfl, rfl⟩

/-- **Heterogeneity penalizes the best-off type.** Let `n ≥ 2`, `0 < v < c`, and let `y` and
`x_E` be proportions with at least one A-cell, one B-cell and one E-cell in the three-type
tumour (`1 ≤ n y`, `1 ≤ n (1 - y - x_E)`, `1 ≤ n x_E`). If `α₂` is an evolutionarily stable
strategy of the two-type game with proportions `(y, 1 - y)` and `U_A > U_B`, and `α₃` one of the
three-type game with proportions `(y, 1 - y - x_E, x_E)` and `U_A > U_B > U_E`, then the A-cells
earn strictly less in the three-type tumour: `U_A(α₃, α₃) < U_A(α₂, α₂)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Proposition 3, proved in Appendix F. -/
theorem typePayoff_threeType_lt_twoType (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) {y xE : ℝ}
    (hA : 1 ≤ (n : ℝ) * y) (hB : 1 ≤ (n : ℝ) * (1 - y - xE)) (hE : 1 ≤ (n : ℝ) * xE)
    (s₂ : Fin 2 → unitInterval) (s₃ : Fin 3 → unitInterval)
    (h₂ : EvolutionaryGame.IsEvolutionarilyStable (game v c n (twoTypeProportions y)) s₂ ∧
      typePayoff v c n (twoTypeProportions y) (fun i => (s₂ i : ℝ)) (fun i => (s₂ i : ℝ)) 1 <
        typePayoff v c n (twoTypeProportions y) (fun i => (s₂ i : ℝ)) (fun i => (s₂ i : ℝ)) 0)
    (h₃ : EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions y xE)) s₃ ∧
      typePayoff v c n (threeTypeProportions y xE) (fun i => (s₃ i : ℝ)) (fun i => (s₃ i : ℝ)) 2 <
        typePayoff v c n (threeTypeProportions y xE) (fun i => (s₃ i : ℝ))
          (fun i => (s₃ i : ℝ)) 1 ∧
      typePayoff v c n (threeTypeProportions y xE) (fun i => (s₃ i : ℝ)) (fun i => (s₃ i : ℝ)) 1 <
        typePayoff v c n (threeTypeProportions y xE) (fun i => (s₃ i : ℝ))
          (fun i => (s₃ i : ℝ)) 0) :
    typePayoff v c n (threeTypeProportions y xE) (fun i => (s₃ i : ℝ)) (fun i => (s₃ i : ℝ)) 0 <
      typePayoff v c n (twoTypeProportions y) (fun i => (s₂ i : ℝ)) (fun i => (s₂ i : ℝ)) 0 := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hy, hxe, a0, a1, a2⟩ := (threeType_isEvolutionarilyStable_iff hn hv hvc hA hB hE s₃).1 h₃
  obtain ⟨b0, b1⟩ := (twoType_isEvolutionarilyStable_iff hn hv hvc hA hy s₂).1 h₂
  have hy' : (n : ℝ) * y < ((n : ℝ) - 1) * (1 - v / c) := by
    rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hy hn0
  have hxE' : (n : ℝ) * xE < ((n : ℝ) - 1) * (v / c) := by
    rw [← n_mul_xbarE hn]; exact mul_lt_mul_of_pos_left hxe hn0
  have hD2 : 0 < (n : ℝ) - n * y - 1 := by nlinarith
  have hD3 : 0 < (n : ℝ) - n * y - n * xE - 1 := by nlinarith
  rw [typePayoff_threeType_eq_bestOffPayoffThree hn hc.ne' hD3.ne' s₃ a0 a1 a2,
    typePayoff_twoType_eq_bestOffPayoffTwo hn hc.ne' hD2.ne' s₂ b0 b1]
  exact bestOffPayoffThree_lt_bestOffPayoffTwo hn hv hvc hy (by nlinarith) hxe

/-- **Best-off cell payoff in two-type versus three-type hawk–dove tumours.** Let `n ≥ 2` and
`0 < v < c`, and write `x̄_A = (1 - v / c) (1 - 1 / n)` and `x̄_E = (v / c) (1 - 1 / n)`.

* A homogeneous population has the unique evolutionarily stable strategy `v / c`.
* Two types A, B with at least one A-cell and `x_A < x̄_A`: the evolutionarily stable strategies
  with `U_A > U_B` are exactly `(0, α_B)`, `α_B = ((n - 1) / (n - n x_A - 1)) (v / c) ∈ (0, 1)`,
  where A earns `U_A**(x_A)`; `U_A**` is strictly increasing and strictly convex on `x_A < x̄_A`,
  and `α_B = 1` at `x_A = x̄_A`.
* Three types A, B, E with at least one cell of each type: there is an evolutionarily stable
  strategy with `U_A > U_B > U_E` if and only if `x_A < x̄_A` and `x_E < x̄_E`, and the
  evolutionarily stable strategies with `U_A > U_B > U_E` are then exactly `(0, α_B, 1)`,
  `α_B = ((n - 1) v / c - n x_E) / (n - n x_A - n x_E - 1)`; at each such strategy A earns
  `U_A***(x_A, x_E)`, which is strictly increasing in `x_A` and strictly decreasing in `x_E`.
  For `x_A > x̄_A`, the strategy `(α_A, 1, 1)` of `alphaAHigh` is evolutionarily stable with
  `U_A > U_B = U_E`, `(α_A, 1)` is evolutionarily stable in the two-type game with the same
  `x_A`, and the A-cells and B-cells earn what they earn there.
* For `y < x̄_A` and `0 < x_E < x̄_E`, `U_A***(y, x_E) < U_A**(y)`.

Source: Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587,
Eqs. (1)–(7), Propositions 1–3 and Appendices A–F. -/
theorem bestOffPayoff_twoType_vs_threeType (hn : 2 ≤ n) (hv : 0 < v) (hvc : v < c) :
    (∀ α : unitInterval,
      EvolutionaryGame.IsEvolutionarilyStable (fun a b : unitInterval => pairPayoff v c a b) α ↔
        (α : ℝ) = v / c) ∧
    (∀ xA : ℝ, 1 ≤ (n : ℝ) * xA → xA < xbarA n v c →
      0 < alphaB2 n v c xA ∧ alphaB2 n v c xA < 1 ∧
      ∀ s : Fin 2 → unitInterval,
        ((EvolutionaryGame.IsEvolutionarilyStable (game v c n (twoTypeProportions xA)) s ∧
            typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 1 <
              typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ))
                (fun i => (s i : ℝ)) 0) ↔
          (s 0 : ℝ) = 0 ∧ (s 1 : ℝ) = alphaB2 n v c xA) ∧
        ((s 0 : ℝ) = 0 → (s 1 : ℝ) = alphaB2 n v c xA →
          typePayoff v c n (twoTypeProportions xA) (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) 0 =
            bestOffPayoffTwo n v c xA)) ∧
    StrictMonoOn (bestOffPayoffTwo n v c) (Set.Iio (xbarA n v c)) ∧
    StrictConvexOn ℝ (Set.Iio (xbarA n v c)) (bestOffPayoffTwo n v c) ∧
    alphaB2 n v c (xbarA n v c) = 1 ∧
    (∀ xA xE : ℝ, 1 ≤ (n : ℝ) * xA → 1 ≤ (n : ℝ) * (1 - xA - xE) → 1 ≤ (n : ℝ) * xE →
      ((∃ s : Fin 3 → unitInterval,
        EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 2 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 0) ↔
        xA < xbarA n v c ∧ xE < xbarE n v c) ∧
      (∀ s : Fin 3 → unitInterval,
        (EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 2 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 0) ↔
          xA < xbarA n v c ∧ xE < xbarE n v c ∧
            (s 0 : ℝ) = 0 ∧ (s 1 : ℝ) = alphaB3 n v c xA xE ∧ (s 2 : ℝ) = 1) ∧
      (∀ s : Fin 3 → unitInterval,
        (EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 2 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 0) →
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 0 = bestOffPayoffThree n v c xA xE) ∧
      (xbarA n v c < xA → ∀ (s : Fin 3 → unitInterval) (s' : Fin 2 → unitInterval),
        (s 0 : ℝ) = alphaAHigh n v c xA → (s 1 : ℝ) = 1 → (s 2 : ℝ) = 1 →
        (s' 0 : ℝ) = alphaAHigh n v c xA → (s' 1 : ℝ) = 1 →
        (EvolutionaryGame.IsEvolutionarilyStable (game v c n (threeTypeProportions xA xE)) s ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 =
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 2 ∧
          typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 1 <
            typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
              (fun i => (s i : ℝ)) 0) ∧
        EvolutionaryGame.IsEvolutionarilyStable (game v c n (twoTypeProportions xA)) s' ∧
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
            (fun i => (s i : ℝ)) 0 =
          typePayoff v c n (twoTypeProportions xA) (fun i => (s' i : ℝ))
            (fun i => (s' i : ℝ)) 0 ∧
        typePayoff v c n (threeTypeProportions xA xE) (fun i => (s i : ℝ))
            (fun i => (s i : ℝ)) 1 =
          typePayoff v c n (twoTypeProportions xA) (fun i => (s' i : ℝ))
            (fun i => (s' i : ℝ)) 1)) ∧
    (∀ xE : ℝ, xE < xbarE n v c →
      StrictMonoOn (fun xA => bestOffPayoffThree n v c xA xE) (Set.Iio (xbarA n v c))) ∧
    (∀ xA : ℝ, xA < xbarA n v c →
      StrictAntiOn (fun xE => bestOffPayoffThree n v c xA xE) (Set.Iio (xbarE n v c))) ∧
    (∀ y xE : ℝ, y < xbarA n v c → 0 < xE → xE < xbarE n v c →
      bestOffPayoffThree n v c y xE < bestOffPayoffTwo n v c y) := by
  have hc : 0 < c := hv.trans hvc
  have hn1 := cast_sub_one_pos hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨isEvolutionarilyStable_pairPayoff_iff hv hvc, ?_,
    bestOffPayoffTwo_strictMonoOn hn hv hvc, bestOffPayoffTwo_strictConvexOn hn hv hvc,
    alphaB2_xbarA hn hv hc, ?_, fun xE hxE => bestOffPayoffThree_strictMonoOn hn hv hvc hxE,
    fun xA hxA => bestOffPayoffThree_strictAntiOn hn hv hvc hxA,
    fun y xE hy hE0 hxE => bestOffPayoffThree_lt_bestOffPayoffTwo hn hv hvc hy hE0 hxE⟩
  · intro xA hA hxA
    obtain ⟨h0, h1⟩ := alphaB2_pos_lt_one hn hv hvc hxA
    have hD : (n : ℝ) - n * xA - 1 ≠ 0 := by
      have : (n : ℝ) * xA < ((n : ℝ) - 1) * (1 - v / c) := by
        rw [← n_mul_xbarA hn]; exact mul_lt_mul_of_pos_left hxA hn0
      have : 0 < v / c := div_pos hv hc
      nlinarith
    exact ⟨h0, h1, fun s => ⟨twoType_isEvolutionarilyStable_iff hn hv hvc hA hxA s,
      fun hs0 hs1 => typePayoff_twoType_eq_bestOffPayoffTwo hn hc.ne' hD s hs0 hs1⟩⟩
  · intro xA xE hA hB hE
    refine ⟨threeType_exists_isEvolutionarilyStable_iff hn hv hvc hA hB hE,
      threeType_isEvolutionarilyStable_iff hn hv hvc hA hB hE, fun s hs => ?_,
      fun hxA s s' h0 h1 h2 h0' h1' => ?_⟩
    · obtain ⟨hxa, hxe, a0, a1, a2⟩ :=
        (threeType_isEvolutionarilyStable_iff hn hv hvc hA hB hE s).1 hs
      have hD : (n : ℝ) - n * xA - n * xE - 1 ≠ 0 := (alphaB3_pos_lt_one hn hv hvc hxa hxe).1.ne' ∘
        fun h => by unfold alphaB3; rw [h, div_zero]
      exact typePayoff_threeType_eq_bestOffPayoffThree hn hc.ne' hD s a0 a1 a2
    · have hE0 : 0 ≤ xE := by nlinarith
      have hB' : 1 ≤ (n : ℝ) * (1 - xA) := by nlinarith
      obtain ⟨m0, m1, -⟩ := typePayoff_threeType_eq_twoType (v := v) hn hc.ne' xA xE
        (fun i => (s i : ℝ)) (fun i => (s i : ℝ)) (fun i => (s' i : ℝ)) (fun i => (s' i : ℝ))
        (by simp only [h0, h0']) (by simp only [h1, h1']) (by simp only [h2, h1'])
        (by simp only [h0, h0']) (by simp only [h1, h1']) (by simp only [h2, h1'])
      exact ⟨threeType_isEvolutionarilyStable_high hn hv hvc hA hB hE hxA s h0 h1 h2,
        (twoType_isEvolutionarilyStable_high hn hv hvc hA hB' hxA s' h0' h1').1, m0, m1⟩

end Domains.Biology.CancerGenomics.HawkDoveHeterogeneity

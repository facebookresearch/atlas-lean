/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.BinomialNumeratorCoefficients
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # The six corrected generating expressions for few-reticulation networks

The coefficient calculation starts from the six explicit series, not from a definition of
a network count by its claimed closed form. The identification of these expressions with
network-count generating functions is the combinatorial result of the cited paper.
-/

@[expose] public section

namespace PhylogeneticNetwork

open PowerSeries

/-- In increasing degree order, the integer coefficients of the first numerator `a` for
`k = j+1` reticulations (`j=0,1,2`); `normal = false` selects tree-child networks and
`normal = true` normal networks. The numerator variable is `x=z²`. In order of `k`, the
tree-child polynomials are `x`, `-x⁴+8x³`, `-35x⁶+175x⁵`; the normal polynomials are
`2-3x`, `11x⁴-66x³+50x²-8x`, `877x⁶-3065x⁵+2392x⁴-628x³+64x²`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 260,
Theorems 1.1–1.2, https://ajc.maths.uq.edu.au/v81.p257. -/
def numeratorA (normal : Bool) (j : Fin 3) : List ℤ :=
  if normal then ![[2,-3], [0,-8,50,-66,11], [0,0,64,-628,2392,-3065,877]] j
  else ![[0,1], [0,0,0,8,-1], [0,0,0,0,0,175,-35]] j

/-- In increasing degree order, the integer coefficients of the second numerator `b` for
`k = j+1` reticulations (`j=0,1,2`), with `false` for tree-child and `true` for normal
networks. The numerator variable is `x=z²`; this term enters with a minus sign. In order
of `k`, the tree-child polynomials are `x`, `8x³`, `34x⁶+175x⁵`; the normal polynomials
are `2-x`, `-28x³+42x²-8x`, `110x⁶-1455x⁵+1860x⁴-564x³+64x²`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 260,
Theorems 1.1–1.2, https://ajc.maths.uq.edu.au/v81.p257. -/
def numeratorB (normal : Bool) (j : Fin 3) : List ℤ :=
  if normal then ![[2,-1], [0,-8,42,-28], [0,0,64,-564,1860,-1455,110]] j
  else ![[0,1], [0,0,0,8], [0,0,0,0,0,175,34]] j

/-- The rational factor `r(x)` for `k=j+1` (`j=0,1,2`), with
`false` for tree-child, `true` for normal. Input `x` is rational; division is totalized
as usual in Lean. With `d=3(2x-1)`, the tree-child factors are `x`,
`x(x-1)(x-2)(3x-1)/d`, `x²(x-1)(x-2)(x-3)(x-4)/d`; the normal factors are `x+2`,
`x(3x-7)(x²+9x-4)/d`, `x(x-1)(x⁴+15x³-158x²+324x+40)/d`. The count formulas use
natural indices at least one, so `d` does not vanish there.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 262,
Theorems 2.1–2.2, https://ajc.maths.uq.edu.au/v81.p257. -/
def rationalFactor (normal : Bool) (j : Fin 3) (x : ℚ) : ℚ :=
  if normal then ![x+2, x*(3*x-7)*(x^2+9*x-4)/(3*(2*x-1)),
    x*(x-1)*(x^4+15*x^3-158*x^2+324*x+40)/(3*(2*x-1))] j
  else ![x, x*(x-1)*(x-2)*(3*x-1)/(3*(2*x-1)),
    x^2*(x-1)*(x-2)*(x-3)*(x-4)/(3*(2*x-1))] j

/-- The polynomial part `p(x)` at a rational argument for `k=j+1` (`j=0,1,2`), with
`false` for tree-child, `true` for normal. It is multiplied by `-2^n` in the odd
coefficient at index `n`. In order of `k`, the tree-child factors are `1/2`,
`(x-1)(x-2)/2`, `(x-2)(x-3)(x-4)(48x-65)/192`; the normal factors are `3/2`,
`(x+1)(3x-7)/2`, `(144x⁴-751x³-1089x²+9106x-7080)/192`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 262,
Theorems 2.1–2.2, https://ajc.maths.uq.edu.au/v81.p257. -/
def polynomialFactor (normal : Bool) (j : Fin 3) (x : ℚ) : ℚ :=
  if normal then ![3/2, (x+1)*(3*x-7)/2,
    (144*x^4-751*x^3-1089*x^2+9106*x-7080)/192] j
  else ![1/2, (x-1)*(x-2)/2, (x-2)*(x-3)*(x-4)*(48*x-65)/192] j

/-- For `k=j+1` in `1,2,3`, write `a,b` for the numerators selected by `normal` (`false`
for tree-child and `true` for normal). The formal rational series is `z` times
`a(x)(1-2x)^(1/2-2k) - b(x)(1-2x)^(1-2k)` at `x=z²`. Fractional powers use the
binomial expansion with constant coefficient one. This defines the explicit expression,
not the cardinality of a family of graphs.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), pp. 259–260,
(1.3), (1.5) and Theorems 1.1–1.2, https://ajc.maths.uq.edu.au/v81.p257. -/
noncomputable def fewReticulationSeries (normal : Bool) (j : Fin 3) : PowerSeries ℚ :=
  X * expand 2 (by decide) (intNumerator X (numeratorA normal j) *
    twoBinomialPower (1/2 - 2*(j.val+1 : ℚ)) - intNumerator X (numeratorB normal j) *
    twoBinomialPower (1 - 2*(j.val+1 : ℚ)))

private def lowerFactor (r x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => (r-j-x)/(r-j) * lowerFactor r x j

private theorem lower_coeff (r : ℚ) (hr : r < 0) (n j : ℕ) :
    coeff n (twoBinomialPower (r-j)) = coeff n (twoBinomialPower r) * lowerFactor r n j := by
  induction j with
  | zero => simp [lowerFactor]
  | succ j ih =>
    have nz : r-(j : ℚ) ≠ 0 := by have := Nat.cast_nonneg (α := ℚ) j; linarith
    have h := coeff_twoBinomialPower_lower (r-j) n
    have e := (eq_div_iff nz).2 ((mul_comm _ _).trans h)
    rw [Nat.cast_add_one, ← sub_sub, e, ih, lowerFactor]
    ring

private theorem coeff_neg_one (n : ℕ) : coeff n (twoBinomialPower (-1)) = 2^n := by
  induction n with
  | zero => simp [twoBinomialPower, coeff_rescale]
  | succ n ih =>
    have h := coeff_twoBinomialPower_succ (-1) n
    rw [ih] at h
    apply mul_left_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)
    rw [pow_succ]
    linear_combination h

private theorem coeff_one_half (n : ℕ) (hn : 1 ≤ n) :
    coeff n (twoBinomialPower (1/2)) = (n.centralBinom / (2:ℚ)^n) / (1-2*n) := by
  have h := coeff_twoBinomialPower_lower (1/2) n
  norm_num at h
  rw [coeff_twoBinomialPower_neg_half] at h
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  apply (eq_div_iff (by linarith)).2
  linear_combination -2 * h

set_option maxHeartbeats 2400000 in
-- Normalizing the six finite differences expands polynomials of degree up to six.
/-- For `k=j+1` in `1,2,3` and either network class, the coefficient of degree `2n+1` of
the explicit corrected series equals `choose (2n) n · r(n) / 2^n - 2^n · p(n)`.
It holds for `n ≥ 1` when `k ≤ 2` and for `n ≥ 2` when `k=3`. This is an identity of
formal rational power series coefficients, not an assumption equating a graph count to a
formula. For a vertex-labeled exponential generating function the coefficient is the
vertex-labeled count divided by `(2n+1)!`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), pp. 259–262,
(1.4), (1.6) and Theorems 2.1–2.2, https://ajc.maths.uq.edu.au/v81.p257. -/
theorem coeff_fewReticulationSeries_odd (normal : Bool) (j : Fin 3) (n : ℕ)
    (hn : 1 ≤ n) (hthree : j = 2 → 2 ≤ n) :
    coeff (2*n+1) (fewReticulationSeries normal j) =
      (n.centralBinom / (2:ℚ)^n) * rationalFactor normal j n -
        2^n * polynomialFactor normal j n := by
  rw [fewReticulationSeries, coeff_succ_X_mul, coeff_expand_mul, map_sub,
    coeff_intNumerator_mul_twoBinomialPower, coeff_intNumerator_mul_twoBinomialPower]
  by_cases hsmall : n = 1
  · subst n
    have linearTerm (a : ℚ) : coeff 1 (twoBinomialPower a) = -2*a := by
      rw [twoBinomialPower, coeff_rescale, binomialSeries_coeff, Ring.choose_one_right]
      simp [smul_eq_mul]
    fin_cases j <;> cases normal <;>
      norm_num [numeratorA, numeratorB, rationalFactor, polynomialFactor, numeratorDifferences,
        linearTerm, Nat.centralBinom, Nat.choose] at *
  have hn' : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have dpos : 2*(n:ℚ)-1 ≠ 0 := by linarith
  have dneg : 1-2*(n:ℚ) ≠ 0 := by linarith
  have cplus := coeff_one_half n hn
  have h1 := lower_coeff (-(1/2)) (by norm_num) n 1
  have h2 := lower_coeff (-(1/2)) (by norm_num) n 2
  have h3 := lower_coeff (-(1/2)) (by norm_num) n 3
  have h4 := lower_coeff (-(1/2)) (by norm_num) n 4
  have h5 := lower_coeff (-(1/2)) (by norm_num) n 5
  have i1 := lower_coeff (-1) (by norm_num) n 1
  have i2 := lower_coeff (-1) (by norm_num) n 2
  have i3 := lower_coeff (-1) (by norm_num) n 3
  have i4 := lower_coeff (-1) (by norm_num) n 4
  norm_num [lowerFactor] at h1 h2 h3 h4 h5 i1 i2 i3 i4
  have cz : coeff n (twoBinomialPower 0) = 0 := by
    simp [twoBinomialPower, coeff_one]
    omega
  have co : coeff n (twoBinomialPower 1) = 0 := by
    have e : binomialSeries ℚ (1 : ℚ) = 1 + X := by
      simpa using (binomialSeries_nat (R := ℚ) (A := ℚ) 1)
    simp [twoBinomialPower, e, coeff_one, coeff_X, hsmall]
    omega
  fin_cases j <;> cases normal <;>
    norm_num [numeratorA, numeratorB, polynomialFactor, rationalFactor, numeratorDifferences] <;>
    simp only [h1, h2, h3, h4, h5, i1, i2, i3, i4, cplus, cz, co,
      coeff_neg_one, coeff_twoBinomialPower_neg_half] <;>
    field_simp <;> ring

end PhylogeneticNetwork

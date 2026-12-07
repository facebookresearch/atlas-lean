/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equilibria of the `d`-player two-strategy replicator–mutator dynamics

In an infinite population with two strategies at frequencies `x` and `1 - x`, individuals play
in random groups of `d ≥ 2`. A focal player of the first strategy facing `k` co-players of that
strategy earns `a k`, one of the second strategy earns `b k`, and the average payoffs are the
Bernstein sums `f₁ x = ∑_{k<d} a k C(d-1, k) x^k (1-x)^{d-1-k}` and `f₂` with `b`. With a
symmetric mutation probability `q`, the replicator–mutator field is

  `ẋ = q ((1 - x) f₂ x - x f₁ x) + x (1 - x) (f₁ x - f₂ x)`.

The substitution `t = x / (1 - x)` is a bijection from `(0, 1)` onto the positive reals and
turns the interior equilibria into the positive roots of a polynomial of degree `d + 1`, so
Descartes' rule of signs bounds their number. For two players the equilibria are `x = 0` and
the roots in `(0, 1]` of an explicit quadratic, which gives exactly two equilibria in the
Snowdrift and Harmony games.

## Main results

* `replicatorMutatorField_eq_zero_iff`: `x ∈ (0, 1)` is an equilibrium exactly when
  `x / (1 - x)` is a root of `equilibriumPoly`;
* `card_equilibria_le_signVariations`: the number of interior equilibria, and the number of
  positive roots counted with multiplicity, are at most the number of sign changes of the
  coefficients of `equilibriumPoly`;
* `replicatorMutatorField_eq_zero_of_equilibriumPoly_eq_zero`: a zero equilibrium polynomial
  makes every interior point an equilibrium;
* `replicatorMutatorField_two`, `two_player_dilemma_equilibria`: the two-player field factors
  as `x` times a quadratic whose value at `1` is `-q`, and the Snowdrift and Harmony games have
  exactly one interior equilibrium besides `x = 0`;
* `deriv_replicatorMutatorField_two`: in those games the field's derivative is positive at
  `x = 0` and negative at every interior equilibrium.

## Implementation notes

`equilibriumPoly` is written in closed form, `q (1 + X) (X A - B) - X (A - B)` for the payoff
polynomials `A` and `B`; its coefficients are the `c k` of the source, with `c 0 = -q b 0`,
`c (d+1) = q a (d-1)` and `c k = q a (k-2) C(d-1, k-2) + (q-1) (a (k-1) - b (k-1)) C(d-1, k-1)
- q b k C(d-1, k)` in between. The parity half of Descartes' rule, Avendaño's exact count by
the sign changes of `(t + 1)^n P` and the expected number of equilibria in random games are
stated in `WantedExt.Biology.ReplicatorMutatorEquilibriaWanted`.

The undocumented `payoffPoly`, `eval_payoffPoly`, `payoffAvg_div`, `dilemmaRow` and
`dilemmaCol` are the payoff generating polynomial, its values, the substituted average payoff
and the two-player payoff sequences.

## References

* M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation in
  deterministic and random games*, arXiv:1904.09805 (2019), Sections 2.1 to 2.3.
-/

@[expose] public section

open Finset Polynomial

namespace Domains.Biology.Dynamics.ReplicatorMutator

/-- The average payoff of a focal player of the first strategy in a `d`-player game where the
frequency of that strategy is `x`: `∑_{k<d} a k * C(d-1, k) * x ^ k * (1 - x) ^ (d - 1 - k)`,
the payoff `a k` against `k` co-players of the first strategy, averaged over the binomial law
of the number of such co-players.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation
in deterministic and random games*, arXiv:1904.09805 (2019), Section 2.1. -/
noncomputable def payoffAvg (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range d, a k * ((d - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (d - 1 - k)

/-- The replicator–mutator field of a `d`-player two-strategy game with payoff sequences `a` and
`b` and symmetric mutation probability `q`:

  `q ((1 - x) f₂ x - x f₁ x) + x (1 - x) (f₁ x - f₂ x)`,

where `f₁ = payoffAvg d a` and `f₂ = payoffAvg d b`.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.1, the replicator–mutator
equation. -/
noncomputable def replicatorMutatorField (d : ℕ) (q : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  q * ((1 - x) * payoffAvg d b x - x * payoffAvg d a x) +
    x * (1 - x) * (payoffAvg d a x - payoffAvg d b x)

-- The generating polynomial `∑_{k<d} a k C(d-1, k) X ^ k` of the payoffs.
@[nolint docBlame]
noncomputable def payoffPoly (d : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ range d, C (a k * ((d - 1).choose k : ℝ)) * X ^ k

/-- The equilibrium polynomial of the `d`-player two-strategy replicator–mutator dynamics:

  `P = q (1 + X) (X A - B) - X (A - B)`,

for the payoff polynomials `A = ∑_{k<d} a k C(d-1, k) X ^ k` and `B = ∑_{k<d} b k C(d-1, k) X ^ k`.
Its coefficients are the `c k` of the source.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.1, the polynomial whose
positive roots are the interior equilibria. -/
noncomputable def equilibriumPoly (d : ℕ) (q : ℝ) (a b : ℕ → ℝ) : Polynomial ℝ :=
  C q * (1 + X) * (X * payoffPoly d a - payoffPoly d b) -
    X * (payoffPoly d a - payoffPoly d b)

-- The payoff polynomial evaluates to the payoff sum.
@[nolint docBlame]
theorem eval_payoffPoly (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (payoffPoly d a).eval t = ∑ k ∈ range d, a k * ((d - 1).choose k : ℝ) * t ^ k := by
  rw [payoffPoly, eval_finsetSum]
  exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X]

-- With `x = t / (1 + t)`, the average payoff is the payoff polynomial divided by `(1 + t)^{d-1}`.
-- With `x = t / (1 + t)`, the average payoff is the payoff polynomial over `(1 + t)^{d-1}`.
@[nolint docBlame]
theorem payoffAvg_div (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    payoffAvg d a (t / (1 + t)) =
      (payoffPoly d a).eval t / (1 + t) ^ (d - 1) := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  rw [payoffAvg, eval_payoffPoly, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d - 1 := by
    have := mem_range.1 hk
    omega
  have hx : (1 : ℝ) - t / (1 + t) = 1 / (1 + t) := by
    rw [eq_div_iff (ne_of_gt h1), sub_mul, div_mul_cancel₀ _ (ne_of_gt h1)]
    ring
  have hsplit : (1 + t) ^ (d - 1) = (1 + t) ^ k * (1 + t) ^ (d - 1 - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hx, div_pow, div_pow, one_pow, hsplit]
  field_simp

/-- **Interior equilibria are the positive roots of the equilibrium polynomial.** For `d ≥ 1`,
payoff sequences `a` and `b`, a mutation probability `q` and `x ∈ (0, 1)`, writing `t = x / (1 - x)`
for the corresponding positive number,

  `replicatorMutatorField d q a b x = 0 ↔ (equilibriumPoly d q a b).eval t = 0`,

and `x ↦ x / (1 - x)` is a bijection from `(0, 1)` onto the positive reals, with inverse
`t ↦ t / (1 + t)`.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.1: the substitution
`t = x / (1 - x)` turns the interior equilibria into the positive roots of the polynomial. -/
theorem replicatorMutatorField_eq_zero_iff (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (a b : ℕ → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    replicatorMutatorField d q a b x = 0 ↔
      (equilibriumPoly d q a b).eval (x / (1 - x)) = 0 := by
  set t : ℝ := x / (1 - x) with hts
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have ht : 0 < t := by rw [hts]; positivity
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have h1tx : 1 + t = 1 / (1 - x) := by
    rw [hts, eq_div_iff (ne_of_gt h1x)]
    field_simp
    ring
  have hxt : x = t / (1 + t) := by
    rw [hts, h1tx, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (ne_of_gt h1x)]
  have hpow : (0 : ℝ) < (1 + t) ^ (d + 1) := by positivity
  have hkey : replicatorMutatorField d q a b x =
      -((equilibriumPoly d q a b).eval t) / (1 + t) ^ (d + 1) := by
    rw [replicatorMutatorField, hxt, payoffAvg_div d hd a ht, payoffAvg_div d hd b ht,
      equilibriumPoly]
    simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_C]
    have hsucc : (1 + t) ^ (d + 1) = (1 + t) ^ (d - 1) * (1 + t) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    have h1 : (1 : ℝ) - t / (1 + t) = 1 / (1 + t) := by
      rw [eq_div_iff (ne_of_gt h1t), sub_mul, div_mul_cancel₀ _ (ne_of_gt h1t)]
      ring
    rw [h1, hsucc]
    field_simp
    ring
  rw [hkey, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith [neg_eq_zero.1 h]
    · exact absurd h (ne_of_gt hpow)
  · intro h
    exact Or.inl (by rw [h, neg_zero])

/-! ### The Descartes bound on the number of interior equilibria -/

/-- **Descartes bound on the interior equilibria.** For `d ≥ 1` and a nonzero equilibrium
polynomial, the number of interior equilibria, which are the distinct positive roots of that
polynomial, is at most the number of sign changes of its coefficient sequence; the positive
roots counted with multiplicity are at most that number too.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Lemma 2.5, which also states that
the number of positive roots counted with multiplicity is the number of sign changes or smaller
by an even number; the parity statement is not proved here. The bound itself is Descartes' rule
of signs, `Polynomial.roots_countP_pos_le_signVariations`; the reduction to positive roots is
`replicatorMutatorField_eq_zero_iff`. -/
theorem card_equilibria_le_signVariations (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (a b : ℕ → ℝ)
    (hP : equilibriumPoly d q a b ≠ 0) :
    ((equilibriumPoly d q a b).roots.toFinset.filter (0 < ·)).card ≤
        (equilibriumPoly d q a b).signVariations ∧
      (equilibriumPoly d q a b).roots.countP (0 < ·) ≤
        (equilibriumPoly d q a b).signVariations := by
  classical
  refine ⟨le_trans ?_ (roots_countP_pos_le_signVariations _), roots_countP_pos_le_signVariations _⟩
  calc ((equilibriumPoly d q a b).roots.toFinset.filter (0 < ·)).card
      = ((equilibriumPoly d q a b).roots.filter (0 < ·)).toFinset.card := by
        congr 1
        ext r
        simp [Multiset.mem_toFinset, Multiset.mem_filter, and_comm]
    _ ≤ Multiset.card ((equilibriumPoly d q a b).roots.filter (0 < ·)) :=
        Multiset.toFinset_card_le _
    _ = (equilibriumPoly d q a b).roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm

/-- **A vanishing equilibrium polynomial makes every interior point an equilibrium.** For
`d ≥ 1`, if the equilibrium polynomial is the zero polynomial, then every `x ∈ (0, 1)` is an
equilibrium of the replicator–mutator field.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Lemma 2.5, the degenerate case; the
proof is derived here, from `replicatorMutatorField_eq_zero_iff`. -/
theorem replicatorMutatorField_eq_zero_of_equilibriumPoly_eq_zero (d : ℕ) (hd : 1 ≤ d) (q : ℝ)
    (a b : ℕ → ℝ) (hP : equilibriumPoly d q a b = 0) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    replicatorMutatorField d q a b x = 0 :=
  (replicatorMutatorField_eq_zero_iff d hd q a b hx0 hx1).2 (by rw [hP, eval_zero])

/-! ### Two-player social dilemmas -/

-- The payoff sequences of the two-player game with payoffs `a₁₁ = 1`, `a₁₂ = S`, `a₂₁ = T`
-- and `a₂₂ = 0`.
@[nolint docBlame]
noncomputable def dilemmaRow (S : ℝ) : ℕ → ℝ := fun k => if k = 0 then S else 1

@[nolint docBlame]
noncomputable def dilemmaCol (T : ℝ) : ℕ → ℝ := fun k => if k = 0 then 0 else T

/-- **The two-player social dilemma field factors through a quadratic.** For a two-player game
with payoffs `a₁₁ = 1`, `a₁₂ = S`, `a₂₁ = T` and `a₂₂ = 0` and a mutation probability `q`,

  `replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x =
    x ((T + S - 1) x² + (1 - T - 2 S + q (S - 1 - T)) x + (S + q (T - S)))`

for every `x`, and the quadratic takes the value `-q` at `x = 1`.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.2, the two-player case;
the factorization and the value at `1` are derived here. -/
theorem replicatorMutatorField_two (q T S x : ℝ) :
    replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x =
        x * ((T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x + (S + q * (T - S))) ∧
      (T + S - 1) * (1 : ℝ) ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * 1 + (S + q * (T - S)) =
        -q := by
  constructor
  · simp only [replicatorMutatorField, payoffAvg, dilemmaRow, dilemmaCol,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  · ring

-- A quadratic that is positive at `0` and negative at `1` has exactly one root in `(0, 1)`.
private theorem exists_unique_root_Ioo {A B C : ℝ} (h0 : 0 < C) (h1 : A + B + C < 0) :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ A * x ^ 2 + B * x + C = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => A * x ^ 2 + B * x + C) (Set.Icc 0 1) := by fun_prop
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Ioo (0 : ℝ) 1, A * r ^ 2 + B * r + C = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (A * 1 ^ 2 + B * 1 + C) (A * 0 ^ 2 + B * 0 + C) := by
      constructor <;> simpa using by linarith
    obtain ⟨r, hr, hval⟩ := intermediate_value_Ioo' (zero_le_one' ℝ) hcont hmem
    exact ⟨r, hr, hval⟩
  refine ⟨r, ⟨hr, hr0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  by_contra hne
  -- two distinct roots in `(0, 1)` force the quadratic to be positive at `1`
  have hsub : A * (r ^ 2 - y ^ 2) + B * (r - y) = 0 := by linarith
  have hry : r - y ≠ 0 := fun h => hne (by linarith [sub_eq_zero.1 h])
  have hB : B = -(A * (r + y)) := by
    have hfac : (r - y) * (A * (r + y) + B) = 0 := by ring_nf; linarith [hsub]
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd h hry
    · linarith
  have hC : C = A * (r * y) := by
    rw [hB] at hr0
    nlinarith [hr0]
  have hApos : 0 < A := by
    have hry' : 0 < r * y := mul_pos hr.1 hy.1
    nlinarith [hC, h0]
  have h1' : A + B + C = A * ((1 - r) * (1 - y)) := by rw [hB, hC]; ring
  nlinarith [mul_pos (sub_pos.2 hr.2) (sub_pos.2 hy.2), hApos, h1, h1']

/-- **Snowdrift and Harmony games have exactly one interior equilibrium.** Take a two-player
game with payoffs `a₁₁ = 1`, `a₁₂ = S`, `a₂₁ = T` and `a₂₂ = 0`, and a mutation probability
`0 < q < 1/2`. If `2 ≥ T > 1 > S > 0` (the Snowdrift game) or `1 > T ≥ 0` and `1 ≥ S > 0` (the
Harmony game), then `x = 0` is an equilibrium of the replicator–mutator field and there is
exactly one `x ∈ (0, 1)` that is one, so the equilibria in `[0, 1)` are exactly two.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.2, which states two
equilibria for the Snowdrift game and "one or two" for the Harmony game; the proof here, from
`replicatorMutatorField_two` and the signs of the quadratic at `0` and `1`, gives exactly two
in both cases. Stability of the equilibria is not stated here. -/
theorem two_player_dilemma_equilibria {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : (T ≤ 2 ∧ 1 < T ∧ S < 1 ∧ 0 < S) ∨ (T < 1 ∧ 0 ≤ T ∧ S ≤ 1 ∧ 0 < S)) :
    replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) 0 = 0 ∧
      ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
        replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x = 0 := by
  have hfac := fun x => (replicatorMutatorField_two q T S x).1
  have h0 : 0 < S + q * (T - S) := by
    rcases hgame with ⟨-, hT, hS, hS0⟩ | ⟨hT, hT0, hS, hS0⟩
    · nlinarith
    · nlinarith
  have h1 : (T + S - 1) + (1 - T - 2 * S + q * (S - 1 - T)) + (S + q * (T - S)) < 0 := by
    have := (replicatorMutatorField_two q T S 1).2
    nlinarith [this]
  obtain ⟨r, ⟨hr, hr0⟩, huniq⟩ := exists_unique_root_Ioo h0 h1
  refine ⟨by rw [hfac 0]; ring, r, ⟨hr, by rw [hfac r, hr0, mul_zero]⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  refine huniq y ⟨hy, ?_⟩
  rw [hfac y] at hy0
  rcases mul_eq_zero.1 hy0 with h | h
  · exact absurd h (ne_of_gt hy.1)
  · exact h

/-- **The two-player equilibria are unstable at the boundary and stable inside.** In a
two-player game with payoffs `a₁₁ = 1`, `a₁₂ = S`, `a₂₁ = T` and `a₂₂ = 0` and a mutation
probability `0 < q < 1/2`, in the Snowdrift game (`2 ≥ T > 1 > S > 0`) and in the Harmony game
(`1 > T ≥ 0`, `1 ≥ S > 0`), the derivative of the replicator–mutator field is positive at
`x = 0` and negative at every equilibrium `x ∈ (0, 1)`. This is the linearization criterion:
the equilibrium `x = 0` is repelling and the interior equilibrium attracting.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.2, which calls `x = 0`
unstable and the interior equilibrium stable in the Snowdrift game. The derivative signs are
derived here; stability in the sense of a solution of the differential equation is not stated
here. -/
theorem deriv_replicatorMutatorField_two {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : (T ≤ 2 ∧ 1 < T ∧ S < 1 ∧ 0 < S) ∨ (T < 1 ∧ 0 ≤ T ∧ S ≤ 1 ∧ 0 < S)) :
    0 < deriv (replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T)) 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x = 0 →
        deriv (replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T)) x < 0 := by
  set A : ℝ := T + S - 1 with hA
  set B : ℝ := 1 - T - 2 * S + q * (S - 1 - T) with hB
  set C : ℝ := S + q * (T - S) with hC
  have hfun : replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) =
      fun x => A * x ^ 3 + B * x ^ 2 + C * x := by
    funext x
    rw [(replicatorMutatorField_two q T S x).1]
    ring
  have hderiv : ∀ x : ℝ, deriv (replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T)) x =
      3 * A * x ^ 2 + 2 * B * x + C := by
    intro x
    rw [hfun]
    have h : HasDerivAt (fun x : ℝ => A * x ^ 3 + B * x ^ 2 + C * x)
        (3 * A * x ^ 2 + 2 * B * x + C) x := by
      have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * x ^ (3 - 1)) x := hasDerivAt_pow 3 x
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have hid : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
      have := ((hp3.const_mul A).add (hp2.const_mul B)).add (hid.const_mul C)
      convert this using 1
      push_cast
      ring
    rw [h.deriv]
  have h0 : 0 < C := by
    rcases hgame with ⟨-, hT, hS, hS0⟩ | ⟨hT, hT0, hS, hS0⟩
    · rw [hC]; nlinarith
    · rw [hC]; nlinarith
  have h1 : A + B + C < 0 := by
    have := (replicatorMutatorField_two q T S 1).2
    rw [hA, hB, hC]
    nlinarith [this]
  refine ⟨by rw [hderiv]; simpa using h0, fun x hx hx0 => ?_⟩
  have hroot : A * x ^ 2 + B * x + C = 0 := by
    rw [(replicatorMutatorField_two q T S x).1] at hx0
    rcases mul_eq_zero.1 hx0 with h | h
    · exact absurd h (ne_of_gt hx.1)
    · exact h
  rw [hderiv]
  -- `A x² + B x + C = 0` with `C > 0` and `A + B + C < 0` forces `2 A x + B < 0`
  have hi : A * x + B < 0 := by
    have hxpos := hx.1
    nlinarith [hroot, h0, hxpos]
  have hii : A + A * x + B < 0 := by
    have hx1 : x < 1 := hx.2
    nlinarith [hroot, h1, hx1]
  have hlin : 2 * A * x + B < 0 := by
    rcases le_or_gt A 0 with hA0 | hA0
    · nlinarith [hx.1, hi]
    · nlinarith [hx.1, hx.2, hii]
  nlinarith [hx.1, hroot, hlin]

end Domains.Biology.Dynamics.ReplicatorMutator





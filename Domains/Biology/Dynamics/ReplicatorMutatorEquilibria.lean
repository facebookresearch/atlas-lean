/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import MathlibExt.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma
public import MathlibExt.Analysis.ODE.ScalarStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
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

For `d ≥ 1`, the substitution `t = x / (1 - x)` maps the interior equilibria bijectively onto the
positive roots of a polynomial of degree at most `d + 1`, so Descartes' rule of signs bounds
their number. For two players the equilibria are `x = 0` and the roots in `(0, 1]` of an explicit
quadratic; for `0 < q < 1/2`, the Snowdrift and Harmony games have exactly two equilibria in
`[0, 1]`, the repelling `x = 0` and an attracting interior one.

## Main results

* `coeff_equilibriumPoly`: for `d ≥ 2`, the coefficients of `equilibriumPoly` are the source's
  `c 0, …, c (d+1)`, and the higher ones vanish;
* `replicatorMutatorField_eq_zero_iff`: for `d ≥ 1`, `x ∈ (0, 1)` is an equilibrium exactly when
  `x / (1 - x)` is a root of `equilibriumPoly`;
* `encard_equilibria`: for `d ≥ 1` and a nonzero equilibrium polynomial, `x ↦ x / (1 - x)` maps
  the interior equilibria bijectively onto the positive roots, so their number is the number of
  distinct positive roots;
* `card_equilibria_le_signVariations`: for `d ≥ 1` and a nonzero equilibrium polynomial, the
  number of sign changes of its coefficients is the number of its positive roots counted with
  multiplicity plus an even number, and the number of interior equilibria is at most the number of
  positive roots counted with multiplicity;
* `encard_equilibria_eq_roots_countP_pos`: when moreover every positive root is simple, the
  number of interior equilibria is the number of positive roots counted with multiplicity;
* `replicatorMutatorField_eq_zero_of_equilibriumPoly_eq_zero`: for `d ≥ 1`, a zero equilibrium
  polynomial makes every interior point an equilibrium;
* `replicatorMutatorField_two`, `quadratic_two_at_one`: the two-player field with payoffs
  `a₁₁ = 1`, `a₁₂ = S`, `a₂₁ = T`, `a₂₂ = 0` is the first component of the field of
  `Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma`, and is `x` times a quadratic whose
  value at `1` is `-q`;
* `numEquilibria_eq_two`: for `0 < q < 1/2`, the Snowdrift and Harmony games have exactly two
  equilibria in `[0, 1]`;
* `stability_two_player`: in those games, solutions defined for all `t ≥ 0` that start just above
  `0` leave a neighbourhood of `0`, and those that start near an interior equilibrium converge to
  it exponentially.

## Implementation notes

`equilibriumPoly` is written in closed form, `q (1 + X) (X A - B) - X (A - B)` for the payoff
polynomials `A` and `B`; `coeff_equilibriumPoly` identifies its coefficients with the source's
`c k`, with `c 0 = -q b 0`, `c (d+1) = q a (d-1)` and `c k = q a (k-2) C(d-1, k-2) +
(q-1) (a (k-1) - b (k-1)) C(d-1, k-1) - q b k C(d-1, k)` in between. The definitions take any
group size `d`, any real `q` and any real payoffs; the source works with `d ≥ 2` and
`0 ≤ q ≤ 1/2`. The parity half of Descartes' rule and the monotonicity of the sign changes of
`(X + 1) ^ n * P` are the generic `Polynomial.exists_signVariations_eq_roots_countP_pos_add_two_mul`
and `Polynomial.antitone_signVariations_X_add_one_pow_mul`. Avendaño's limit of those sign
changes and the expected number of equilibria in random games are stated in
`WantedExt.Biology.ReplicatorMutatorEquilibriaWanted`.

The undocumented `payoffPoly`, `dilemmaRow` and `dilemmaCol` are the payoff generating
polynomial and the two-player payoff sequences.

## References

* M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation in
  deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663, Sections 2.2
  and 2.3; the equation and theorem numbers quoted here are those of the preprint,
  arXiv:1904.09805v2.
-/
@[expose] public section

open Finset Polynomial

namespace Domains.Biology.Dynamics.ReplicatorMutator

/-- **Average payoff of a strategy in a `d`-player game.** For a natural number `d`, a real
sequence `a` and a real `x`,

  `payoffAvg d a x = ∑_{k<d} a k * C(d-1, k) * x ^ k * (1 - x) ^ (d - 1 - k)`.

Source: introduced here, for the average payoff of M. H. Duong and T. A. Han, *On equilibrium
properties of the replicator–mutator equation in deterministic and random games*, Dynamic Games
and Applications 10 (2019) 641–663, Section 2.3, Equation (12) in the numbering of
arXiv:1904.09805v2, which is stated there for a frequency `0 ≤ x ≤ 1`, a group size `d ≥ 2` and
the payoffs `a 0, …, a (d-1)` of a focal player against `k` co-players of its own strategy. -/
noncomputable def payoffAvg (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range d, a k * ((d - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (d - 1 - k)

/-- **Replicator–mutator field of a `d`-player two-strategy game.** For a natural number `d`
and reals `q` and `x`, with `f₁ = payoffAvg d a` and `f₂ = payoffAvg d b`,

  `replicatorMutatorField d q a b x =
    q ((1 - x) f₂ x - x f₁ x) + x (1 - x) (f₁ x - f₂ x)`.

Source: introduced here, for the right-hand side of the replicator–mutator equation of M. H. Duong
and T. A. Han, *On equilibrium properties of the replicator–mutator equation in deterministic and
random games*, Dynamic Games and Applications 10 (2019) 641–663, Section 2.3, Equation (13) in the
numbering of arXiv:1904.09805v2, which is stated there for a frequency `0 ≤ x ≤ 1`, a group size
`d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`. -/
noncomputable def replicatorMutatorField (d : ℕ) (q : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  q * ((1 - x) * payoffAvg d b x - x * payoffAvg d a x) +
    x * (1 - x) * (payoffAvg d a x - payoffAvg d b x)

-- The generating polynomial `∑_{k<d} a k C(d-1, k) X ^ k` of the payoffs.
@[nolint docBlame]
noncomputable def payoffPoly (d : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ range d, C (a k * ((d - 1).choose k : ℝ)) * X ^ k

/-- **Equilibrium polynomial of the `d`-player two-strategy replicator–mutator dynamics.** For
a natural number `d`, a real `q` and real sequences `a` and `b`,

  `equilibriumPoly d q a b = q (1 + X) (X A - B) - X (A - B)`,

where `A = ∑_{k<d} a k C(d-1, k) X ^ k` and `B = ∑_{k<d} b k C(d-1, k) X ^ k`.

Source: introduced here, for the polynomial of M. H. Duong and T. A. Han, *On equilibrium
properties of the replicator–mutator equation in deterministic and random games*, Dynamic Games
and Applications 10 (2019) 641–663, Section 2.3, Equations (17) and (18) in the numbering of
arXiv:1904.09805v2, which is stated there through its coefficients `c 0, …, c (d+1)`, for a group
size `d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`. -/
noncomputable def equilibriumPoly (d : ℕ) (q : ℝ) (a b : ℕ → ℝ) : Polynomial ℝ :=
  C q * (1 + X) * (X * payoffPoly d a - payoffPoly d b) -
    X * (payoffPoly d a - payoffPoly d b)

private theorem eval_payoffPoly (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (payoffPoly d a).eval t = ∑ k ∈ range d, a k * ((d - 1).choose k : ℝ) * t ^ k := by
  rw [payoffPoly, eval_finsetSum]
  exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X]

-- With `x = t / (1 + t)`, the average payoff is the payoff polynomial over `(1 + t)^{d-1}`.
private theorem payoffAvg_div (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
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

-- The coefficients of the payoff polynomial.
private theorem coeff_payoffPoly (d : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (payoffPoly d a).coeff k = if k < d then a k * ((d - 1).choose k : ℝ) else 0 := by
  rw [payoffPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

-- The coefficients of the equilibrium polynomial through those of the payoff polynomials.
private theorem coeff_equilibriumPoly_eq (d : ℕ) (q : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    (equilibriumPoly d q a b).coeff k =
      q * (if 2 ≤ k then (payoffPoly d a).coeff (k - 2) else 0) +
        (q - 1) * (if 1 ≤ k then (payoffPoly d a).coeff (k - 1) -
          (payoffPoly d b).coeff (k - 1) else 0) -
        q * (payoffPoly d b).coeff k := by
  have h : equilibriumPoly d q a b = C q * (X ^ 2 * payoffPoly d a) +
      C (q - 1) * (X ^ 1 * (payoffPoly d a - payoffPoly d b)) - C q * payoffPoly d b := by
    rw [equilibriumPoly, C_sub, C_1]
    ring
  rw [h, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow_mul', coeff_sub]

/-- **Coefficients of the equilibrium polynomial.** For `d ≥ 2`, a real `q` and real sequences `a`
and `b`, the coefficients `c k` of `equilibriumPoly d q a b` are

* `c 0 = -q b 0` and `c 1 = (q - 1) (a 0 - b 0) - q (d - 1) b 1`;
* `c k = q a (k-2) C(d-1, k-2) + (q - 1) (a (k-1) - b (k-1)) C(d-1, k-1) - q b k C(d-1, k)` for
  `2 ≤ k ≤ d - 1`;
* `c d = (q - 1) (a (d-1) - b (d-1)) + q (d - 1) a (d-2)` and `c (d+1) = q a (d-1)`;
* `c k = 0` for `k > d + 1`.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3, Equations (17) and (18) in the numbering of arXiv:1904.09805v2, which define the
polynomial by these coefficients for a group size `d ≥ 2` and a mutation probability
`0 ≤ q ≤ 1/2`. -/
theorem coeff_equilibriumPoly (d : ℕ) (hd : 2 ≤ d) (q : ℝ) (a b : ℕ → ℝ) :
    (equilibriumPoly d q a b).coeff 0 = -q * b 0 ∧
      (equilibriumPoly d q a b).coeff 1 = (q - 1) * (a 0 - b 0) - q * ((d : ℝ) - 1) * b 1 ∧
      (∀ k, 2 ≤ k → k ≤ d - 1 → (equilibriumPoly d q a b).coeff k =
        q * a (k - 2) * ((d - 1).choose (k - 2) : ℝ) +
          (q - 1) * (a (k - 1) - b (k - 1)) * ((d - 1).choose (k - 1) : ℝ) -
          q * b k * ((d - 1).choose k : ℝ)) ∧
      (equilibriumPoly d q a b).coeff d =
        (q - 1) * (a (d - 1) - b (d - 1)) + q * ((d : ℝ) - 1) * a (d - 2) ∧
      (equilibriumPoly d q a b).coeff (d + 1) = q * a (d - 1) ∧
      ∀ k, d + 1 < k → (equilibriumPoly d q a b).coeff k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
  simp only [coeff_equilibriumPoly_eq, coeff_payoffPoly]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [show ¬ 2 ≤ 1 by omega, show 1 ≤ 1 by omega, show 0 < j + 2 by omega,
      show 1 < j + 2 by omega, ite_false, ite_true, Nat.sub_self, Nat.choose_one_right]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    have h1 : j + 2 - 1 = j + 1 := by omega
    rw [h1]
    push_cast
    ring
  · intro k hk2 hkd
    rw [ite_eq_left hk2, ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    have h1 : j + 2 - 2 = j := by omega
    have h2 : j + 2 - 1 = j + 1 := by omega
    rw [h1, h2, Nat.choose_succ_self_right, Nat.choose_self]
    push_cast
    ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 : j + 2 + 1 - 2 = j + 1 := by omega
    have h2 : j + 2 - 1 = j + 1 := by omega
    rw [h1, h2, Nat.choose_self]
    push_cast
    ring
  · intro k hk
    rw [ite_eq_right (show ¬ k - 2 < j + 2 by omega), ite_eq_right (show ¬ k - 1 < j + 2 by omega),
      ite_eq_right (show ¬ k - 1 < j + 2 by omega), ite_eq_right (show ¬ k < j + 2 by omega)]
    simp

/-- **Interior equilibria are the positive roots of the equilibrium polynomial.** For `d ≥ 1`,
payoff sequences `a` and `b`, a mutation probability `q` and `x ∈ (0, 1)`, writing `t = x / (1 - x)`
for the corresponding positive number,

  `replicatorMutatorField d q a b x = 0 ↔ (equilibriumPoly d q a b).eval t = 0`.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3, Equations (14) to (17) in the numbering of arXiv:1904.09805v2, which make this
substitution for a frequency `0 < x < 1`, a group size `d ≥ 2` and a mutation probability
`0 ≤ q ≤ 1/2`. -/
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

/-! ### Counting the interior equilibria -/

/-- **Interior equilibria correspond bijectively to positive roots.** For `d ≥ 1`, a mutation
probability `q`, payoff sequences `a` and `b` and a nonzero equilibrium polynomial `P`, the map
`x ↦ x / (1 - x)` is a bijection from the set of interior equilibria `x ∈ (0, 1)` of the
replicator–mutator field onto the set of positive roots of `P`, and the number of interior
equilibria is the number of distinct positive roots of `P`.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3, Equations (14) to (17) in the numbering of arXiv:1904.09805v2, which substitute
`t = x / (1 - x)` and count the equilibria by the positive roots of the polynomial, for a group
size `d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`; the bijection is derived here. -/
theorem encard_equilibria (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (a b : ℕ → ℝ)
    (hP : equilibriumPoly d q a b ≠ 0) :
    Set.BijOn (fun x : ℝ => x / (1 - x))
        {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0}
        {t : ℝ | 0 < t ∧ (equilibriumPoly d q a b).IsRoot t} ∧
      {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0}.encard =
        (((equilibriumPoly d q a b).roots.toFinset.filter (0 < ·)).card : ℕ∞) := by
  classical
  set E : Set ℝ := {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0} with hE
  set R : Finset ℝ := (equilibriumPoly d q a b).roots.toFinset.filter (0 < ·) with hR
  have hmemR : ∀ t : ℝ, t ∈ R ↔ 0 < t ∧ (equilibriumPoly d q a b).IsRoot t := by
    intro t
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hRset : (R : Set ℝ) = {t : ℝ | 0 < t ∧ (equilibriumPoly d q a b).IsRoot t} := by
    ext t
    exact hmemR t
  have himage : (fun x : ℝ => x / (1 - x)) '' E = (R : Set ℝ) := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
      refine (hmemR _).2 ⟨div_pos hx.1 h1x, ?_⟩
      exact (replicatorMutatorField_eq_zero_iff d hd q a b hx.1 hx.2).1 hx0
    · intro ht
      obtain ⟨ht0, htroot⟩ := (hmemR t).1 ht
      have h1t : (0 : ℝ) < 1 + t := by linarith
      have hx0 : (0 : ℝ) < t / (1 + t) := by positivity
      have hx1 : t / (1 + t) < 1 := by rw [div_lt_one h1t]; linarith
      have hsub : t / (1 + t) / (1 - t / (1 + t)) = t := by
        rw [show (1 : ℝ) - t / (1 + t) = 1 / (1 + t) by
          rw [eq_div_iff (ne_of_gt h1t), sub_mul, div_mul_cancel₀ _ (ne_of_gt h1t)]
          ring]
        rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (ne_of_gt h1t)]
      refine ⟨t / (1 + t), ⟨⟨hx0, hx1⟩, ?_⟩, hsub⟩
      refine (replicatorMutatorField_eq_zero_iff d hd q a b hx0 hx1).2 ?_
      rw [hsub]
      exact htroot
  have hinj : Set.InjOn (fun x : ℝ => x / (1 - x)) E := by
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
    have h1y : (0 : ℝ) < 1 - y := by linarith [hy.2]
    field_simp at hxy
    linarith
  refine ⟨?_, ?_⟩
  · have := hinj.bijOn_image
    rwa [himage, hRset] at this
  · calc E.encard = ((fun x : ℝ => x / (1 - x)) '' E).encard := hinj.encard_image.symm
      _ = (R : Set ℝ).encard := by rw [himage]
      _ = (R.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard R

/-- **Descartes' rule of signs for the interior equilibria.** For `d ≥ 1`, a mutation
probability `q` and payoff sequences `a` and `b` with a nonzero equilibrium polynomial `P`, the
number of sign changes of the coefficients of `P`, zero coefficients disregarded, is the number of
positive roots of `P` counted with multiplicity plus an even number, and the number of interior
equilibria `x ∈ (0, 1)` of the replicator–mutator field is at most the number of positive roots
of `P` counted with multiplicity.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Lemma 2.5 in the numbering of arXiv:1904.09805v2, which states that the number of positive roots
is the number of sign changes of the coefficients or less than it by an even amount, for a group
size `d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`. The parity is
`Polynomial.exists_signVariations_eq_roots_countP_pos_add_two_mul`; the bound on the interior
equilibria is derived here, from `encard_equilibria`. -/
theorem card_equilibria_le_signVariations (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (a b : ℕ → ℝ)
    (hP : equilibriumPoly d q a b ≠ 0) :
    (∃ m : ℕ, (equilibriumPoly d q a b).signVariations =
        (equilibriumPoly d q a b).roots.countP (0 < ·) + 2 * m) ∧
      {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0}.encard ≤
        (equilibriumPoly d q a b).roots.countP (0 < ·) := by
  classical
  refine ⟨exists_signVariations_eq_roots_countP_pos_add_two_mul hP, ?_⟩
  rw [(encard_equilibria d hd q a b hP).2, Nat.cast_le]
  calc ((equilibriumPoly d q a b).roots.toFinset.filter (0 < ·)).card
      = ((equilibriumPoly d q a b).roots.filter (0 < ·)).toFinset.card := by
        rw [Multiset.toFinset_filter]
    _ ≤ Multiset.card ((equilibriumPoly d q a b).roots.filter (0 < ·)) :=
        Multiset.toFinset_card_le _
    _ = (equilibriumPoly d q a b).roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm

/-- **With simple positive roots, the interior equilibria count the positive roots.** For
`d ≥ 1`, a mutation probability `q` and payoff sequences `a` and `b` with a nonzero equilibrium
polynomial `P` whose positive roots all have multiplicity one, the number of interior equilibria
`x ∈ (0, 1)` of the replicator–mutator field is the number of positive roots of `P` counted with
multiplicity.

Source: derived here, from `encard_equilibria`. M. H. Duong and T. A. Han, *On equilibrium
properties of the replicator–mutator equation in deterministic and random games*, Dynamic Games
and Applications 10 (2019) 641–663, Corollary 2.8 in the numbering of arXiv:1904.09805v2,
identify the number of equilibria with the number of positive roots counted with multiplicity. -/
theorem encard_equilibria_eq_roots_countP_pos (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (a b : ℕ → ℝ)
    (hP : equilibriumPoly d q a b ≠ 0)
    (hsimple : ∀ t : ℝ, 0 < t → (equilibriumPoly d q a b).IsRoot t →
      rootMultiplicity t (equilibriumPoly d q a b) = 1) :
    {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0}.encard =
      (equilibriumPoly d q a b).roots.countP (0 < ·) := by
  classical
  rw [(encard_equilibria d hd q a b hP).2, Nat.cast_inj, ← Multiset.toFinset_filter,
    Multiset.countP_eq_card_filter, Multiset.toFinset_card_of_nodup]
  rw [Multiset.nodup_iff_count_le_one]
  intro t
  rw [Multiset.count_filter]
  split_ifs with ht
  · rw [count_roots]
    by_cases hroot : (equilibriumPoly d q a b).IsRoot t
    · rw [hsimple t ht hroot]
    · rw [rootMultiplicity_eq_zero hroot]
      exact zero_le_one
  · exact zero_le_one

/-- **A vanishing equilibrium polynomial makes every interior point an equilibrium.** For
`d ≥ 1`, if the equilibrium polynomial is the zero polynomial, then every `x ∈ (0, 1)` is an
equilibrium of the replicator–mutator field.

Source: derived here, from `replicatorMutatorField_eq_zero_iff`. -/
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

/-- **The two-player field is the social-dilemma field.** For reals `q`, `T`, `S` and `x`, the
replicator–mutator field of the two-player game with payoff sequences `dilemmaRow S` and
`dilemmaCol T` equals the first component of the replicator–mutator field of
`Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma` at the state `(x, 1 - x)`, for the
payoff matrix `payoff T S` and the mutation matrix `mutation q`, and both equal

  `x ((T + S - 1) x ^ 2 + (1 - T - 2 S + q (S - 1 - T)) x + (S + q (T - S)))`.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.2 in the numbering of arXiv:1904.09805v2, which states this cubic and its
factorization, Equations (8) and (9), for `0 ≤ T ≤ 2`, `-1 ≤ S ≤ 1` and `0 ≤ q ≤ 1/2`; the
identification with the field of the other module is derived here. -/
theorem replicatorMutatorField_two (q T S x : ℝ) :
    replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x =
        ReplicatorMutatorSocialDilemma.replicatorMutatorField
          (ReplicatorMutatorSocialDilemma.payoff T S).mulVec
          (ReplicatorMutatorSocialDilemma.mutation q) ![x, 1 - x] 0 ∧
      replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x =
        x * ((T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x +
          (S + q * (T - S))) := by
  have hfield : replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x =
      x * ((T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x +
        (S + q * (T - S))) := by
    simp only [replicatorMutatorField, payoffAvg, dilemmaRow, dilemmaCol,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  refine ⟨?_, hfield⟩
  rw [hfield, ReplicatorMutatorSocialDilemma.replicatorMutatorField_zero]
  ring

/-- **The quadratic factor at one.** For all reals `q`, `T` and `S`, the quadratic factor of the
two-player replicator–mutator field takes the value `-q` at `x = 1`.

Source: M. H. Duong and T. A. Han, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.2 in the numbering of arXiv:1904.09805v2, which states `h(1) = -q < 0` for
`0 ≤ T ≤ 2`, `-1 ≤ S ≤ 1` and `0 ≤ q ≤ 1/2`. -/
theorem quadratic_two_at_one (q T S : ℝ) :
    (T + S - 1) * (1 : ℝ) ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * 1 + (S + q * (T - S)) =
      -q := by
  ring

/-- **The Snowdrift and Harmony games have exactly two equilibria.** For a mutation probability
`0 < q < 1/2` and payoffs in the Snowdrift ordering (`1 < T ≤ 2`, `0 < S < 1`) or the Harmony
ordering (`0 ≤ T < 1`, `0 < S ≤ 1`), the two-player game has two equilibria in `[0, 1]`:
`ReplicatorMutatorSocialDilemma.numEquilibria T S q = 2`.

Source: M. H. Duong and T. A. Han, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.2 in the numbering of arXiv:1904.09805v2, which states two equilibria for the
Snowdrift game and "either 1 equilibrium or 2 equilibria" for the Harmony game; the Harmony
count of two is derived here, from `ReplicatorMutatorSocialDilemma.numEquilibria_eq` and the
positivity of `S + q (T - S)`. -/
theorem numEquilibria_eq_two {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .snowDrift T S ∨
      ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .harmony T S) :
    ReplicatorMutatorSocialDilemma.numEquilibria T S q = 2 := by
  have hc : 0 < ReplicatorMutatorSocialDilemma.cTerm T S q := by
    rw [ReplicatorMutatorSocialDilemma.cTerm]
    rcases hgame with ⟨hT1, hT2, hS1, hS2⟩ | ⟨hT1, hT2, hS1, hS2⟩ <;> nlinarith
  rw [ReplicatorMutatorSocialDilemma.numEquilibria_eq hq0, ite_eq_left hc]

-- An equilibrium with positive derivative repels: every solution defined for all `t ≥ 0` that
-- starts just above it leaves a neighbourhood. The growth comes from the comparison lemma
-- `MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt`.
private theorem escape_of_hasDerivAt_pos {f : ℝ → ℝ} {c : ℝ} (hf0 : f 0 = 0)
    (hderiv : HasDerivAt f c 0) (hc : 0 < c) :
    ∃ δ > 0, ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) →
      x 0 ∈ Set.Ioo 0 δ → ∃ t, 0 ≤ t ∧ δ ≤ x t := by
  have hslope : Filter.Tendsto (slope f 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds c) :=
    hasDerivAt_iff_tendsto_slope.1 hderiv
  have hev : ∀ᶠ y in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, c / 2 < slope f 0 y :=
    hslope.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hlow : ∀ y : ℝ, 0 < y → y < δ → c / 2 * y ≤ f y := by
    intro y hy0 hyδ
    have hy : dist y (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
      exact hyδ
    have h := hball hy (by simp [hy0.ne'])
    rw [slope_def_field, hf0, sub_zero, sub_zero, lt_div_iff₀ hy0] at h
    linarith
  refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
  by_contra hcon
  have hlt : ∀ t, 0 ≤ t → x t < δ := by
    intro t ht
    by_contra hge
    exact hcon ⟨t, ht, not_lt.1 hge⟩
  have hgrow : ∀ t : ℝ, 0 ≤ t → x 0 * Real.exp (c / 2 * t) ≤ x t := fun t ht =>
    MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt (u := x)
      (u' := fun t => f (x t)) (k := c / 2) hx hx0.1
      (fun t ht hpos => hlow (x t) hpos (hlt t ht)) ht
  set t₀ : ℝ := 2 / c * Real.log (δ / x 0) with ht₀
  have hratio : 1 < δ / x 0 := (one_lt_div hx0.1).2 hx0.2
  have ht₀0 : 0 ≤ t₀ := by
    rw [ht₀]
    have := Real.log_pos hratio
    positivity
  have hexp : Real.exp (c / 2 * t₀) = δ / x 0 := by
    rw [ht₀, show c / 2 * (2 / c * Real.log (δ / x 0)) = Real.log (δ / x 0) by field_simp,
      Real.exp_log (by positivity)]
  have hge := hgrow t₀ ht₀0
  rw [hexp, mul_div_cancel₀ _ (ne_of_gt hx0.1)] at hge
  linarith [hlt t₀ ht₀0]

-- The derivative of the two-player field, and its sign at `0` and at an interior equilibrium.
private theorem hasDerivAt_field_two (q T S x : ℝ) :
    HasDerivAt (replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T))
      (3 * (T + S - 1) * x ^ 2 + 2 * (1 - T - 2 * S + q * (S - 1 - T)) * x +
        (S + q * (T - S))) x := by
  have hfun : replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) =
      fun y => (T + S - 1) * y ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * y ^ 2 +
        (S + q * (T - S)) * y := by
    funext y
    rw [(replicatorMutatorField_two q T S y).2]
    ring
  rw [hfun]
  have hp3 : HasDerivAt (fun y : ℝ => y ^ 3) ((3 : ℕ) * x ^ (3 - 1)) x := hasDerivAt_pow 3 x
  have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h := ((hp3.const_mul (T + S - 1)).add
    (hp2.const_mul (1 - T - 2 * S + q * (S - 1 - T)))).add (hid.const_mul (S + q * (T - S)))
  convert h using 1
  push_cast
  ring

private theorem deriv_two_player_aux {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .snowDrift T S ∨
      ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .harmony T S) :
    replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) 0 = 0 ∧
      0 < S + q * (T - S) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x = 0 →
        3 * (T + S - 1) * x ^ 2 + 2 * (1 - T - 2 * S + q * (S - 1 - T)) * x +
          (S + q * (T - S)) < 0 := by
  set A : ℝ := T + S - 1 with hA
  set B : ℝ := 1 - T - 2 * S + q * (S - 1 - T) with hB
  set C : ℝ := S + q * (T - S) with hC
  have h0 : 0 < C := by
    rw [hC]
    rcases hgame with ⟨hT1, hT2, hS1, hS2⟩ | ⟨hT1, hT2, hS1, hS2⟩ <;> nlinarith
  have h1 : A + B + C < 0 := by
    have := quadratic_two_at_one q T S
    rw [hA, hB, hC]
    nlinarith [this]
  refine ⟨by rw [(replicatorMutatorField_two q T S 0).2]; ring, h0, fun x hx hx0 => ?_⟩
  have hroot : A * x ^ 2 + B * x + C = 0 := by
    rw [(replicatorMutatorField_two q T S x).2] at hx0
    rcases mul_eq_zero.1 hx0 with h | h
    · exact absurd h (ne_of_gt hx.1)
    · exact h
  have hi : A * x + B < 0 := by nlinarith [hroot, h0, hx.1]
  have hii : A + A * x + B < 0 := by nlinarith [hroot, h1, hx.2]
  have hlin : 2 * A * x + B < 0 := by
    rcases le_or_gt A 0 with hA0 | hA0
    · nlinarith [hx.1, hi]
    · nlinarith [hx.1, hx.2, hii]
  nlinarith [hx.1, hroot, hlin]

/-- **The boundary equilibrium repels and the interior equilibrium attracts.** Let
`0 < q < 1/2` and let the payoffs be in the Snowdrift or the Harmony ordering, and write `f`
for the two-player replicator–mutator field.

* There is `δ > 0` such that every `x : ℝ → ℝ` with `HasDerivAt x (f (x t)) t` for all `t ≥ 0`
  and `x 0 ∈ (0, δ)` satisfies `δ ≤ x t` for some `t ≥ 0`: solutions starting just above `0`
  leave `[0, δ)`, so `0` repels.
* For an equilibrium `x⋆ ∈ (0, 1)` there are `δ, C, α > 0` such that every such solution with
  `|x 0 - x⋆| < δ` satisfies `|x t - x⋆| ≤ C e^{-α t} |x 0 - x⋆|` for all `t ≥ 0`: `x⋆`
  attracts, at an exponential rate.

Both conclusions are conditional on the solution being defined for all `t ≥ 0`.

Source: M. H. Duong and T. A. Han, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.2 in the numbering of arXiv:1904.09805v2, which calls `x = 0` unstable and the
interior equilibrium stable; the conditional forms are derived here, the attracting half from
`MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt`. -/
theorem stability_two_player {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .snowDrift T S ∨
      ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .harmony T S) :
    (∃ δ > 0, ∀ x : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt x (replicatorMutatorField 2 q (dilemmaRow S)
          (dilemmaCol T) (x t)) t) → x 0 ∈ Set.Ioo 0 δ → ∃ t, 0 ≤ t ∧ δ ≤ x t) ∧
      ∀ xstar ∈ Set.Ioo (0 : ℝ) 1,
        replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) xstar = 0 →
        ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → ℝ,
          (∀ t, 0 ≤ t → HasDerivAt x (replicatorMutatorField 2 q (dilemmaRow S)
            (dilemmaCol T) (x t)) t) → |x 0 - xstar| < δ →
            ∀ t, 0 ≤ t → |x t - xstar| ≤ C * Real.exp (-(α * t)) * |x 0 - xstar| := by
  obtain ⟨hzero, hpos, hint⟩ := deriv_two_player_aux hq0 hq hgame
  refine ⟨?_, fun xstar hxs hxs0 => ?_⟩
  · have hd0 := hasDerivAt_field_two q T S 0
    rw [show 3 * (T + S - 1) * (0 : ℝ) ^ 2 + 2 * (1 - T - 2 * S + q * (S - 1 - T)) * 0 +
      (S + q * (T - S)) = S + q * (T - S) by ring] at hd0
    exact escape_of_hasDerivAt_pos hzero hd0 hpos
  · exact MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt hxs0
      (hasDerivAt_field_two q T S xstar) (hint xstar hxs hxs0)

end Domains.Biology.Dynamics.ReplicatorMutator

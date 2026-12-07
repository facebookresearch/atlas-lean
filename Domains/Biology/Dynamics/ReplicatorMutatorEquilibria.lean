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

* M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Sections 2.2 and 2.3; the
  equation numbers quoted here are those of the preprint, arXiv:1904.09805v2.
-/

@[expose] public section

open Finset Polynomial

namespace Domains.Biology.Dynamics.ReplicatorMutator

/-- **Average payoff of a strategy in a `d`-player game.** For a natural number `d`, a real
sequence `a` and a real `x`,

  `payoffAvg d a x = ∑_{k<d} a k * C(d-1, k) * x ^ k * (1 - x) ^ (d - 1 - k)`.

Source: introduced here, for the average payoff of M. H. Duong and T. A. Han, *On equilibrium
properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3, Equation (12) in the numbering of
arXiv:1904.09805v2, which is stated there for a frequency `0 ≤ x ≤ 1`, a group size `d ≥ 2` and
the payoffs `a 0, …, a (d-1)` of a focal player against `k` co-players of its own strategy. -/
noncomputable def payoffAvg (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range d, a k * ((d - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (d - 1 - k)

/-- **Replicator–mutator field of a `d`-player two-strategy game.** For a natural number `d`
and reals `q` and `x`, with `f₁ = payoffAvg d a` and `f₂ = payoffAvg d b`,

  `replicatorMutatorField d q a b x =
    q ((1 - x) f₂ x - x f₁ x) + x (1 - x) (f₁ x - f₂ x)`.

Source: introduced here, for the right-hand side of the replicator–mutator equation of M. H. Duong
and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3,
Equation (13) in the numbering of arXiv:1904.09805v2, which is stated there for a frequency
`0 ≤ x ≤ 1`, a group size `d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`. -/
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

Source: introduced here, for the polynomial of M. H. Duong and T. A. Han, *On equilibrium properties
of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3, Equations (17) and (18) in the numbering of
arXiv:1904.09805v2, which is stated there through its coefficients `c 0, …, c (d+1)`, for a
group size `d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`; the coefficients agree
(`coeff_equilibriumPoly`). -/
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

/-- **Interior equilibria are the positive roots of the equilibrium polynomial.** For `d ≥ 1`,
payoff sequences `a` and `b`, a mutation probability `q` and `x ∈ (0, 1)`, writing `t = x / (1 - x)`
for the corresponding positive number,

  `replicatorMutatorField d q a b x = 0 ↔ (equilibriumPoly d q a b).eval t = 0`,

and `x ↦ x / (1 - x)` is a bijection from `(0, 1)` onto the positive reals, with inverse
`t ↦ t / (1 + t)`.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663,
Section 2.3,
Equations (14) to (16) in the numbering of arXiv:1904.09805v2, which make this substitution for
a frequency `0 < x < 1`, a group size `d ≥ 2` and a mutation probability `0 ≤ q ≤ 1/2`. -/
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

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663, Lemma
2.5 in the
numbering of arXiv:1904.09805v2, which also states that the number of positive roots counted
with multiplicity is the number of sign changes or smaller by an even number. The bound is
Descartes' rule of signs, `Polynomial.roots_countP_pos_le_signVariations`. -/
theorem card_equilibria_le_signVariations (d : ℕ) (q : ℝ) (a b : ℕ → ℝ) :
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

Source: derived here, from `replicatorMutatorField_eq_zero_iff`. The page's statement of M. H. Duong
and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2019) 641–663 does
not cover a vanishing
polynomial. -/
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
        ReplicatorMutatorSocialDilemma.replicatorMutatorField (ReplicatorMutatorSocialDilemma.payoff
        T S).mulVec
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
count of two is derived here, as the page records, from
`ReplicatorMutatorSocialDilemma.numEquilibria_eq` and
the positivity of `S + q (T - S)`. -/
theorem numEquilibria_eq_two {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .snowDrift T S ∨
      ReplicatorMutatorSocialDilemma.SocialDilemma.Ordering .harmony T S) :
    ReplicatorMutatorSocialDilemma.numEquilibria T S q = 2 := by
  have hc : 0 < ReplicatorMutatorSocialDilemma.cTerm T S q := by
    rw [ReplicatorMutatorSocialDilemma.cTerm]
    rcases hgame with ⟨hT1, hT2, hS1, hS2⟩ | ⟨hT1, hT2, hS1, hS2⟩ <;> nlinarith
  rw [ReplicatorMutatorSocialDilemma.numEquilibria_eq hq0, if_pos hc]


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

/-- **The interior equilibria are the distinct positive roots.** For `d ≥ 1`, a mutation
probability `q`, payoff sequences `a` and `b` and a nonzero equilibrium polynomial, the set of
interior equilibria is in bijection with the set of distinct positive roots of that polynomial
through `x ↦ x / (1 - x)`, so the two have the same cardinality.

Source: """ + "" + """derived here, from `replicatorMutatorField_eq_zero_iff`. -/
theorem ncard_equilibria (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (a b : ℕ → ℝ)
    (hP : equilibriumPoly d q a b ≠ 0) :
    {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0}.encard =
      (((equilibriumPoly d q a b).roots.toFinset.filter (0 < ·)).card : ℕ∞) := by
  classical
  set E : Set ℝ := {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d q a b x = 0} with hE
  set R : Finset ℝ := (equilibriumPoly d q a b).roots.toFinset.filter (0 < ·) with hR
  have hmemR : ∀ t : ℝ, t ∈ R ↔ 0 < t ∧ (equilibriumPoly d q a b).eval t = 0 := by
    intro t
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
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
      refine ⟨t / (1 + t), ⟨⟨by positivity, by rw [div_lt_one h1t]; linarith⟩, ?_⟩, ?_⟩
      · have hx0 : (0 : ℝ) < t / (1 + t) := by positivity
        have hx1 : t / (1 + t) < 1 := by rw [div_lt_one h1t]; linarith
        refine (replicatorMutatorField_eq_zero_iff d hd q a b hx0 hx1).2 ?_
        have hsub : t / (1 + t) / (1 - t / (1 + t)) = t := by
          rw [show (1 : ℝ) - t / (1 + t) = 1 / (1 + t) by
            rw [eq_div_iff (ne_of_gt h1t), sub_mul, div_mul_cancel₀ _ (ne_of_gt h1t)]
            ring]
          rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (ne_of_gt h1t)]
        rw [hsub]
        exact htroot
      · show t / (1 + t) / (1 - t / (1 + t)) = t
        rw [show (1 : ℝ) - t / (1 + t) = 1 / (1 + t) by
          rw [eq_div_iff (ne_of_gt h1t), sub_mul, div_mul_cancel₀ _ (ne_of_gt h1t)]
          ring]
        rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (ne_of_gt h1t)]
  have hinj : Set.InjOn (fun x : ℝ => x / (1 - x)) E := by
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
    have h1y : (0 : ℝ) < 1 - y := by linarith [hy.2]
    field_simp at hxy
    linarith
  calc E.encard = ((fun x : ℝ => x / (1 - x)) '' E).encard := hinj.encard_image.symm
    _ = (R : Set ℝ).encard := by rw [himage]
    _ = (R.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard R

end Domains.Biology.Dynamics.ReplicatorMutator

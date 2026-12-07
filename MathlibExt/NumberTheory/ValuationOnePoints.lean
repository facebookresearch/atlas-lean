/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Polynomial lifts modulo a prime square

A simple root modulo `p` has at most one lift to a root modulo `p²`. For a bivariate
polynomial, a nonsingular point has exactly `p * (p - 1)` lifts of valuation one, and all lifts
of a singular point have the same value modulo `p²`. For two points whose gradients are
independent modulo `p`, exactly `(p - 1)^2` common lifts have valuation one at both points,
exactly `p - 1` have valuation above one at the first point and valuation one at the second,
and exactly one has valuation above one at both.
See the [authors' preprint](https://arxiv.org/abs/2411.05366).
-/

namespace MetaMathlibExt

/-- **At most one lift has valuation above one.** Let $p$ be a prime, $g \in \mathbb{Z}[x]$ and
$r$ an integer with $0 \le r < p$ such that $g(r)$ and $g'(r)$ are not both divisible by $p$.
Then at most one $k \in \{0, \dots, p - 1\}$ satisfies $p^2 \mid g(r + kp)$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Proposition 1
(`integers-2026-A82-prop-1`). -/
public theorem card_lift_padicVal_gt_one_le_one {p : ℕ} (hp : p.Prime) (g : Polynomial ℤ)
    {r : ℕ} (hr : r < p)
    (hroot : ¬ ((p : ℤ) ∣ g.eval (r : ℤ) ∧ (p : ℤ) ∣ (Polynomial.derivative g).eval (r : ℤ))) :
    ((Finset.range p).filter fun k : ℕ => (p : ℤ) ^ 2 ∣ g.eval ((r : ℤ) + k * p)).card ≤ 1 := by
  have linear (k : ℕ) (hk : (p : ℤ) ^ 2 ∣ g.eval ((r : ℤ) + k * p)) :
      (p : ℤ) ^ 2 ∣ g.derivative.eval (r : ℤ) * k * p + g.eval (r : ℤ) := by
    obtain ⟨c, hc⟩ := g.exists_mul_sq_add_linear_part_eq_eval_add (r : ℤ) ((k : ℤ) * p)
    rw [← hc, add_assoc, mul_pow, ← mul_assoc c, Int.dvd_add_right (dvd_mul_left _ _)] at hk
    simpa only [mul_assoc] using hk
  apply Finset.card_le_one.mpr
  intro k hk l hl
  simp only [Finset.mem_filter, Finset.mem_range] at hk hl
  have h₁ := linear k hk.2
  have h₂ := linear l hl.2
  have hval : (p : ℤ) ∣ g.eval (r : ℤ) :=
    (Int.dvd_add_right (dvd_mul_left _ _)).mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h₁)
  have hdiff := dvd_sub h₂ h₁
  rw [add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub, sq] at hdiff
  have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero_iff_pos.mpr (Nat.zero_lt_of_lt hr)
  have hprod := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (Int.dvd_of_mul_dvd_mul_right hp₀ hdiff)
  have hkl := Nat.modEq_iff_dvd.mpr (hprod.resolve_left fun hd => hroot ⟨hval, hd⟩)
  exact hkl.eq_of_lt_of_lt hk.1 hl.1

open MvPolynomial

/-- The linear terms of a lift account for its change in value up to a multiple of `p²`. -/
private lemma exists_eval_lift_remainder (f : MvPolynomial (Fin 2) ℤ) (r s k l p : ℤ) :
    ∃ q : ℤ, eval ![r + k * p, s + l * p] f = eval ![r, s] f +
      p * (k * eval ![r, s] (pderiv 0 f) + l * eval ![r, s] (pderiv 1 f)) + p ^ 2 * q := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by simp only [map_add, ha, hb]; ring⟩
  | mul_X f i ih =>
    obtain ⟨q, hq⟩ := ih
    let d := k * eval ![r, s] (pderiv 0 f) + l * eval ![r, s] (pderiv 1 f)
    refine ⟨q * ![r + k * p, s + l * p] i + d * ![k, l] i, ?_⟩
    fin_cases i <;> simp [d, hq] <;> ring

/-- An affine function with nonzero slope has one zero among the residue representatives. -/
private lemma sum_affine_ne_zero {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0) :
    (∑ k ∈ Finset.range p, if (k : ZMod p) * a + b ≠ 0 then 1 else 0) = p - 1 := by
  let root := -b / a
  have eq_root (k : ℕ) (hk : k < p) : (k : ZMod p) * a + b = 0 ↔ k = root.val := by
    rw [add_eq_zero_iff_eq_neg, ← eq_div_iff ha]
    exact ⟨fun h => (ZMod.val_natCast_of_lt hk).symm.trans (congrArg ZMod.val h),
      fun h => h ▸ ZMod.natCast_zmod_val root⟩
  rw [← Finset.card_filter]
  calc
    _ = ((Finset.range p).filter fun k => k ≠ root.val).card := by
      apply congrArg Finset.card
      exact Finset.filter_congr fun k hk => (eq_root k (Finset.mem_range.mp hk)).not
    _ = p - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_range.mpr root.val_lt)]
      simp

set_option linter.unusedVariables false in
/-- **Lifts of a nonsingular point with valuation one.** Let $p$ be a prime, let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$, and let $r, s$ be integers in
$\{0, \dots, p - 1\}$ with $p \mid f(r, s)$ such that $f_x(r, s)$ and $f_y(r, s)$ are not both
divisible by $p$. Then exactly $p(p - 1)$ of the pairs $(k, l)$ with $0 \le k, l < p$ satisfy
$p \mid f(r + kp, s + lp)$ and $p^2 \nmid f(r + kp, s + lp)$, that is,
$\nu_p(f(r + kp, s + lp)) = 1$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Proposition 2
(`integers-2026-A82-prop-2`). -/
public theorem card_lift_padicVal_eq_one {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ) {r s : ℕ} (hr : r < p) (hs : s < p)
    (hcurve : (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] f)
    (hgrad : ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 0 f) ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 1 f))) :
    ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ) + kl.1 * p, (s : ℤ) + kl.2 * p] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r : ℤ) + kl.1 * p, (s : ℤ) + kl.2 * p] f).card =
      p * (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let a := eval ![(r : ℤ), s] (pderiv 0 f)
  let b := eval ![(r : ℤ), s] (pderiv 1 f)
  obtain ⟨c, hc⟩ := hcurve
  -- Dividing the first-order expansion by p leaves an affine function modulo p.
  have lift (k l : ℕ) :
      (p : ℤ) * (k * a + l * b + c) ≡
        eval ![(r : ℤ) + k * p, (s : ℤ) + l * p] f [ZMOD (p : ℤ) ^ 2] := by
    obtain ⟨q, hq⟩ := exists_eval_lift_remainder f r s k l p
    rw [Int.modEq_iff_dvd, hq, hc]
    exact ⟨q, by dsimp [a, b]; ring⟩
  calc
    _ = ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        (kl.1 : ZMod p) * a + kl.2 * b + c ≠ 0).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro ⟨k, l⟩ _
      have h := lift k l
      have hd := (h.of_dvd (dvd_pow_self _ (by decide))).dvd_iff.mp (dvd_mul_right _ _)
      rw [and_iff_right hd, ← h.dvd_iff, sq,
        mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero),
        ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    _ = p * (p - 1) := by
      rw [Finset.card_filter]
      by_cases ha : (a : ZMod p) = 0
      · have hb : (b : ZMod p) ≠ 0 := fun h =>
          hgrad ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h⟩
        rw [Finset.sum_product]
        simp only [ha, mul_zero, zero_add, sum_affine_ne_zero _ _ hb, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
      · rw [Finset.sum_product_right]
        simp only [add_assoc, sum_affine_ne_zero _ _ ha, Finset.sum_const,
          Finset.card_range, smul_eq_mul]

set_option linter.unusedVariables false in
/-- **Lifts of a singular point with valuation one.** Let $p$ be a prime, let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$, and let $r, s$ be integers in
$\{0, \dots, p - 1\}$ such that $p$ divides $f(r, s)$, $f_x(r, s)$ and $f_y(r, s)$. Then the
number of pairs $(k, l)$ with $0 \le k, l < p$, $p \mid f(r + kp, s + lp)$ and
$p^2 \nmid f(r + kp, s + lp)$ is $0$ if $p^2 \mid f(r, s)$, and $p^2$ otherwise.

The cited statement prints the two cases swapped. By the paper's eq. (7) every lift
$f(r + kp, s + lp)$ is congruent to $f(r, s)$ modulo $p^2$. The printed version fails for
$f = x^2 + y^2 + 3$, $p = 3$, $(r, s) = (0, 0)$: $f(0, 0) = 3$ is not divisible by $9$, and all
$9$ lifts have valuation $1$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82,
Corollary 3 (`integers-2026-A82-cor-3`). -/
public theorem card_lift_padicVal_eq_one_of_singular {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ) {r s : ℕ} (hr : r < p) (hs : s < p)
    (hcurve : (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] f)
    (hx : (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 0 f))
    (hy : (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 1 f)) :
    ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ) + kl.1 * p, (s : ℤ) + kl.2 * p] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r : ℤ) + kl.1 * p, (s : ℤ) + kl.2 * p] f).card =
      if (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r : ℤ), s] f then 0 else p ^ 2 := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have lift (k l : ℕ) : eval ![(r : ℤ), s] f ≡
      eval ![(r : ℤ) + k * p, (s : ℤ) + l * p] f [ZMOD (p : ℤ) ^ 2] := by
    obtain ⟨q, hq⟩ := exists_eval_lift_remainder f r s k l p
    rw [Int.modEq_iff_dvd, hq, ha, hb]
    exact ⟨k * a + l * b + q, by ring⟩
  by_cases h : (p : ℤ) ^ 2 ∣ eval ![(r : ℤ), s] f
  · rw [ite_eq_left h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun ⟨k, l⟩ _ hkl => hkl.2 ((lift k l).dvd_iff.mp h)
  · rw [ite_eq_right h, Finset.filter_true_of_mem]
    · simp [sq]
    · intro ⟨k, l⟩ _
      have hl := lift k l
      exact ⟨(hl.of_dvd (dvd_pow_self _ (by decide))).dvd_iff.mp hcurve,
        fun hkl => h (hl.dvd_iff.mpr hkl)⟩

/-- Every lift is divisible by `p`, and divisible by `p²` iff its linear part vanishes. -/
private lemma lift_char {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 2) ℤ) (r s k l : ℕ)
    (a b c : ℤ)
    (ha : a = MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 0 f))
    (hb : b = MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 1 f))
    (hc : MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] f = (p : ℤ) * c) :
    (p : ℤ) ∣ MvPolynomial.eval ![((r : ℤ)) + k * p, ((s : ℤ)) + l * p] f ∧
      (((p : ℤ) ^ 2 ∣ MvPolynomial.eval ![((r : ℤ)) + k * p, ((s : ℤ)) + l * p] f) ↔
        (k : ZMod p) * a + (l : ZMod p) * b + (c : ZMod p) = 0) := by
  rw [ha, hb]
  obtain ⟨q, hq⟩ := exists_eval_lift_remainder f r s k l p
  have hpp : p.Prime := Fact.out
  have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero_iff_pos.mpr (Nat.Prime.pos hpp)
  have hmod : (p : ℤ) * ((k : ℤ) *
      MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 0 f) + (l : ℤ) *
      MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 1 f) + c) ≡
      MvPolynomial.eval ![((r : ℤ)) + k * p, ((s : ℤ)) + l * p] f [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd, hq, hc]
    exact ⟨q, by ring⟩
  refine ⟨(hmod.of_dvd (dvd_pow_self _ (by decide))).dvd_iff.mp (dvd_mul_right _ _), ?_⟩
  rw [← hmod.dvd_iff, pow_two, mul_dvd_mul_iff_left hp₀, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

/-- An affine map of the plane whose determinant is nonzero is bijective. -/
private lemma affine_bij {p : ℕ} [Fact p.Prime] (A₁ B₁ C₁ A₂ B₂ C₂ d : ZMod p)
    (hd : d = A₁ * B₂ - A₂ * B₁) (hd0 : d ≠ 0) :
    Function.Bijective fun z : ZMod p × ZMod p =>
      (z.1 * A₁ + z.2 * B₁ + C₁, z.1 * A₂ + z.2 * B₂ + C₂) := by
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ h
    obtain ⟨x₁, y₁⟩ := z₁
    obtain ⟨x₂, y₂⟩ := z₂
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : d * x₁ = d * x₂ := by
      rw [hd]
      linear_combination B₂ * h1 - B₁ * h2
    have hy : d * y₁ = d * y₂ := by
      rw [hd]
      linear_combination A₁ * h2 - A₂ * h1
    have hx' : x₁ = x₂ := mul_left_cancel₀ hd0 hx
    have hy' : y₁ = y₂ := mul_left_cancel₀ hd0 hy
    exact Prod.ext hx' hy'
  · rintro ⟨u, v⟩
    refine ⟨(d⁻¹ * (B₂ * (u - C₁) - B₁ * (v - C₂)),
      d⁻¹ * (A₁ * (v - C₂) - A₂ * (u - C₁))), ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · have e : A₁ * (B₂ * (u - C₁) - B₁ * (v - C₂)) +
          B₁ * (A₁ * (v - C₂) - A₂ * (u - C₁)) = d * (u - C₁) := by
        rw [hd]
        ring
      have step : d⁻¹ * (A₁ * (B₂ * (u - C₁) - B₁ * (v - C₂)) +
          B₁ * (A₁ * (v - C₂) - A₂ * (u - C₁))) = u - C₁ := by
        rw [e]
        exact inv_mul_cancel_left₀ hd0 _
      linear_combination step
    · have e : A₂ * (B₂ * (u - C₁) - B₁ * (v - C₂)) +
          B₂ * (A₁ * (v - C₂) - A₂ * (u - C₁)) = d * (v - C₂) := by
        rw [hd]
        ring
      have step : d⁻¹ * (A₂ * (B₂ * (u - C₁) - B₁ * (v - C₂)) +
          B₂ * (A₁ * (v - C₂) - A₂ * (u - C₁))) = v - C₂ := by
        rw [e]
        exact inv_mul_cancel_left₀ hd0 _
      linear_combination step

/-- There are `p - 1` nonzero residues mod `p`. -/
private lemma card_nonzero {p : ℕ} [NeZero p] :
    (Finset.univ.filter fun y : ZMod p => y ≠ 0).card = p - 1 := by
  rw [Finset.filter_ne' _ 0, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    ZMod.card]

/-- Lifts counted by an affine condition are as many as the values they hit. -/
private lemma card_filter_preimage {p : ℕ} [Fact p.Prime] [NeZero p]
    (E : ZMod p × ZMod p → ZMod p × ZMod p) (hE : Function.Bijective E)
    (S : Finset (ZMod p × ZMod p)) :
    ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      E ((kl.1 : ZMod p), (kl.2 : ZMod p)) ∈ S).card = S.card := by
  have hcast : ∀ m n : ℕ, m < p → n < p → (m : ZMod p) = (n : ZMod p) → m = n := by
    intro m n hm hn h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] at hval
  refine Finset.card_bij (fun kl _ => E ((kl.1 : ZMod p), (kl.2 : ZMod p))) ?_ ?_ ?_
  · intro kl hkl
    simp only [Finset.mem_filter] at hkl
    exact hkl.2
  · intro a₁ ha₁ a₂ ha₂ h
    obtain ⟨k₁, l₁⟩ := a₁
    obtain ⟨k₂, l₂⟩ := a₂
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha₁ ha₂
    dsimp only at h
    have heq := hE.injective h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq1, heq2⟩ := heq
    have hk : k₁ = k₂ := hcast k₁ k₂ ha₁.1.1 ha₂.1.1 heq1
    have hl : l₁ = l₂ := hcast l₁ l₂ ha₁.1.2 ha₂.1.2 heq2
    exact Prod.ext hk hl
  · intro b hb
    obtain ⟨z, hz⟩ := hE.surjective b
    obtain ⟨x, y⟩ := z
    refine ⟨(x.val, y.val), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr x.val_lt, Finset.mem_range.mpr y.val_lt⟩, ?_⟩
      simp only [ZMod.natCast_zmod_val]
      rw [hz]
      exact hb
    · simp only [ZMod.natCast_zmod_val]
      exact hz

set_option linter.unusedVariables false in
/-- **Common lifts of two points with independent gradients.** Let $p$ be a prime, let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$, and let $(r_1, s_1)$ and
$(r_2, s_2)$ be pairs of integers in $\{0, \dots, p - 1\}$ with $p \mid f(r_i, s_i)$ for
$i = 1, 2$ and
$$
p \nmid f_x(r_1, s_1) f_y(r_2, s_2) - f_y(r_1, s_1) f_x(r_2, s_2).
$$
Write $F_i(k, l) = f(r_i + kp, s_i + lp)$. Among the pairs $(k, l)$ with $0 \le k, l < p$,
exactly $(p - 1)^2$ have $p \mid F_i(k, l)$ and $p^2 \nmid F_i(k, l)$ for both $i$, exactly
$p - 1$ have $p^2 \mid F_1(k, l)$, $p \mid F_2(k, l)$ and $p^2 \nmid F_2(k, l)$, and exactly
one has $p^2 \mid F_1(k, l)$ and $p^2 \mid F_2(k, l)$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Proposition 3
(`integers-2026-A82-prop-3`). -/
public theorem card_common_lift_padicVal_of_gradients_independent {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ) {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : r₁ < p) (hs₁ : s₁ < p) (hr₂ : r₂ < p)
    (hs₂ : s₂ < p) (h₁ : (p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] f)
    (h₂ : (p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] f)
    (hind : ¬ (p : ℤ) ∣
      MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f) *
          MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f) -
        MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f) *
          MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f)) :
    let F₁ : ℕ × ℕ → ℤ := fun kl => MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f
    let F₂ : ℕ × ℕ → ℤ := fun kl => MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f
    let one : ℤ → Prop := fun v => (p : ℤ) ∣ v ∧ ¬ (p : ℤ) ^ 2 ∣ v
    ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ => one (F₁ kl) ∧ one (F₂ kl)).card =
        (p - 1) ^ 2 ∧
      ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
          (p : ℤ) ^ 2 ∣ F₁ kl ∧ one (F₂ kl)).card = p - 1 ∧
      ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
          (p : ℤ) ^ 2 ∣ F₁ kl ∧ (p : ℤ) ^ 2 ∣ F₂ kl).card = 1
    := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  set a₁ : ℤ := MvPolynomial.eval ![((r₁ : ℤ)), ((s₁ : ℤ))] (MvPolynomial.pderiv 0 f) with ha₁
  set b₁ : ℤ := MvPolynomial.eval ![((r₁ : ℤ)), ((s₁ : ℤ))] (MvPolynomial.pderiv 1 f) with hb₁
  set a₂ : ℤ := MvPolynomial.eval ![((r₂ : ℤ)), ((s₂ : ℤ))] (MvPolynomial.pderiv 0 f) with ha₂
  set b₂ : ℤ := MvPolynomial.eval ![((r₂ : ℤ)), ((s₂ : ℤ))] (MvPolynomial.pderiv 1 f) with hb₂
  set E : ZMod p × ZMod p → ZMod p × ZMod p := fun z =>
    (z.1 * (a₁ : ZMod p) + z.2 * (b₁ : ZMod p) + (c₁ : ZMod p),
      z.1 * (a₂ : ZMod p) + z.2 * (b₂ : ZMod p) + (c₂ : ZMod p)) with hEdef
  have hind' : ¬ (p : ℤ) ∣ (a₁ * b₂ - b₁ * a₂) := hind
  have hd0 : ((a₁ * b₂ - b₁ * a₂ : ℤ) : ZMod p) ≠ 0 :=
    fun h => hind' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hdd : ((a₁ * b₂ - b₁ * a₂ : ℤ) : ZMod p) =
      (a₁ : ZMod p) * (b₂ : ZMod p) - (a₂ : ZMod p) * (b₁ : ZMod p) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
    ring
  have hE : Function.Bijective E :=
    affine_bij (a₁ : ZMod p) (b₁ : ZMod p) (c₁ : ZMod p) (a₂ : ZMod p) (b₂ : ZMod p)
      (c₂ : ZMod p) ((a₁ * b₂ - b₁ * a₂ : ℤ) : ZMod p) hdd hd0
  refine ⟨?_, ?_, ?_⟩
  · change ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        ((p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f) ∧
        ((p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f)).card =
        (p - 1) ^ 2
    have hS : (Finset.range p ×ˢ Finset.range p).filter (fun kl : ℕ × ℕ =>
          ((p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f ∧
            ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f) ∧
          ((p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f ∧
            ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f)) =
        (Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
          E ((kl.1 : ZMod p), (kl.2 : ZMod p)) ∈
            (Finset.univ.filter (fun y : ZMod p => y ≠ 0) ×ˢ
              Finset.univ.filter (fun y : ZMod p => y ≠ 0)) := by
      apply Finset.filter_congr
      intro kl _
      have c1 := lift_char f r₁ s₁ kl.1 kl.2 a₁ b₁ c₁ ha₁ hb₁ hc₁
      have c2 := lift_char f r₂ s₂ kl.1 kl.2 a₂ b₂ c₂ ha₂ hb₂ hc₂
      simp only [c1.1, c2.1, true_and, c1.2, c2.2, hEdef, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [hS]
    refine (card_filter_preimage E hE _).trans ?_
    rw [Finset.card_product, card_nonzero]
    exact (pow_two _).symm
  · change ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f ∧
          ((p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f ∧
            ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f)).card =
        p - 1
    have hS : (Finset.range p ×ˢ Finset.range p).filter (fun kl : ℕ × ℕ =>
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f ∧
            ((p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f ∧
              ¬ (p : ℤ) ^ 2 ∣
                MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f)) =
        (Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
          E ((kl.1 : ZMod p), (kl.2 : ZMod p)) ∈
            (({0} : Finset (ZMod p)) ×ˢ Finset.univ.filter (fun y : ZMod p => y ≠ 0)) := by
      apply Finset.filter_congr
      intro kl _
      have c1 := lift_char f r₁ s₁ kl.1 kl.2 a₁ b₁ c₁ ha₁ hb₁ hc₁
      have c2 := lift_char f r₂ s₂ kl.1 kl.2 a₂ b₂ c₂ ha₂ hb₂ hc₂
      simp only [c2.1, true_and, c1.2, c2.2, hEdef, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [hS]
    refine (card_filter_preimage E hE _).trans ?_
    rw [Finset.card_product, Finset.card_singleton, card_nonzero, one_mul]
  · change ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f).card = 1
    have hS : (Finset.range p ×ˢ Finset.range p).filter (fun kl : ℕ × ℕ =>
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f) =
        (Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
          E ((kl.1 : ZMod p), (kl.2 : ZMod p)) ∈
            ({((0 : ZMod p), 0)} : Finset (ZMod p × ZMod p)) := by
      apply Finset.filter_congr
      intro kl _
      have c1 := lift_char f r₁ s₁ kl.1 kl.2 a₁ b₁ c₁ ha₁ hb₁ hc₁
      have c2 := lift_char f r₂ s₂ kl.1 kl.2 a₂ b₂ c₂ ha₂ hb₂ hc₂
      simp only [c1.2, c2.2, hEdef, Finset.mem_singleton, Prod.mk.injEq]
    rw [hS]
    refine (card_filter_preimage E hE _).trans ?_
    exact Finset.card_singleton _

-- For dependent nonzero gradients, the two affine zero sets either agree or are disjoint.
private lemma dependent_affine_zero {K : Type*} [Field K]
    (a b c d e f x y : K) (h₁ : ¬ (a = 0 ∧ b = 0)) (h₂ : ¬ (d = 0 ∧ e = 0))
    (hdet : a * e - b * d = 0) :
    let R := a * f - c * d = 0 ∧ b * f - c * e = 0
    let u := x * a + y * b + c
    let v := x * d + y * e + f
    (R → (u = 0 ↔ v = 0)) ∧ (¬ R → ¬ (u = 0 ∧ v = 0)) := by
  intro R u v
  have compare (s t offset : K) (hs : s ≠ 0) (ht : t ≠ 0) (hc : R ↔ offset = 0)
      (h : s * v = t * u + offset) :
      (R → (u = 0 ↔ v = 0)) ∧ (¬ R → ¬ (u = 0 ∧ v = 0)) := by
    constructor
    · intro hR
      rw [hc.mp hR, add_zero] at h
      constructor
      · intro hu
        rw [hu, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hs
      · intro hv
        rw [hv, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left ht
    · rintro hR ⟨hu, hv⟩
      apply hR ∘ hc.mpr
      simpa only [hu, hv, mul_zero, zero_add] using h.symm
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun h ↦ h₁ ⟨ha, h⟩
    have hd : d = 0 := (mul_eq_zero.mp (by simpa only [ha, zero_mul] using
      (sub_eq_zero.mp hdet).symm)).resolve_left hb
    have he : e ≠ 0 := fun h ↦ h₂ ⟨hd, h⟩
    apply compare b e (b * f - c * e) hb he
    · simp [R, ha, hd]
    · dsimp only [u, v]
      rw [ha, hd]
      ring
  · have hd : d ≠ 0 := by
      intro h
      have he : a * e = 0 := by simpa only [h, mul_zero] using sub_eq_zero.mp hdet
      exact h₂ ⟨h, (mul_eq_zero.mp he).resolve_left ha⟩
    apply compare a d (a * f - c * d) ha hd
    · change (a * f - c * d = 0 ∧ b * f - c * e = 0) ↔ a * f - c * d = 0
      refine ⟨And.left, fun h ↦ ⟨h, (mul_eq_zero.mp ?_).resolve_left ha⟩⟩
      linear_combination b * h - c * hdet
    · dsimp only [u, v]
      linear_combination y * hdet

/-- **Common lifts of two points with dependent gradients.** Let $p$ be a prime, let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$, and let $(r_1, s_1)$ and
$(r_2, s_2)$ be pairs of integers in $\{0, \dots, p - 1\}$ with $p \mid f(r_i, s_i)$ for
$i = 1, 2$. Write $a_i = f_x(r_i, s_i)$, $b_i = f_y(r_i, s_i)$ and $c_i = f(r_i, s_i)/p$.
Suppose that for each $i$ the integers $a_i$ and $b_i$ are not both divisible by $p$, and that
$p \mid a_1 b_2 - b_1 a_2$. Write $F_i(k, l) = f(r_i + kp, s_i + lp)$, and among the pairs
$(k, l)$ with $0 \le k, l < p$ let $n_1$ be the number with $p \mid F_i(k, l)$ and
$p^2 \nmid F_i(k, l)$ for both $i$, let $n_2$ be the number with $p^2 \mid F_1(k, l)$,
$p \mid F_2(k, l)$ and $p^2 \nmid F_2(k, l)$, and let $n_3$ be the number with
$p^2 \mid F_1(k, l)$ and $p^2 \mid F_2(k, l)$. If $p$ divides both $a_1 c_2 - c_1 a_2$ and
$b_1 c_2 - c_1 b_2$ (the matrix with rows $(a_i, b_i, c_i)$ has rank $1$ modulo $p$), then
$n_1 = p(p - 1)$, $n_2 = 0$ and $n_3 = p$. Otherwise (rank $2$) $n_1 = p(p - 2)$, $n_2 = p$
and $n_3 = 0$.

The source assumes only that $f$ has no zero modulo $p^2$ at which $f_x \equiv f_y \equiv 0
\pmod p$ and that one column is non-zero. The counts need both gradients $(a_i, b_i)$ non-zero
modulo $p$, which the paper's Case 2 uses. Without this they fail for $f = -x^2 + y^2 - x - 1$,
$p = 3$, $(r_1, s_1) = (0, 1)$, $(r_2, s_2) = (1, 0)$: the gradient vanishes at $(1, 0)$, the
rank is $2$, and $(n_1, n_2, n_3) = (6, 3, 0)$ rather than $(3, 3, 0)$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82,
Proposition 4 (`integers-2026-A82-prop-4`). -/
public theorem card_common_lift_padicVal_of_gradients_dependent {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ) {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : r₁ < p) (hs₁ : s₁ < p) (hr₂ : r₂ < p)
    (hs₂ : s₂ < p) (h₁ : (p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] f)
    (h₂ : (p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] f)
    (hns₁ : ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f) ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f)))
    (hns₂ : ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f) ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f)))
    (hdep : (p : ℤ) ∣
      MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f) *
          MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f) -
        MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f) *
          MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f)) :
    let a₁ := MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 0 f)
    let b₁ := MvPolynomial.eval ![(r₁ : ℤ), s₁] (MvPolynomial.pderiv 1 f)
    let c₁ := MvPolynomial.eval ![(r₁ : ℤ), s₁] f / p
    let a₂ := MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 0 f)
    let b₂ := MvPolynomial.eval ![(r₂ : ℤ), s₂] (MvPolynomial.pderiv 1 f)
    let c₂ := MvPolynomial.eval ![(r₂ : ℤ), s₂] f / p
    let rankOne : Prop := (p : ℤ) ∣ a₁ * c₂ - c₁ * a₂ ∧ (p : ℤ) ∣ b₁ * c₂ - c₁ * b₂
    let F₁ : ℕ × ℕ → ℤ := fun kl =>
      MvPolynomial.eval ![(r₁ : ℤ) + kl.1 * p, (s₁ : ℤ) + kl.2 * p] f
    let F₂ : ℕ × ℕ → ℤ := fun kl =>
      MvPolynomial.eval ![(r₂ : ℤ) + kl.1 * p, (s₂ : ℤ) + kl.2 * p] f
    let one : ℤ → Prop := fun v => (p : ℤ) ∣ v ∧ ¬ (p : ℤ) ^ 2 ∣ v
    let n₁ := ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      one (F₁ kl) ∧ one (F₂ kl)).card
    let n₂ := ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      (p : ℤ) ^ 2 ∣ F₁ kl ∧ one (F₂ kl)).card
    let n₃ := ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
      (p : ℤ) ^ 2 ∣ F₁ kl ∧ (p : ℤ) ^ 2 ∣ F₂ kl).card
    (rankOne → n₁ = p * (p - 1) ∧ n₂ = 0 ∧ n₃ = p) ∧
      (¬ rankOne → n₁ = p * (p - 2) ∧ n₂ = p ∧ n₃ = 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro a₁ b₁ c₁ a₂ b₂ c₂ rankOne F₁ F₂ one n₁ n₂ n₃
  let S := Finset.range p ×ˢ Finset.range p
  let Z₁ := S.filter fun z => (p : ℤ) ^ 2 ∣ F₁ z
  let Z₂ := S.filter fun z => (p : ℤ) ^ 2 ∣ F₂ z
  let L₁ (z : ℕ × ℕ) : ZMod p := (z.1 : ZMod p) * a₁ + (z.2 : ZMod p) * b₁ + c₁
  let L₂ (z : ℕ × ℕ) : ZMod p := (z.1 : ZMod p) * a₂ + (z.2 : ZMod p) * b₂ + c₂
  have he₁ : eval ![(r₁ : ℤ), s₁] f = (p : ℤ) * c₁ := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel h₁).symm
  have he₂ : eval ![(r₂ : ℤ), s₂] f = (p : ℤ) * c₂ := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel h₂).symm
  have hl₁ (z : ℕ × ℕ) : (p : ℤ) ∣ F₁ z ∧ ((p : ℤ) ^ 2 ∣ F₁ z ↔ L₁ z = 0) :=
    lift_char f r₁ s₁ z.1 z.2 a₁ b₁ c₁ rfl rfl he₁
  have hl₂ (z : ℕ × ℕ) : (p : ℤ) ∣ F₂ z ∧ ((p : ℤ) ^ 2 ∣ F₂ z ↔ L₂ z = 0) :=
    lift_char f r₂ s₂ z.1 z.2 a₂ b₂ c₂ rfl rfl he₂
  have cast_dvd (v : ℤ) : (v : ZMod p) = 0 ↔ (p : ℤ) ∣ v :=
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have cast_minor (a b c d : ℤ) :
      (p : ℤ) ∣ a * d - b * c ↔ (a : ZMod p) * d - (b : ZMod p) * c = 0 := by
    simpa only [Int.cast_sub, Int.cast_mul] using (cast_dvd (a * d - b * c)).symm
  have hn₁ : ¬ ((a₁ : ZMod p) = 0 ∧ (b₁ : ZMod p) = 0) :=
    fun h => hns₁ ⟨(cast_dvd a₁).mp h.1, (cast_dvd b₁).mp h.2⟩
  have hn₂ : ¬ ((a₂ : ZMod p) = 0 ∧ (b₂ : ZMod p) = 0) :=
    fun h => hns₂ ⟨(cast_dvd a₂).mp h.1, (cast_dvd b₂).mp h.2⟩
  have hdet := (cast_minor a₁ b₁ a₂ b₂).mp hdep
  have hR : rankOne ↔ (a₁ : ZMod p) * c₂ - (c₁ : ZMod p) * a₂ = 0 ∧
      (b₁ : ZMod p) * c₂ - (c₁ : ZMod p) * b₂ = 0 :=
    and_congr (cast_minor a₁ c₁ a₂ c₂) (cast_minor b₁ c₁ b₂ c₂)
  have hline (z : ℕ × ℕ) : (rankOne → (L₁ z = 0 ↔ L₂ z = 0)) ∧
      (¬ rankOne → ¬ (L₁ z = 0 ∧ L₂ z = 0)) := by
    have h := dependent_affine_zero (a₁ : ZMod p) b₁ c₁ a₂ b₂ c₂ z.1 z.2 hn₁ hn₂ hdet
    exact ⟨fun hr => h.1 (hR.mp hr), fun hr => h.2 (fun hr' => hr (hR.mpr hr'))⟩
  have hS : S.card = p * p := by simp only [S, Finset.card_product, Finset.card_range]
  have hsize (m : ℕ) (hm : m ≤ p) : p * p = p * (p - m) + p * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm]
  -- The complements of these zero sets are the single-point valuation-one lifts.
  have zero_card (F : ℕ × ℕ → ℤ) (hdiv : ∀ z, (p : ℤ) ∣ F z)
      (hc : (S.filter fun z => one (F z)).card = p * (p - 1)) :
      (S.filter fun z => (p : ℤ) ^ 2 ∣ F z).card = p := by
    have hcom : (S.filter fun z => one (F z)) =
        S.filter (fun z => ¬ (p : ℤ) ^ 2 ∣ F z) := by
      apply Finset.filter_congr
      intro z _
      simp only [one, hdiv z, true_and]
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun z => (p : ℤ) ^ 2 ∣ F z)
    rw [← hcom, hc, hS, hsize 1 hp.pos, Nat.mul_one] at h
    omega
  have hc₁ : Z₁.card = p := zero_card F₁ (fun z => (hl₁ z).1)
    (card_lift_padicVal_eq_one hp f hr₁ hs₁ h₁ hns₁)
  have hc₂ : Z₂.card = p := zero_card F₂ (fun z => (hl₂ z).1)
    (card_lift_padicVal_eq_one hp f hr₂ hs₂ h₂ hns₂)
  have hsub₁ : Z₁ ⊆ S := Finset.filter_subset _ _
  have hsub₂ : Z₂ ⊆ S := Finset.filter_subset _ _
  have hcount₁ : n₁ = (S \ (Z₁ ∪ Z₂)).card := by
    apply congrArg Finset.card
    ext z
    simp only [n₁, Z₁, Z₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      one, (hl₁ z).1, (hl₂ z).1, true_and]
    tauto
  have hcount₂ : n₂ = (Z₁ \ Z₂).card := by
    apply congrArg Finset.card
    ext z
    simp only [n₂, Z₁, Z₂, Finset.mem_sdiff, Finset.mem_filter, one, (hl₂ z).1, true_and]
    tauto
  have hcount₃ : n₃ = (Z₁ ∩ Z₂).card := by
    apply congrArg Finset.card
    ext z
    simp only [n₃, Z₁, Z₂, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [hcount₁, hcount₂, hcount₃]
  constructor
  · intro hr
    have heq : Z₁ = Z₂ := by
      ext z
      simp only [Z₁, Z₂, Finset.mem_filter, (hl₁ z).2, (hl₂ z).2,
        (hline z).1 hr]
    have hunion : Z₁ ∪ Z₂ = Z₂ := by simp [heq]
    refine ⟨?_, by simp [heq], by simpa [heq] using hc₂⟩
    rw [hunion, Finset.card_sdiff_of_subset hsub₂, hS, hc₂, hsize 1 hp.pos, Nat.mul_one]
    omega
  · intro hr
    have hdis : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
      (hline z).2 hr ⟨(hl₁ z).2.mp (Finset.mem_filter.mp hz₁).2,
        (hl₂ z).2.mp (Finset.mem_filter.mp hz₂).2⟩
    have hs : Z₁ ∪ Z₂ ⊆ S := Finset.union_subset hsub₁ hsub₂
    have hd : Z₁ \ Z₂ = Z₁ := by
      ext z
      exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1, fun hz =>
        Finset.mem_sdiff.mpr ⟨hz, fun hz₂ => Finset.disjoint_left.mp hdis hz hz₂⟩⟩
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.card_empty, hd, hc₁]
    rw [Finset.card_sdiff_of_subset hs, Finset.card_union_of_disjoint hdis, hc₁, hc₂, hS,
      hsize 2 hp.two_le, Nat.mul_two]
    exact ⟨by omega, rfl, rfl⟩

/-- Divisibility by `p` of a polynomial value is unchanged by a lift. -/
private lemma padicVal_dvd_eval_lift_iff (f : MvPolynomial (Fin 2) ℤ) (r s k l p : ℤ) :
    (p : ℤ) ∣ eval ![r, s] f ↔ (p : ℤ) ∣ eval ![r + k * p, s + l * p] f := by
  obtain ⟨q, hq⟩ := exists_eval_lift_remainder f r s k l p
  have hmod : eval ![r + k * p, s + l * p] f ≡ eval ![r, s] f [ZMOD p] := by
    rw [Int.modEq_iff_dvd, hq]
    exact ⟨-(k * eval ![r, s] (pderiv 0 f) + l * eval ![r, s] (pderiv 1 f) + p * q), by ring⟩
  exact hmod.dvd_iff.symm

/-- A lift of a residue below `p` stays below `p ^ 2`. -/
private lemma padicVal_add_mul_lt_pow_two {p r k : ℕ} (hr : r < p) (hk : k < p) :
    r + k * p < p ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · exact absurd hr (by simp)
  · have hle : k * p ≤ (p - 1) * p :=
      Nat.mul_le_mul_right p (Nat.le_pred_of_lt hk)
    have hle2 : p ≤ p * p := by
      nth_rewrite 1 [← mul_one p]
      exact Nat.mul_le_mul_left p hp0
    have heq : (p - 1) * p + p = p * p := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle2]
    rw [sq]
    omega

/-- **Number of points of valuation one modulo $p^2$.** Let $p$ be a prime and let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$. Suppose that for all integers
$r, s \in \{0, \dots, p - 1\}$ with $p \mid f(r, s)$, the integers $f_x(r, s)$ and $f_y(r, s)$
are not both divisible by $p$. Let $m$ be the number of pairs $(r, s)$ with $0 \le r, s < p$ and
$p \mid f(r, s)$. Then the number of pairs $(x, y)$ with $0 \le x, y < p^2$, $p \mid f(x, y)$
and $p^2 \nmid f(x, y)$ is $m p (p - 1)$.

Without the hypothesis on $f_x$ and $f_y$ the count fails: for $f = x^2 - y^2$ and $p = 3$ one
has $m = 5$, but only $24$ pairs, not $30$, have valuation $1$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82,
Corollary 2 (`integers-2026-A82-cor-2`). -/
public theorem card_padicVal_eq_one_mod_sq_eq {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ)
    (hns : ∀ r < p, ∀ s < p, (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] f →
      ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 0 f) ∧
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 1 f))) :
    ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter fun xy : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f).card =
      ((Finset.range p ×ˢ Finset.range p).filter fun rs : ℕ × ℕ =>
          (p : ℤ) ∣ MvPolynomial.eval ![(rs.1 : ℤ), rs.2] f).card * (p * (p - 1)) := by
  classical
  have hp0 : 0 < p := hp.pos
  -- The residue map sends the left-hand set into the right-hand set.
  have hmaps : ((((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter fun xy : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f) : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)).MapsTo (fun xy => (xy.1 % p, xy.2 % p))
      ((Finset.range p ×ˢ Finset.range p).filter fun rs : ℕ × ℕ =>
          (p : ℤ) ∣ MvPolynomial.eval ![(rs.1 : ℤ), rs.2] f) := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy ⊢
    obtain ⟨⟨hx, hy⟩, hdiv, -⟩ := hxy
    have hxeq : (x : ℤ) = ((x % p : ℕ) : ℤ) + ((x / p : ℕ) : ℤ) * (p : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      congr 1
      rw [mul_comm]
      exact (Nat.mod_add_div x p).symm
    have hyeq : (y : ℤ) = ((y % p : ℕ) : ℤ) + ((y / p : ℕ) : ℤ) * (p : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      congr 1
      rw [mul_comm]
      exact (Nat.mod_add_div y p).symm
    refine ⟨⟨Nat.mod_lt _ hp0, Nat.mod_lt _ hp0⟩, ?_⟩
    rw [hxeq, hyeq] at hdiv
    exact (padicVal_dvd_eval_lift_iff f _ _ _ _ _).mpr hdiv
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ rs ∈ (Finset.range p ×ˢ Finset.range p).filter (fun rs : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(rs.1 : ℤ), rs.2] f),
      ((((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter fun xy : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f).filter
        fun xy => (xy.1 % p, xy.2 % p) = rs).card = p * (p - 1)) := by
    rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hrs
    obtain ⟨⟨hr, hs⟩, hdiv⟩ := hrs
    have hgrad : ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 0 f) ∧
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 1 f)) :=
      hns r hr s hs hdiv
    have hlift := card_lift_padicVal_eq_one hp f hr hs hdiv hgrad
    -- Bijection between the fibre and the lift set.
    have hbij : ((((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter fun xy : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(xy.1 : ℤ), xy.2] f).filter
        fun xy => (xy.1 % p, xy.2 % p) = (r, s)).card =
        ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ =>
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ) + kl.1 * p, (s : ℤ) + kl.2 * p] f ∧
          ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(r : ℤ) + kl.1 * p, (s : ℤ) + kl.2 * p] f).card) := by
      apply Finset.card_bij' (fun xy _ => (xy.1 / p, xy.2 / p))
        (fun kl _ => (r + kl.1 * p, s + kl.2 * p))
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy ⊢
        obtain ⟨⟨hx, hy⟩, hdiv, hnot⟩ := hxy.1
        have hmod : (x % p, y % p) = (r, s) := hxy.2
        have hxr : x % p = r := congrArg Prod.fst hmod
        have hys : y % p = s := congrArg Prod.snd hmod
        have hxeq : (x : ℤ) = (r : ℤ) + ((x / p : ℕ) : ℤ) * (p : ℤ) := by
          have h := Nat.div_add_mod x p
          rw [hxr] at h
          have h2 : (x : ℤ) = ((p * (x / p) + r : ℕ) : ℤ) := by exact_mod_cast h.symm
          rw [h2]; push_cast; ring
        have hyeq : (y : ℤ) = (s : ℤ) + ((y / p : ℕ) : ℤ) * (p : ℤ) := by
          have h := Nat.div_add_mod y p
          rw [hys] at h
          have h2 : (y : ℤ) = ((p * (y / p) + s : ℕ) : ℤ) := by exact_mod_cast h.symm
          rw [h2]; push_cast; ring
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · have hxp : x < p * p := by rwa [sq] at hx
          exact Nat.div_lt_of_lt_mul hxp
        · have hyp : y < p * p := by rwa [sq] at hy
          exact Nat.div_lt_of_lt_mul hyp
        · rw [hxeq, hyeq] at hdiv
          exact hdiv
        · rw [hxeq, hyeq] at hnot
          exact hnot
      · intro ⟨k, l⟩ hkl
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl ⊢
        obtain ⟨⟨hk, hl⟩, hdiv, hnot⟩ := hkl
        have e1 : (r + k * p) % p = r := by
          rw [mul_comm k p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have e2 : (s + l * p) % p = s := by
          rw [mul_comm l p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        refine ⟨⟨⟨padicVal_add_mul_lt_pow_two hr hk,
          padicVal_add_mul_lt_pow_two hs hl⟩, ?_, ?_⟩, ?_⟩
        · have h1 : ((r + k * p : ℕ) : ℤ) = (r : ℤ) + (k : ℤ) * (p : ℤ) := by push_cast; ring
          have h2 : ((s + l * p : ℕ) : ℤ) = (s : ℤ) + (l : ℤ) * (p : ℤ) := by push_cast; ring
          rw [h1, h2]
          exact hdiv
        · have h1 : ((r + k * p : ℕ) : ℤ) = (r : ℤ) + (k : ℤ) * (p : ℤ) := by push_cast; ring
          have h2 : ((s + l * p : ℕ) : ℤ) = (s : ℤ) + (l : ℤ) * (p : ℤ) := by push_cast; ring
          rw [h1, h2]
          exact hnot
        · exact Prod.ext e1 e2
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
        obtain ⟨⟨hx, hy⟩, -, -⟩ := hxy.1
        have hmod : (x % p, y % p) = (r, s) := hxy.2
        have hxr : x % p = r := congrArg Prod.fst hmod
        have hys : y % p = s := congrArg Prod.snd hmod
        have hx1 : r + x / p * p = x := by
          have h := Nat.div_add_mod x p
          rw [hxr] at h
          rw [mul_comm (x / p) p, add_comm r (p * (x / p))]
          exact h
        have hy1 : s + y / p * p = y := by
          have h := Nat.div_add_mod y p
          rw [hys] at h
          rw [mul_comm (y / p) p, add_comm s (p * (y / p))]
          exact h
        exact Prod.ext hx1 hy1
      · intro ⟨k, l⟩ hkl
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl
        obtain ⟨⟨hk, hl⟩, -, -⟩ := hkl
        have e1 : (r + k * p) / p = k := by
          rw [mul_comm k p, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hr, zero_add]
        have e2 : (s + l * p) / p = l := by
          rw [mul_comm l p, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hs, zero_add]
        exact Prod.ext e1 e2
    rw [hbij, hlift]
  rw [Finset.sum_congr rfl hfiber]
  simp [Finset.sum_const, Nat.mul_comm]

end MetaMathlibExt

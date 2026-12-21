/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Exceptional and balanced admission at a prescribed capacity -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoTrackAdmissionCutoffs

/-- **Total score lost by the exceptional-or-balanced admission rule.** Two marks
are independent and uniform on the unit square. A student qualifies with either
mark at least $b$ or both at least $a$, where $0≤a≤b≤1$. Value the higher mark
at face value and give the lower mark weight $u$. The loss below is defined as the polynomial
$uba^2+b^2a-(2u+1)a^3/3$; `lost_eq_integral` proves that it equals twice the integral of
$y+ux$ over the ordered marks $0≤x≤a$, $x≤y≤b$. Read probabilistically, this is the total
score of rejected students, the factor two counting both orders of the marks; the theorem
proves the integral identity, not this model.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses comparisons
between available actions. The admission rules and academic objective are defined here. -/
def lost (u a b : ℝ) := u * b * a ^ 2 + b ^ 2 * a - (2 * u + 1) * a ^ 3 / 3

/-- **The loss is an integral of rejected scores.** For all real $u,a,b$, twice the iterated
integral of $y+ux$ over $0≤x≤a$ and $x≤y≤b$ equals `lost u a b`.

Source: the identity is proved here. -/
theorem lost_eq_integral (u a b : ℝ) :
    2 * ∫ x in (0 : ℝ)..a, ∫ y in x..b, (y + u * x) = lost u a b := by
  have ii {f : ℝ → ℝ} (hf : Continuous f) (c d : ℝ) :
      IntervalIntegrable f MeasureTheory.volume c d :=
    hf.intervalIntegrable c d
  have inner (x : ℝ) : ∫ y in x..b, (y + u * x) = (b ^ 2 - x ^ 2) / 2 + u * x * (b - x) := by
    rw [intervalIntegral.integral_add (ii (f := fun y => y) continuous_id _ _)
      intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [inner]
  have outer : ∫ x in (0 : ℝ)..a, ((b ^ 2 - x ^ 2) / 2 + u * x * (b - x)) =
      ∫ x in (0 : ℝ)..a, (b ^ 2 / 2 + u * b * x - (1 / 2 + u) * x ^ 2) := by
    congr 1; funext x; ring
  rw [outer, intervalIntegral.integral_sub (ii (by fun_prop) _ _) (ii (by fun_prop) _ _),
    intervalIntegral.integral_add intervalIntegrable_const (ii (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul]
  simp only [lost]
  ring

/-- **The best two-track cutoffs coalesce with a single route at low capacity.**
Fix a rejected fraction $0<d<1$ and a positive weaker-mark weight $u$. Among all
ordered cutoffs on the unit square rejecting exactly $d$, the uniquely optimal
cutoffs satisfy $B=\min(1,(1+u)A)$ and $2AB-A²=d$. The standout route admits a
positive mass exactly when $(1+u)²d<1+2u$. Beyond that point every admittee must
meet the lower cutoff in both subjects, up to a set of probability zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a choice
with its alternatives. The two-cutoff design and capacity threshold are derived here. -/
theorem admissions (u d : ℝ) (weight : 0 < u) (mass : d ∈ Set.Ioo 0 1) :
    let B := fun a : ℝ => min 1 ((1 + u) * a)
    let feasible := fun a b : ℝ => 0≤a ∧ a≤b ∧ b≤1 ∧ 2 * a * b - a ^ 2=d
    ∃ A ∈ Set.Ioo (0 : ℝ) 1, feasible A (B A) ∧ (B A<1 ↔ (1 + u) ^ 2 * d<1 + 2 * u) ∧
      ∀ a b, feasible a b → lost u A (B A)≤lost u a b ∧
        (lost u a b=lost u A (B A) ↔ a=A ∧ b=B A) := by
  intro B feasible; let G := fun a : ℝ => 2 * a * B a - a ^ 2
  have cv := intermediate_value_Icc (f := G) (show (0 : ℝ)≤1 by norm_num)
    (by dsimp [G, B]; fun_prop)
  have g0 : G 0=0 := by dsimp [G, B]; ring
  have g1 : G 1=1 := by dsimp [G, B]; rw [min_eq_left (by linarith)]; ring
  obtain ⟨A, hA, eq⟩ := cv (show d ∈ Set.Icc (G 0) (G 1) by
    rw [g0, g1]; exact ⟨mass.1.le, mass.2.le⟩)
  have ap : 0<A := lt_of_le_of_ne hA.1 (by rintro rfl; rw [g0] at eq; linarith [mass.1])
  have hi : A<1 := lt_of_le_of_ne hA.2 (by rintro rfl; rw [g1] at eq; linarith [mass.2])
  have au : A≤(1 + u) * A := by nlinarith only [mul_nonneg weight.le ap.le]
  have bl : A≤B A := le_min hA.2 au; have bh : B A≤1 := min_le_left ..
  change 2 * A * B A - A ^ 2=d at eq; have kpos : 0<1 + 2 * u := by linarith
  have K : d≤(1 + 2 * u) * A ^ 2 := by
    nlinarith only [eq, mul_le_mul_of_nonneg_left (min_le_right 1 ((1 + u) * A)) ap.le]
  have phase : B A<1 ↔ (1 + u) ^ 2 * d<1 + 2 * u := by
    by_cases free : (1 + u) * A<1
    · have cut : B A=(1 + u) * A := min_eq_right free.le; rw [cut] at eq ⊢
      have ed : d=(1 + 2 * u) * A ^ 2 := by nlinarith only [eq]
      rw [ed]; have pos : 0<(1 + u) * A := by positivity
      constructor
      · intro _; nlinarith only [mul_pos kpos (mul_pos (sub_pos.mpr free)
          (show 0<1 + (1 + u) * A by linarith))]
      · intro _; exact free
    · have hit : B A=1 := min_eq_left (le_of_not_gt free); rw [hit] at eq ⊢
      constructor
      · intro no; exact False.elim (lt_irrefl _ no)
      · intro h; have l := le_of_not_gt free
        have fac : 0≤1 + 2 * u - (1 + u) * A := by
          nlinarith only [au, hA.2, mul_nonneg weight.le (sub_nonneg.mpr hA.2)]
        have contradiction := mul_nonneg (sub_nonneg.mpr l) fac
        nlinarith only [contradiction, h, congrArg (fun z => (1 + u) ^ 2 * z) eq]
  let F := fun x : ℝ => d ^ 2 / 4 / x + (1 + u) * d * x / 2 - (2 * u + 1) * x ^ 3 / 12
  have model a b (pos : 0<a) (e : 2 * a * b - a ^ 2=d) : F a=lost u a b := by
    dsimp [F, lost]; rw [← e]; field_simp; ring
  have derivative x (xp : 0<x) : deriv F x=
      (d - x ^ 2) * ((1 + 2 * u) * x ^ 2 - d) / (4 * x ^ 2) := by
    have v := (((hasDerivAt_const x (d ^ 2 / 4)).div (hasDerivAt_id x) xp.ne').add
      (((hasDerivAt_id x).const_mul ((1 + u) * d)).div_const 2)).sub
      ((((hasDerivAt_id x).pow 3).const_mul (2 * u + 1)).div_const 12)
    rw [show deriv F x=_ from v.deriv]; dsimp; field_simp; ring
  refine ⟨A,⟨ap, hi⟩,⟨ap.le, bl, bh, eq⟩, phase, ?_⟩; intro a b ⟨an, ab, bu, e⟩
  have pos : 0<a := lt_of_le_of_ne an (by rintro rfl; simp at e; linarith [mass.1])
  have cap : a ^ 2≤d := by nlinarith only [e, mul_nonneg an (sub_nonneg.mpr ab)]
  have strict : a≠A → F A<F a := by
    intro ne; rcases lt_or_gt_of_ne ne with small|large
    · have interiorCut : (1 + u) * A≤1 := by
        by_contra! no; have bind : B A=1 := min_eq_left no.le; rw [bind] at eq
        nlinarith only [eq, e, mul_nonneg (sub_nonneg.mpr bu) an,
          mul_pos (sub_pos.mpr small) (show 0<2 - A - a by linarith)]
      have uncapped : B A=(1 + u) * A := min_eq_right interiorCut; rw [uncapped] at eq
      have ed : (1 + 2 * u) * A ^ 2=d := by nlinarith only [eq]
      have dec : StrictAntiOn F (Set.Icc a A) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc ..)
        · dsimp [F]; fun_prop (disch := intro x hx; exact (pos.trans_le hx.1).ne')
        · intro x hx; rw [interior_Icc] at hx; have xp := pos.trans hx.1
          rw [derivative _ xp]; have lt := mul_pos (sub_pos.mpr hx.2) (add_pos ap xp)
          have t : (1 + 2 * u) * x ^ 2<d := by nlinarith only [ed, mul_pos kpos lt]
          have dx : x ^ 2<d := by nlinarith only [t, mul_nonneg weight.le (sq_nonneg x)]
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr dx) (sub_neg.mpr t))
            (by positivity)
      exact dec ⟨le_rfl, small.le⟩ ⟨small.le, le_rfl⟩ small
    · have inc : StrictMonoOn F (Set.Icc A a) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc ..)
        · dsimp [F]; fun_prop (disch := intro x hx; exact (ap.trans_le hx.1).ne')
        · intro x hx; rw [interior_Icc] at hx; have xp := ap.trans hx.1
          rw [derivative _ xp]; have t := mul_pos (sub_pos.mpr hx.1) (add_pos xp ap)
          have dx : x ^ 2<d := by nlinarith only [cap, mul_pos (sub_pos.mpr hx.2) (add_pos pos xp)]
          have xt : d<(1 + 2 * u) * x ^ 2 := by nlinarith only [K, mul_pos kpos t]
          exact div_pos (mul_pos (sub_pos.mpr dx) (sub_pos.mpr xt)) (by positivity)
      exact inc ⟨le_rfl, large.le⟩ ⟨large.le, le_rfl⟩ large
  by_cases same : a=A
  · subst a; have bob : b=B A := by
      apply (mul_left_cancel₀ ap.ne'); nlinarith only [e, eq]
    subst b; simp
  · have lt := strict same; rw [model _ _ ap eq, model _ _ pos e] at lt
    exact ⟨lt.le, iff_of_false lt.ne' (fun v => same v.1)⟩

end MathlibExt.GameTheory.TwoTrackAdmissionCutoffs

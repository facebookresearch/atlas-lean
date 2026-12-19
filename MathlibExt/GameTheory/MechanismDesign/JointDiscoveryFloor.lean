/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Paying two independent suppliers for single and joint coverage -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JointDiscoveryFloor

/-- **A service contract with both an availability promise and a redundancy promise.**
The two independent suppliers deliver with probabilities $x,y$ in the unit interval.
A supplier promised its own success bonus $x$ chooses effort $x$ at quadratic cost
$x^2/2$; take that response and its expected payroll $x^2$ as inputs. The customer
permits joint failure at most $a^2$ but also wants both deliveries with probability
at least $b^2$. Zero probability or full reliability is allowed for either supplier.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
payoffs. The two service promises and individual costs are specified here. -/
def feasible (a b x y : ℝ) := x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧
  (1 - x) * (1 - y)≤a ^ 2 ∧ b ^ 2≤x * y

/-- **A redundancy promise is initially free, then raises payroll, then forces equal efforts.**
Assume $0<a<1/2$ and $0≤b≤1$. If $b≤1-a$, set $t=\max(a,b)$. The optimal efforts
are the two roots with sum $1-a^2+t^2$ and product $t^2$, in either order. Their
payroll is the square of that sum less twice the product; raising $b$ up to $a$
therefore costs nothing. For $b≥1-a$ the sole cheapest pair is $(b,b)$ at payroll
$2b^2$. The two descriptions agree at $b=1-a$. All minima are attained and include
the two independent suppliers' expected success payments, not merely success rates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the choice
context. The transition between the two service guarantees is derived here. -/
theorem guarantee (a b : ℝ) (outage : a ∈ Set.Ioo 0 (1 / 2)) (joint : b ∈ Set.Icc 0 1) :
    let t := max a b; let s := 1 - a ^ 2 + t ^ 2
    let V := if b≤1 - a then s ^ 2 - 2 * t ^ 2 else 2 * b ^ 2
    (∃ x y, feasible a b x y ∧ x ^ 2 + y ^ 2=V) ∧ ∀ x y, feasible a b x y →
      V≤x ^ 2 + y ^ 2 ∧ (x ^ 2 + y ^ 2=V ↔
        if b≤1 - a then x + y=s ∧ x * y=t ^ 2 else x=b ∧ y=b) := by
  intro t s V; have ap := outage.1; have al := outage.2; have bn := joint.1; have bb := joint.2
  have at0 : a≤t := le_max_left ..; have bt : b≤t := le_max_right ..
  have tp := ap.trans_le at0
  by_cases low : b≤1 - a
  · have lim : t≤1 - a := max_le (by linarith) low
    have high : 2 * t≤s := by
      dsimp [s]; nlinarith only [mul_nonneg (show 0≤1 - t - a by linarith)
        (show 0≤1 - t + a by linarith)]
    have sl : s<2 := by
      dsimp [s]; nlinarith only [mul_nonneg (show 0≤1 - a - t by linarith)
        (show 0≤1 - a + t by linarith), ap]
    have rad : 0≤s ^ 2 - 4 * t ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr high) (show 0≤s + 2 * t by linarith)]
    let z := Real.sqrt (s ^ 2 - 4 * t ^ 2); have root : z ^ 2=s ^ 2 - 4 * t ^ 2 := Real.sq_sqrt rad
    have zn : 0≤z := Real.sqrt_nonneg _
    have zlow : z≤s := by
      by_contra no
      nlinarith only [root, sq_nonneg t, mul_pos (sub_pos.mpr (lt_of_not_ge no))
        (show 0<z + s by linarith)]
    have zhigh : z≤2 - s := by
      by_contra no
      have oh := mul_pos (sub_pos.mpr (lt_of_not_ge no)) (show 0<z + (2 - s) by linarith)
      dsimp [s] at root oh; nlinarith only [root, oh, sq_nonneg a]
    let x := (s - z) / 2; let y := (s + z) / 2
    have prod : x * y=t ^ 2 := by dsimp [x, y]; nlinarith only [root]
    have sum : x + y=s := by dsimp [x, y]; ring
    have v0 : V=s ^ 2 - 2 * t ^ 2 := by simp only [V, low,↓reduceIte]
    refine ⟨⟨x, y,⟨⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩,
      ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp [s] at sum; nlinarith only [prod, sum]
    · nlinarith only [prod, mul_nonneg (sub_nonneg.mpr bt) (show 0≤t + b by linarith)]
    · rw [v0]; nlinarith only [prod, congrArg (fun z : ℝ => z ^ 2) sum]
    · intro i j ⟨_, _, service, pair⟩; simp only [v0, low,↓reduceIte]
      have sn : 1≤s := by
        dsimp [s]; nlinarith only [mul_nonneg (sub_nonneg.mpr at0) (show 0≤t + a by linarith)]
      have smallSq : (s - 1) ^ 2≤(i + j - 1) ^ 2 := by
        rcases le_total b a with l|h
        · dsimp [s, t]; rw [max_eq_left l]; nlinarith only [sq_nonneg (i + j - 1)]
        · have eq : t=b := max_eq_right h
          have u : s ≤ i + j := by dsimp [s]; rw [eq]; nlinarith only [pair, service]
          nlinarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ i + j + s - 2 by linarith)]
      have above : V ≤ i ^ 2 + j ^ 2 := by
        rw [v0]; dsimp [s] at smallSq ⊢; nlinarith only [smallSq, service]
      refine ⟨v0 ▸ above, ?_, ?_⟩
      · intro win; have equality : (i + j - 1) ^ 2=(s - 1) ^ 2 := by
          dsimp [s] at win smallSq ⊢; nlinarith only [win, service, smallSq]
        have total : i + j=s := by
          rcases le_total b a with l|h
          · dsimp [s, t] at equality ⊢; rw [max_eq_left l] at equality ⊢; nlinarith only [equality]
          · have eq : t=b := max_eq_right h
            have u : s ≤ i + j := by dsimp [s]; rw [eq]; nlinarith only [pair, service]
            by_contra no
            have strict := lt_of_le_of_ne u (Ne.symm no)
            nlinarith only [equality, mul_pos (sub_pos.mpr strict)
              (show 0 < i + j + s - 2 by linarith)]
        exact ⟨total, by nlinarith only [win, congrArg (fun z : ℝ => z ^ 2) total]⟩
      · rintro ⟨one, two⟩; nlinarith only [two, congrArg (fun z : ℝ => z ^ 2) one]
  · have large := lt_of_not_ge low; have v0 : V=2 * b ^ 2 := by simp only [V, low,↓reduceIte]
    have ok : feasible a b b b := ⟨joint, joint, by
      nlinarith only [mul_nonneg (show 0≤a - (1 - b) by linarith)
        (show 0≤a + (1 - b) by linarith)], by nlinarith⟩
    refine ⟨⟨b, b, ok, by rw [v0]; ring⟩, ?_⟩; intro x y ⟨hx, hy, _, pair⟩
    simp only [v0, low,↓reduceIte]
    refine ⟨by nlinarith only [pair, sq_nonneg (x - y)], ?_, ?_⟩
    · intro win; have eq : x=y := by nlinarith only [pair, win, sq_nonneg (x - y)]
      have eq2 : x=b := by
        subst y; have prod : (x - b) * (x + b)=0 := by nlinarith only [win]
        rcases mul_eq_zero.mp prod with l|r
        · exact sub_eq_zero.mp l
        · linarith only [hx.1, bn, r]
      exact ⟨eq2, eq.symm.trans eq2⟩
    · rintro ⟨rfl, rfl⟩; ring

end MathlibExt.GameTheory.JointDiscoveryFloor

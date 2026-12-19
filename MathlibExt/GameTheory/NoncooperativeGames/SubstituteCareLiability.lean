/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Sharing a service loss between substitute prevention technologies -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SubstituteCareLiability

/-- **Expense of a party with exposure $a$ and care $x$.** For real numbers $a$, $x$, $y$,
the expense is $x^2/2+a(1-x)(1-y)$. Suppose two parties independently prevent a loss with
chances $x$ and $y$, and either success suffices. Then this is the expected expense of the
party with exposure $a$ and care $x$: its effort cost $x^2/2$, plus $a$ times the chance
$(1-x)(1-y)$ that both fail.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The service technology and liability rule are defined here. -/
def expense (a x y : ℝ) := x ^ 2 / 2 + a * (1 - x) * (1 - y)

/-- **A symmetric service technology need not call for equal liability.** Let $0<h<1$,
and give the two parties exposures $a$ and $h-a$, with expenses as in `expense`. For each
split $0≤a≤h$, there is exactly one pair of care levels in $[0,1]$ such that each party's care
minimizes its own expense over $[0,1]$, given the other's: $x=(a-a(h-a))/(1-a(h-a))$ and
$y=(h-a-a(h-a))/(1-a(h-a))$. Let $Q=\min(h^2/4,(1-h)^2)$ and $A=(h-\sqrt{h^2-4Q})/2$. Then
$0≤A≤h$ and $A(h-A)=Q$. Over $0≤a≤h$, the combined equilibrium expense is smallest at $a=A$,
and it attains this minimum exactly at $a=A$ and $a=h-A$. Moreover, $A=h/2$ if and only if
$h≤2/3$, and $0<A<h/2$ when $h>2/3$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the individual
comparison. The optimal allocations and loss threshold are derived here. -/
theorem split (h : ℝ) (loss : h ∈ Set.Ioo (0 : ℝ) 1) :
    let I := Set.Icc (0 : ℝ) 1; let D := Set.Icc 0 h; let z := fun a : ℝ => a * (h - a)
    let x := fun a => (a - z a) / (1 - z a); let y := fun a => (h - a - z a) / (1 - z a)
    let eq := fun a u v => u ∈ I ∧ v ∈ I ∧ (∀ t ∈ I, expense a u v≤expense a t v) ∧
      (∀ t ∈ I, expense (h - a) v u≤expense (h - a) t u)
    let W := fun a => expense a (x a) (y a) + expense (h - a) (y a) (x a)
    let Q := min (h ^ 2 / 4) ((1 - h) ^ 2); let A := (h - Real.sqrt (h ^ 2 - 4 * Q)) / 2
    (∀ a ∈ D,∀ u v, eq a u v ↔ u=x a ∧ v=y a) ∧ A ∈ D ∧ z A=Q ∧
      (∀ a ∈ D, W A≤W a ∧ (W a=W A ↔ a=A ∨ a=h - A)) ∧
      ((A=h / 2 ↔ h≤2 / 3) ∧ (2 / 3<h → 0<A ∧ A<h / 2)) := by
  intro I D z x y eq W Q A; have hp := loss.1; have hu := loss.2
  have fit a (ha : a ∈ D) : 0≤z a ∧ z a≤h ^ 2 / 4 ∧ z a<1 := by
    dsimp [z]; have lo := ha.1; have hi := ha.2
    refine ⟨mul_nonneg lo (sub_nonneg.mpr hi), by nlinarith only [sq_nonneg (2 * a - h)], ?_⟩
    nlinarith only [sq_nonneg (2 * a - h), mul_self_lt_mul_self hp.le hu]
  have best a v (pa : a ∈ I) (pv : v ∈ I) u : (u ∈ I ∧ ∀ t ∈ I, expense a u v≤expense a t v) ↔
      u=a * (1 - v) := by
    let m := a * (1 - v); have m0 : 0≤m := mul_nonneg pa.1 (sub_nonneg.mpr pv.2)
    have m1 : m≤1 := by dsimp [m]; nlinarith only [pa.2, mul_nonneg pa.1 pv.1]
    have diff t : expense a t v - expense a m v=(t - m) ^ 2 / 2 := by dsimp [expense, m]; ring
    constructor
    · rintro ⟨_, yes⟩; by_contra ne; have opt := yes m ⟨m0, m1⟩
      nlinarith only [opt, diff u, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro rfl; exact ⟨⟨m0, m1⟩, fun t _ => by nlinarith only [diff t, sq_nonneg (t - m)]⟩
  have weights a (ha : a ∈ D) : let b := h - a
      x a ∈ I ∧ y a ∈ I ∧ x a=a * (1 - y a) ∧ y a=b * (1 - x a) := by
    intro b; have bn : 0≤b := sub_nonneg.mpr ha.2
    have den := sub_pos.mpr (fit a ha).2.2
    have aa := ha.1; have ab := ha.2; have bu : b≤1 := by dsimp [b]; linarith
    have au : a≤1 := by linarith
    have xp : 0≤a - z a := by dsimp [z]; nlinarith only [mul_nonneg aa (sub_nonneg.mpr bu)]
    have yp : 0≤h - a - z a := by dsimp [z]; nlinarith only [mul_nonneg bn (sub_nonneg.mpr au)]
    refine ⟨⟨div_nonneg xp den.le, (div_le_one den).2 (by linarith)⟩,
      ⟨div_nonneg yp den.le, (div_le_one den).2 (by dsimp [b] at bu; linarith)⟩, ?_, ?_⟩
    all_goals dsimp only [x, y, b]; field_simp; dsimp [z]; ring
  have eqn a (ha : a ∈ D) u v : eq a u v ↔ u=x a ∧ v=y a := by
    have aa : a ∈ I := ⟨ha.1, ha.2.trans hu.le⟩
    have bb : h - a ∈ I := ⟨sub_nonneg.mpr ha.2, by linarith [ha.1]⟩
    obtain ⟨px, py, ex, ey⟩ := weights a ha
    constructor
    · rintro ⟨pu, pv, bu, bv⟩; have e := (best _ _ aa pv u).1 ⟨pu, bu⟩
      have f := (best _ _ bb pu v).1 ⟨pv, bv⟩
      have ux : u=x a := by
        apply mul_right_cancel₀ (sub_pos.mpr (fit _ ha).2.2).ne'
        dsimp [z]
        nlinarith only [e, ex, congrArg (fun t : ℝ => a * t) f, congrArg (fun t : ℝ => a * t) ey]
      exact ⟨ux, by rw [f, ey, ux]⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨px, py, ((best _ _ aa py _).2 ex).2, ((best _ _ bb px _).2 ey).2⟩
  have qn : 0<Q := lt_min (by positivity) (sq_pos_of_pos (sub_pos.mpr hu))
  have ql : Q≤h ^ 2 / 4 := min_le_left ..; have qr : Q≤(1 - h) ^ 2 := min_le_right ..
  let r := Real.sqrt (h ^ 2 - 4 * Q); have rn : 0≤r := Real.sqrt_nonneg _
  have rr : r ^ 2=h ^ 2 - 4 * Q := Real.sq_sqrt (by linarith)
  have rh : r<h := by by_contra! ge; nlinarith only [rr, qn, mul_self_le_mul_self hp.le ge]
  have ap : 0<A := by change 0<(h - r) / 2; linarith
  have ad : A ∈ D := ⟨ap.le, by change (h - r) / 2≤h; linarith⟩
  have az : z A=Q := by change (h - r) / 2 * (h - (h - r) / 2)=Q; nlinarith only [rr]
  let C := h - h ^ 2 / 2; let T := fun a => 1 / (1 - z a)
  have cp : 0<C := by dsimp [C]; nlinarith only [hp, mul_pos hp (sub_pos.mpr hu)]
  have shape a (ha : a ∈ D) : W a=C * (T a) ^ 2 - T a + 1 := by
    have den := sub_pos.mpr (fit _ ha).2.2
    dsimp only [W, x, y, expense, C, T]; field_simp; dsimp [z]; ring
  have on a (ha : a ∈ D) : 0<1 - z a := sub_pos.mpr (fit a ha).2.2
  have equal a : z a=Q ↔ a=A ∨ a=h - A := by
    rw [← az]; dsimp [z]; constructor
    · intro e; have p : (a - A) * (a - (h - A))=0 := by nlinarith only [e]
      rcases mul_eq_zero.mp p with e|e <;> grind
    · rintro (rfl|rfl) <;> ring
  have gap a (ha : a ∈ D) : W a - W A=(T a - T A) * (C * (T a + T A) - 1) := by
    rw [shape a ha, shape A ad]; ring
  have key a (ha : a ∈ D) : z a≠Q → W A<W a := by
    intro ne; have dt := on a ha; have da := on A ad
    by_cases eqr : Q=(1 - h) ^ 2
    · have mid : 2 * C * T A=1 := by
        dsimp only [T]; rw [mul_one_div, div_eq_iff da.ne']; dsimp only [C]; rw [az, eqr]; ring
      have diff : T a≠T A := by
        intro e; have p := (div_eq_div_iff dt.ne' da.ne').mp e; apply ne; linarith only [p, az]
      nlinarith only [gap a ha, mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr diff)),
        congrArg (fun v : ℝ => v * (T a - T A)) mid]
    · have eql : Q=h ^ 2 / 4 := by
        dsimp [Q] at eqr ⊢; rcases le_total (h ^ 2 / 4) ((1 - h) ^ 2) with l|l
        · exact min_eq_left l
        · exact False.elim (eqr (min_eq_right l))
      have zl : z a<Q := lt_of_le_of_ne (eql ▸ (fit a ha).2.1) ne
      have tl : T a<T A := by apply (div_lt_div_iff₀ dt da).2; linarith only [zl, az]
      have top : 2 * C * T A≤1 := by
        dsimp [T]; rw [mul_one_div]; apply (div_le_one da).2; dsimp [C]; nlinarith only [qr, az]
      have neg : C * (T a + T A)<1 := by nlinarith only [top, mul_lt_mul_of_pos_left tl cp]
      nlinarith only [gap a ha, mul_pos_of_neg_of_neg (sub_neg.mpr tl) (sub_neg.mpr neg)]
  refine ⟨eqn, ad, az, ?_, ?_, ?_⟩
  · intro a ha; by_cases e : z a=Q
    · have t : T a=T A := by dsimp [T]; rw [e, az]
      have f : W a=W A := by rw [shape a ha, shape A ad, t]
      exact ⟨f.ge,⟨fun _ => (equal _).mp e, fun _ => f⟩⟩
    · have k := key a ha e
      exact ⟨k.le, fun f => False.elim (k.ne f.symm), fun v => False.elim (e ((equal _).mpr v))⟩
  · change (h - r) / 2=h / 2 ↔ h≤2 / 3
    have sign : h ^ 2 / 4≤(1 - h) ^ 2 ↔ h≤2 / 3 := by
      constructor <;> intro e <;> by_contra! bad
      · nlinarith only [e, mul_pos (show 0<3 * h - 2 by linarith) (show 0<2 - h by linarith)]
      · nlinarith only [bad, mul_nonneg (show 0≤2 - 3 * h by linarith) (show 0≤2 - h by linarith)]
    dsimp only [Q] at rr; rw [min_def] at rr; split_ifs at rr <;> grind
  · intro high; refine ⟨ap, ?_⟩; change (h - r) / 2<h / 2
    have lt : (1 - h) ^ 2<h ^ 2 / 4 := by
      nlinarith only [mul_pos (show 0<3 * h - 2 by linarith) (show 0<2 - h by linarith)]
    dsimp only [Q] at rr; rw [min_eq_right lt.le] at rr
    by_contra! b; nlinarith only [rr, rn, b, lt]

end MathlibExt.GameTheory.SubstituteCareLiability

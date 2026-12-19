/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Disagreement charges at a joint forecasting desk -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JointForecastDesk

/-- **Expected cost of one analyst's report.** For reals $p,c,x,y$, with $m=(x+y)/2$,
`cost p c x y` is $p(1-m)^2+(1-p)m^2+c(x-y)^2/4$. When $x,y\in[0,1]$ are two announcements
averaged into the desk forecast $m$, and $p\in[0,1]$ is the analyst's belief in a binary
event, this is the expected squared error of $m$ plus $c/4$ times the squared disagreement.
The analyst chooses only $x$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 16.3, p. 294, presents quadratic
scoring. The jointly published forecast and disagreement charge are specified here. -/
def cost (p c x y : ℝ) := let m := (x + y) / 2
  p * (1 - m) ^ 2 + (1 - p) * m ^ 2 + c * (x - y) ^ 2 / 4

-- The greatest distortion is attained at beliefs $p=0$, $q=(1+c)/2$, with announcements
-- zero and one.

/-- **Extreme announcements move the desk forecast toward one half.** Let $0<c<1$. For
beliefs $p,q$, an equilibrium is a pair $x,y\in[0,1]$ such that $x$ minimises
$z\mapsto$ `cost p c z y` and $y$ minimises $z\mapsto$ `cost q c z x` over $z\in[0,1]$.
Suppose $0≤p≤q$ and $p+q≤1$. Then there is exactly one equilibrium $(x,y)$. If
$(1+c)p≤(1-c)q$, the analyst with belief $p$ reports $x=0$ and the other reports
$y=\min(1,2q/(1+c))$. Otherwise the analyst with belief $p$ reports
$x=(p+q)/2-(q-p)/(2c)$ and the other reports $y=(p+q)/2+(q-p)/(2c)$. The distortion
$(x+y)/2-(p+q)/2$ of the equilibrium is nonnegative for every such pair $p,q$, and
$(1-c)/4$ is its greatest value over all such pairs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 16.3, p. 294, supplies the binary
scoring convention. The equilibrium and sharp distortion are derived here. -/
theorem desk (c : ℝ) (fee : c ∈ Set.Ioo (0 : ℝ) 1) :
    let I := Set.Icc (0 : ℝ) 1; let pair := fun p q : ℝ => 0≤p ∧ p≤q ∧ p + q≤1
    let eq := fun p q x y => x ∈ I ∧ y ∈ I ∧ (∀ z ∈ I, cost p c x y≤cost p c z y) ∧
      ∀ z ∈ I, cost q c y x≤cost q c z x
    let X := fun p q : ℝ => if (1 + c) * p≤(1 - c) * q then 0 else (p + q - (q - p) / c) / 2
    let Y := fun p q : ℝ => if (1 + c) * p≤(1 - c) * q then min 1 (2 * q / (1 + c)) else
      (p + q + (q - p) / c) / 2
    (∀ p q, pair p q → ∀ x y, eq p q x y ↔ x=X p q ∧ y=Y p q) ∧
      (∀ p q, pair p q → 0≤(X p q + Y p q - p - q) / 2) ∧
      IsGreatest {e | ∃ p q, pair p q ∧ e=(X p q + Y p q - p - q) / 2} ((1 - c) / 4) := by
  intro I pair eq X Y; have cp := fee.1; have cu := fee.2
  have den : 0<1 + c := by linarith
  have nc : 0<1 - c := by linarith
  let clip := fun v : ℝ => max 0 (min 1 v)
  let raw := fun (p y : ℝ) => (2 * p - (1 - c) * y) / (1 + c)
  have rule p x y : (x ∈ I ∧ ∀ z ∈ I, cost p c x y≤cost p c z y) ↔ x=clip (raw p y) := by
    let b := raw p y; let k := clip b
    have id : b * (1 + c)=2 * p - (1 - c) * y := div_mul_cancel₀ _ den.ne'
    have inc z : 4 * (cost p c z y - cost p c k y)=(1 + c) * (z - k) * (z + k - 2 * b) := by
      dsimp [cost]; nlinarith only [congrArg (fun u : ℝ => (z - k) * u) id]
    have ik : k ∈ I := ⟨le_max_left .., by dsimp [k, clip]; grind⟩
    have pos z (iz : z ∈ I) (ne : z≠k) : cost p c k y<cost p c z y := by
      have zl := iz.1; have zu := iz.2; have v := inc z
      rcases lt_or_ge b 0 with l|l
      · have ek : k=0 := by dsimp [k, clip]; grind
        rw [ek] at v ne ⊢; have zp := lt_of_le_of_ne zl (Ne.symm ne)
        nlinarith only [v, mul_pos (mul_pos den zp) (show 0<z - 2 * b by linarith)]
      · rcases lt_or_ge 1 b with h | h
        · have ek : k=1 := by dsimp [k, clip]; grind
          rw [ek] at v ne ⊢; have low := lt_of_le_of_ne zu ne
          nlinarith only [v, mul_pos den (mul_pos_of_neg_of_neg (show z - 1<0 by linarith)
            (show z + 1 - 2 * b<0 by linarith))]
        · have ek : k=b := by dsimp [k, clip]; grind
          rw [ek] at v ne ⊢
          nlinarith only [v, mul_pos den (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    constructor
    · rintro ⟨ix, h⟩; by_contra ne; exact (pos x ix ne).not_ge (h k ik)
    · rintro rfl; refine ⟨ik, ?_⟩; intro z iz
      change cost p c k y≤_; by_cases e : z=k
      · rw [e]
      · exact (pos z iz e).le
  have sys p q x y : eq p q x y ↔ x=clip (raw p y) ∧ y=clip (raw q x) := by
    rw [← rule,← rule]; dsimp only [eq]; tauto
  have fit p q (hp : pair p q) : eq p q (X p q) (Y p q) := by
    obtain ⟨pn, pq, total⟩ := hp; rw [sys]; dsimp only [X, Y]
    split_ifs with small
    · have qn : 0≤q := by linarith
      have rb : raw q 0=2 * q / (1 + c) := by dsimp [raw]; ring
      have non := div_nonneg (show 0≤2 * q by linarith) den.le
      rw [rb]; dsimp [clip]; refine ⟨?_, by grind⟩; apply Eq.symm
      apply max_eq_left; apply le_trans (min_le_right ..)
      apply div_nonpos_of_nonpos_of_nonneg _ den.le
      rw [min_def]; split_ifs with h
      · have qh := (le_div_iff₀ den).1 h; linarith only [total, qh]
      · have id := div_mul_cancel₀ (2 * q) den.ne'
        apply (mul_le_mul_iff_left₀ den).1
        nlinarith only [small, congrArg (fun x : ℝ => (1 - c) * x) id]
    · let z := (q - p) / c; have id : z * c=q - p := div_mul_cancel₀ _ cp.ne'
      have zp : 0≤z := div_nonneg (sub_nonneg.mpr pq) cp.le
      have ub : z≤p + q := (div_le_iff₀ cp).2 (by linarith only [small])
      have b1 : raw p ((p + q + z) / 2)=(p + q - z) / 2 :=
        (div_eq_iff den.ne').2 (by nlinarith only [id])
      have b2 : raw q ((p + q - z) / 2)=(p + q + z) / 2 :=
        (div_eq_iff den.ne').2 (by nlinarith only [id])
      change (p + q - z) / 2=clip (raw p ((p + q + z) / 2)) ∧
        (p + q + z) / 2=clip (raw q ((p + q - z) / 2))
      rw [b1, b2]; dsimp [clip]
      have low : 0≤(p + q - z) / 2 := by linarith
      have high : (p + q + z) / 2≤1 := by linarith
      rw [min_eq_right (by linarith), max_eq_right low,
        min_eq_right high, max_eq_right (by linarith)]
      exact ⟨rfl, rfl⟩
  have lip v w : |clip v - clip w|≤|v - w| := by
    dsimp only [clip]; clear * - v w
    simp only [abs, min_def, max_def]; split_ifs <;> linarith
  have cont p x y : (1 + c)*|clip (raw p x) - clip (raw p y)|≤(1 - c)*|x - y| := by
    have l := mul_le_mul_of_nonneg_left (lip (raw p x) (raw p y)) den.le
    have id : (1 + c) * (raw p x - raw p y)= -(1 - c) * (x - y) := by dsimp [raw]; field_simp; ring
    have a := congrArg abs id; rw [abs_mul, abs_mul, abs_of_pos den, abs_neg, abs_of_pos nc] at a
    exact l.trans_eq a
  refine ⟨?_, ?_, ?_⟩
  · intro p q pair' x y; constructor
    · intro yes; obtain ⟨u, v⟩ := (sys ..).1 yes; obtain ⟨a, b⟩ := (sys ..).1 (fit _ _ pair')
      have l := cont p y (Y p q); rw [← u,← a] at l
      have h := cont q x (X p q); rw [← v,← b] at h
      have zero : |x - X p q|+|y - Y p q|=0 := by
        by_contra ne
        have z := lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm ne)
        nlinarith only [l, h, mul_pos cp z]
      have xv : |x - X p q|=0 := by
        linarith only [zero, abs_nonneg (x - X p q), abs_nonneg (y - Y p q)]
      have yv : |y - Y p q|=0 := by linarith only [zero, xv]
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp xv), sub_eq_zero.mp (abs_eq_zero.mp yv)⟩
    · rintro ⟨rfl, rfl⟩; exact fit _ _ pair'
  · intro p q ⟨pn, pq, total⟩; dsimp [X, Y]; split_ifs with h
    · have v : p + q≤2 * q / (1 + c) := (le_div_iff₀ den).2 (by nlinarith only [h]); grind
    · linarith
  · refine ⟨⟨0, (1 + c) / 2,⟨le_rfl, by linarith, by linarith⟩, ?_⟩, ?_⟩
    · have sq := mul_pos nc den; dsimp only [X, Y]
      rw [ite_eq_left (by nlinarith only [sq]), ite_eq_left (by nlinarith only [sq])]
      have v : 2 * ((1 + c) / 2) / (1 + c)=1 := by field_simp
      rw [v, min_self]; ring
    · rintro _ ⟨p, q,⟨pn, pq, total⟩, rfl⟩; dsimp [X, Y]; split_ifs with h
      · rw [min_def]; split_ifs with cap
        · have v := (le_div_iff₀ den).1 cap; linarith
        · have v := (div_le_iff₀ den).1 (le_of_not_ge cap)
          have id := div_mul_cancel₀ (2 * q) den.ne'
          apply (mul_le_mul_iff_left₀ den).1
          nlinarith only [id, mul_le_mul_of_nonneg_left v nc.le, mul_nonneg pn den.le]
      · linarith

end MathlibExt.GameTheory.JointForecastDesk

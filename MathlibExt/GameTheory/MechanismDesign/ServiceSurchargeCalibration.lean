/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Calibrating maintenance and patience from replacement indifference quotes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ServiceSurchargeCalibration
open Finset

/-- **Discounted cycle bill for a quoted renewal charge.** A machine is replaced every
$j+1$ periods, paying $K$ at the start of each cycle and $m_i$ at age $i=0,\ldots,j$.
With per-period discount $0<d<1$, restarting the same cycle gives its infinite-horizon
cost as the one-cycle cost divided by $1-d^{j+1}$. A quote compares two specified service
lengths, regardless of whether either length minimizes cost on a wider menu.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts continuation payoffs.
The recurring maintenance experiment is defined here. -/
def bill (d : ℝ) (m : ℕ → ℝ) (K : ℝ) (j : ℕ) :=
  (K+∑ i ∈ range (j + 1), d ^ i * m i) / (1 - d ^ (j + 1))

/-- **One age-specific surcharge resolves the discount ambiguity.** Let $q_j$ make
cycles of lengths $j+1$ and $j+2$ equally costly. Let $H$ be the two-versus-three quote
when each cycle additionally charges one unit at age one only. The data are feasible
exactly when $D=q_1-H$ lies strictly between zero and one. Every compatible discount
factor equals $D$. The first maintenance increment is $q_0$ and for $j≥1$ the increment
$m_{j+1}-m_j$ is $(q_j-q_{j-1})/(1+D+\cdots+D^j)$. Maintenance levels may be signed.
Any initial level is possible and, once specified, gives a unique schedule. Equal or
nonmonotone quotes need not be discarded: identification uses no strict trend in costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, concerns repeated discounted
returns. The surcharge experiment and exact maintenance inverse are proved here. -/
theorem recover (q : ℕ → ℝ) (H : ℝ) :
    let D := q 1 - H; let shock := fun (m : ℕ → ℝ) i => m i + (if i=1 then 1 else 0)
    let fit := fun (d : ℝ) (m : ℕ → ℝ) => d ∈ Set.Ioo 0 1 ∧
      (∀ j, bill d m (q j) j=bill d m (q j) (j + 1)) ∧ bill d (shock m) H 1=bill d (shock m) H 2
    let step := fun i : ℕ => if i=0 then q 0 else
      (q i - q (i - 1)) / (∑ h ∈ range (i + 1), D ^ h)
    (∀ d m, fit d m ↔ D ∈ Set.Ioo 0 1 ∧ d=D ∧ ∀ i, m (i + 1) - m i=step i) ∧
      (∀ a : ℝ, (∃ m, fit D m ∧ m 0=a) ↔ D ∈ Set.Ioo 0 1) ∧
      ∀ d m d' m', fit d m → fit d' m' → d=d' ∧ ∀ i, m' i - m i=m' 0 - m 0 := by
  intro D shock fit step
  let Q := fun (d : ℝ) (m : ℕ → ℝ) j => ∑ i ∈ range (j + 1), d ^ i * (m (j + 1) - m i)
  have tie (d : ℝ) (hd : d ∈ Set.Ioo 0 1) (m : ℕ → ℝ) K j :
      bill d m K j=bill d m K (j + 1) ↔ K=Q d m j := by
    let S := ∑ i ∈ range (j + 1), d ^ i * m i; let w := d ^ (j + 1)
    have pos : 0 < w := pow_pos hd.1 _; have gap := sub_pos.mpr hd.2
    have lb : 0 < 1 - w := sub_pos.mpr (pow_lt_one₀ hd.1.le hd.2 (by omega))
    have ub : 0 < 1 - w * d := by nlinarith only [lb, mul_pos pos gap]
    have idx : Q d m j * (1 - d)=m (j + 1) * (1 - w) - (1 - d) * S := by
      dsimp [Q]; simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul]; dsimp [w, S]
      linear_combination -m (j + 1) * geom_sum_mul d (j + 1)
    dsimp [bill]; rw [sum_range_succ (n := j + 1), pow_succ d (j + 1)]
    change (K + S) / (1 - w)=(K + (S + w * m (j + 1))) / (1 - w * d) ↔ _
    rw [div_eq_div_iff lb.ne' ub.ne']; have factor :
        (K + S) * (1 - w * d) - (K + (S + w * m (j + 1))) * (1 - w)=
          (K - Q d m j) * (w * (1 - d)) := by
      linear_combination w * idx
    constructor
    · intro e; have zero : (K - Q d m j) * (w * (1 - d))=0 := by rw [← factor, e, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (mul_pos pos gap).ne')
    · rintro rfl; rw [sub_self, zero_mul] at factor; exact sub_eq_zero.mp factor
  have surcharge d m : Q d (shock m) 1=Q d m 1 - d := by
    norm_num [Q, shock, sum_range_succ]; ring
  have start d m : Q d m 0=m 1 - m 0 := by simp [Q]
  have diff d m j : Q d m (j + 1) - Q d m j=
      (∑ h ∈ range (j + 2), d ^ h) * (m (j + 2) - m (j + 1)) := by
    dsimp [Q]
    rw [sum_range_succ (n := j + 1), sum_range_succ (f := fun h => d ^ h) (n := j + 1), add_mul,
      sum_mul, show ∀ t s r : ℝ, t + s - r=(t - r) + s by intros; ring,← sum_sub_distrib]
    congr 1; apply sum_congr rfl; intro i _; ring
  have den (d : ℝ) (hd : 0 < d) j : 0 < ∑ h ∈ range (j + 2), d ^ h :=
    sum_pos (fun _ _ => pow_pos hd _) (by simp)
  have law d m : fit d m ↔ D ∈ Set.Ioo 0 1 ∧ d=D ∧ ∀ i, m (i + 1) - m i=step i := by
    constructor
    · rintro ⟨hd, rows, sur⟩; have eq j := (tie d hd m _ j).1 (rows j)
      have changed := (tie d hd (shock m) H 1).1 sur; rw [surcharge,← eq] at changed
      have id : d=D := by dsimp [D]; linarith only [changed]
      refine ⟨id ▸ hd, id, ?_⟩; intro i; cases i with
      | zero => simpa [step, start] using (eq 0).symm
      | succ j =>
        simp only [step, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; rw [← id]
        apply (eq_div_iff (den d hd.1 j).ne').2
        linarith only [diff d m j, eq j, eq (j + 1)]
    · rintro ⟨hd, rfl, inc⟩
      have eq j : Q D m j=q j := by
        induction j with
        | zero => simpa [start, step] using inc 0
        | succ j ih =>
          have v := inc (j + 1)
          simp only [step, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at v
          have e := (eq_div_iff (den D hd.1 j).ne').1 v
          linarith only [diff D m j, ih, e]
      exact ⟨hd, fun j => (tie _ hd _ _ _).2 (eq j).symm,
        (tie _ hd _ _ _).2 (by rw [surcharge, eq]; dsimp [D]; ring)⟩
  refine ⟨law, ?_, ?_⟩
  · intro a; constructor
    · rintro ⟨m, yes, _⟩; exact ((law _ _).1 yes).1
    · intro hd; let m := fun i => a+∑ k ∈ range i, step k
      exact ⟨m, (law _ _).2 ⟨hd, rfl, fun i => by dsimp [m]; rw [sum_range_succ]; ring⟩,
        by simp [m]⟩
  · intro d m d' m' one two; obtain ⟨_, left, a⟩ := (law _ _).1 one
    obtain ⟨_, right, b⟩ := (law _ _).1 two; refine ⟨left.trans right.symm, ?_⟩
    intro i; induction i with
    | zero => rfl
    | succ i ih => linarith only [a i, b i, ih]

end MathlibExt.GameTheory.ServiceSurchargeCalibration

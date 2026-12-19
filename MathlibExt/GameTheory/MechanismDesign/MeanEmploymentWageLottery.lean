/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Common wage lotteries at a prescribed mean workforce

Two plants face a common wage. A public calendar lottery chooses the wage before the two
plants hire; its obligation concerns mean headcount, not a separate minimum on each day.
-/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MeanEmploymentWageLottery
open Finset

/-- **Total payroll at a common wage.** For every real $w$, this is
$w\,(\max(1-w,0)+\max(3-w,0))$: the wage times the total labor hired by two plants whose
demands at wage $w$ are $\max(1-w,0)$ and $\max(3-w,0)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes randomized
choice. The labor demands and payroll agreement are specified here. -/
def wages (w : ℝ) := w * (max (1 - w) 0 + max (3 - w) 0)

/-- **The gain from a wage lottery peaks exactly at mean employment 2.**
For real $x$ let $\rho(x)=3-x$ if $x\le 2$ and $\rho(x)=(4-x)/2$ otherwise, and let $P(x)$
be `wages` at the wage $\rho(x)$. Write $A=1+\sqrt2/2$ and $B=1+\sqrt2$, and let
$E(m)=P(m)$ if $m<A$ or $m>B$, and $E(m)=(1-\sqrt2)\,m+A^2$ otherwise. Then:

1. for every $x\in[0,4]$, $\rho(x)\in[0,3]$ and $\max(1-\rho(x),0)+\max(3-\rho(x),0)=x$;
2. for every $m\in[0,4]$ and every finite family of employment levels $f_j\in[0,4]$ with
   weights $w_j\ge 0$, $\sum_j w_j=1$ and $\sum_j w_j f_j=m$, we have
   $\sum_j w_j P(f_j)\le E(m)$; if moreover $A<m<B$ and equality holds, then $f_j=A$ or
   $f_j=B$ whenever $w_j>0$;
3. for every $m\in[A,B]$, the number $p=(B-m)/(B-A)$ satisfies $p\in[0,1]$,
   $pA+(1-p)B=m$ and $pP(A)+(1-p)P(B)=E(m)$;
4. for every $m\in[0,4]$, $E(m)=P(m)$ if and only if $m\le A$ or $m\ge B$, and
   $E(m)-P(m)\le(2-A)^2$, with equality if and only if $m=2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the draw
convention. The exact wages and gain comparison are derived here. -/
theorem bargaining : let rate := fun x : ℝ => if x≤2 then 3 - x else (4 - x) / 2
    let P := fun x => wages (rate x); let r := Real.sqrt 2; let A := 1 + r / 2; let B := 1 + r
    let line := fun x => (1 - r) * x + A ^ 2; let E := fun x => if x<A ∨ B<x then P x else line x
    let I := Set.Icc (0 : ℝ) 4
    (∀ x ∈ I, rate x ∈ Set.Icc (0 : ℝ) 3 ∧
      max (1 - rate x) 0 + max (3 - rate x) 0=x) ∧
      (∀ m ∈ I,∀ {J : Type*} [Fintype J] (f w : J → ℝ), (∀ j, f j ∈ I ∧ 0≤w j) →
        (∑ j, w j)=1 → (∑ j, w j * f j)=m → (∑ j, w j * P (f j))≤E m ∧
          (A<m → m<B → (∑ j, w j * P (f j))=E m → ∀ j, 0<w j → f j=A ∨ f j=B)) ∧
      (∀ m ∈ Set.Icc A B, let p := (B - m) / (B - A)
        p ∈ Set.Icc 0 1 ∧ p * A + (1 - p) * B=m ∧ p * P A + (1 - p) * P B=E m) ∧
      (∀ m ∈ I, (E m=P m ↔ m≤A ∨ B≤m) ∧ E m - P m≤(2 - A) ^ 2 ∧ (E m - P m=(2 - A) ^ 2 ↔ m=2)) := by
  intro rate P r A B line E I
  have sq : r ^ 2=2 := Real.sq_sqrt (by norm_num); have rn : 0≤r := Real.sqrt_nonneg _
  have r1 : 1<r := by by_contra! h; nlinarith only [sq, mul_self_le_mul_self rn h]
  have r2 : r<2 := by
    by_contra! h; nlinarith only [sq, mul_self_le_mul_self (by norm_num : (0 : ℝ)≤2) h]
  have a2 : A<2 := by dsimp [A]; linarith
  have b2 : 2<B := by dsimp [B]; linarith
  have markets x (hx : x ∈ I) : rate x ∈ Set.Icc (0 : ℝ) 3 ∧
      max (1 - rate x) 0 + max (3 - rate x) 0=x := by
    dsimp only [rate, I] at *; simp only [max_def]; split_ifs <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [hx.1, hx.2]
  have shape x (hx : x ∈ I) : P x=if x≤2 then 3 * x - x ^ 2 else 2 * x - x ^ 2 / 2 := by
    change rate x * (max (1 - rate x) 0 + max (3 - rate x) 0)=_
    rw [(markets _ hx).2]; dsimp [rate]; split_ifs <;> ring
  have gap x (hx : x ∈ I) : line x - P x=if x≤2 then (x - A) ^ 2 else (x - B) ^ 2 / 2 := by
    rw [shape x hx]; dsimp [line, A, B]; split_ifs <;> nlinarith only [sq]
  have cap x (hx : x ∈ I) : P x≤line x ∧ (P x=line x ↔ x=A ∨ x=B) := by
    have v := gap x hx; split_ifs at v with h
    · refine ⟨by nlinarith only [v, sq_nonneg (x - A)], ?_, ?_⟩
      · intro eq; left; by_contra ne; nlinarith only [eq, v, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rintro (e|e) <;> first | rw [e] at v ⊢; nlinarith only [v] | linarith
    · refine ⟨by nlinarith only [v, sq_nonneg (x - B)], ?_, ?_⟩
      · intro eq; right; by_contra ne
        nlinarith only [eq, v, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rintro (e|e) <;> first | rw [e] at v ⊢; nlinarith only [v] | linarith
  have along m (hm : m ∈ I) : ∃ s : ℝ,∀ x ∈ I, P x≤E m + s * (x - m) := by
    rcases lt_or_ge m A with l|l
    · refine ⟨3 - 2 * m, ?_⟩; intro x hx
      have em : E m=P m := by dsimp only [E]; split_ifs <;> grind
      rw [em, shape m hm]; rw [ite_eq_left (l.trans a2).le]
      by_cases low : x≤2
      · rw [shape x hx, ite_eq_left low]; nlinarith only [sq_nonneg (x - m)]
      · have key := (cap x hx).1; dsimp [line, A] at key; dsimp [A] at l
        nlinarith only [key, mul_nonneg (sub_nonneg.mpr l.le)
          (show 0≤2 * x - m - (1 + r / 2) by linarith)]
    · rcases lt_or_ge B m with h | h
      · refine ⟨2 - m, ?_⟩; intro x hx; have em : E m=P m := by dsimp only [E]; split_ifs <;> grind
        rw [em, shape m hm, ite_eq_right (not_le_of_gt (b2.trans h))]
        by_cases low : x≤2
        · have key := (cap x hx).1; dsimp [line, A] at key; dsimp [B] at h
          nlinarith only [key, sq, mul_nonneg (sub_nonneg.mpr h.le)
            (show 0≤m + (1 + r) - 2 * x by linarith)]
        · rw [shape x hx, ite_eq_right low]; nlinarith only [sq_nonneg (x - m)]
      · refine ⟨1 - r, ?_⟩; intro x hx
        have em : E m=line m := by dsimp only [E]; split_ifs <;> grind
        rw [em]; have key := (cap x hx).1; dsimp [line] at key ⊢; nlinarith only [key]
  refine ⟨markets, ?_, ?_, ?_⟩
  · intro m hm J _ f w ok norm mean; classical
    have average (s z : ℝ) : (∑ i, w i * (z + s * (f i - m)))=z := by
      simp_rw [show ∀ i, w i * (z + s * (f i - m))=
          w i * z + s * (w i * f i) - w i * (s * m) by intro i; ring]
      rw [sum_sub_distrib, sum_add_distrib,← sum_mul,← mul_sum,← sum_mul, norm, mean]; ring
    obtain ⟨s, all⟩ := along m hm
    have dom := sum_le_sum (s := (univ : Finset J)) (fun i _ => mul_le_mul_of_nonneg_left
      (all _ (ok i).1) (ok i).2)
    rw [average] at dom; refine ⟨dom, ?_⟩; intro l h hit i wi
    have em : E m=line m := by dsimp only [E]; split_ifs <;> grind
    have total : (∑ j, w j * line (f j))=line m := by
      have id j : line (f j)=line m + (1 - r) * (f j - m) := by dsimp [line]; ring
      simp_rw [id]; exact average (1 - r) (line m)
    have nn j : 0≤w j * (line (f j) - P (f j)) :=
        mul_nonneg (ok j).2 (sub_nonneg.mpr (cap _ (ok j).1).1)
    have test := single_le_sum (fun j (_ : j ∈ (univ : Finset J)) => nn j) (mem_univ i)
    simp only [mul_sub, sum_sub_distrib, total, hit, em, sub_self] at test
    apply (cap _ (ok i).1).2.mp; by_contra ne
    nlinarith only [test, mul_pos wi (sub_pos.mpr (lt_of_le_of_ne (cap _ (ok i).1).1 ne))]
  · intro m hm p; have ab := a2.trans b2
    have prod : p * (B - A)=B - m := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
    have mean : p * A + (1 - p) * B=m := by linarith only [prod]
    have ai : A ∈ I := ⟨by dsimp [A]; linarith, by linarith⟩
    have bi : B ∈ I := ⟨by linarith, by dsimp [B]; linarith⟩
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr ab.le),
      (div_le_one (sub_pos.mpr ab)).2 (by linarith [hm.1])⟩, mean, ?_⟩
    rw [(cap _ ai).2.mpr (Or.inl rfl), (cap _ bi).2.mpr (Or.inr rfl)]
    have em : E m=line m := by dsimp only [E]; split_ifs <;> grind [hm.1, hm.2]
    rw [em]; dsimp [line]; nlinarith only [mean, congrArg (fun x : ℝ => r * x) mean]
  · intro m hm; have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr a2.ne')
    by_cases edge : m<A ∨ B<m
    · have eq : E m=P m := by dsimp only [E]; split_ifs; rfl
      rw [eq, sub_self]; grind
    · have mid : E m=line m := by dsimp only [E]; split_ifs; rfl
      rw [mid]; have id := gap m hm; have join : (2 - A) ^ 2=(2 - B) ^ 2 / 2 := by
        dsimp [A, B]; nlinarith only [sq]
      refine ⟨?_, ?_, ?_⟩
      · rw [eq_comm, (cap m hm).2]; grind
      · rw [id]; split_ifs with l
        · have ge : 0≤m - A := by grind
          nlinarith only [mul_self_le_mul_self ge (show m - A≤2 - A by linarith)]
        · rw [join]; have ge : 0≤B - m := by grind
          nlinarith only [mul_self_le_mul_self ge (show B - m≤B - 2 by linarith)]
      · constructor
        · intro eq; by_contra ne; rw [id] at eq; split_ifs at eq with l
          · have ge : 0≤m - A := by grind
            nlinarith only [eq, mul_self_lt_mul_self ge (show m - A<2 - A by grind)]
          · have ge : 0≤B - m := by grind
            nlinarith only [eq, join, mul_self_lt_mul_self ge (show B - m<B - 2 by grind)]
        · rintro rfl; rw [id]; norm_num

end MathlibExt.GameTheory.MeanEmploymentWageLottery

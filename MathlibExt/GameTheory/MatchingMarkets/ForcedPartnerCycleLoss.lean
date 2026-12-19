/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # What single forced partner quotes reveal about three-way assignments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForcedPartnerCycleLoss
open Finset

/-- **Extra cost of forcing one off-diagonal edge in a three-pair market.** Own
assignments cost zero. Index the three unordered pairs $\{i,i+1\}$ of matched pairs
cyclically, with real directed costs $x_i$ clockwise and $y_i$ counterclockwise. An assignment
using the forced edge must either complete its two-way swap or rotate all three
pairs in that direction. The quote is the smaller total extra cost. True selects
clockwise, false counterclockwise.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.1, p. 310, considers edges appearing
in optimal assignments. The forced-link observations are defined here. -/
def quote (x y : Fin 3 → ℝ) (i : Fin 3) (f : Bool) :=
  min (x i + y i) (if f then ∑ j, x j else ∑ j, y j)

-- Consequence (not stated in Lean): if $H < p + q$ the clockwise rotation cost ranges over a
-- nondegenerate interval, while if $p + q \le H$ both rotations cost exactly $H$.
/-- **Symmetric link quotes can fix swaps yet leave the costs of rotations unidentified.**
Let $0<p<H$ and $0<q<H$, and suppose the quotes agree in both directions on each
pair, with value $H$ on pair $0$, $p$ on pair $1$ and $q$ on pair $2$. Every real
table whose six quotes are these values has swap costs $H+\max(0,H-p-q),p,q$, and
its counterclockwise rotation cost is the sum of these swap costs minus its clockwise
rotation cost. The clockwise rotation costs of such tables form exactly the closed
interval from $H$ to $\max(H,p+q)$, and each value in it is attained by a table
with nonnegative entries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.1, p. 310, asks about partners in
optimal allocations. The inverse cost calculation and realizations are derived here. -/
theorem prices (H p q : ℝ) (lp : 0 < p) (lq : 0 < q) (hp : p < H) (hq : q < H) :
    let obs : Fin 3 → ℝ := ![H, p, q]; let extra := max 0 (H - p - q)
    let swaps : Fin 3 → ℝ := ![H + extra, p, q]; let T := H + extra + p + q
    let fits := fun (x y : Fin 3 → ℝ) => ∀ i d, quote x y i d = obs i
    (∀ x y, fits x y → (∀ i, x i + y i=swaps i) ∧ (∑ i, y i)=T - (∑ i, x i)) ∧
      {z | ∃ x y, fits x y ∧ (∑ i, x i) = z} = Set.Icc H (max H (p + q)) ∧
      {z | ∃ x y, (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧ fits x y ∧ (∑ i, x i) = z} =
        Set.Icc H (max H (p + q)) := by
  intro obs extra swaps T fits; have hp0 := lp.trans hp
  have recover (x y : Fin 3 → ℝ) (h : fits x y) : (∀ i, x i + y i=swaps i) ∧
      (∑ i, y i)=T - (∑ i, x i) ∧ H≤∑ i, x i ∧ (∑ i, x i)≤max H (p + q) := by
    let F := ∑ i, x i; let G := ∑ i, y i
    have a i : min (x i + y i) F=obs i := h i true
    have b i : min (x i + y i) G=obs i := h i false
    have sum : F + G=x 0 + y 0 + (x 1 + y 1) + (x 2 + y 2) := by
      dsimp [F, G]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
    have hf : H≤F := by change obs 0≤F; rw [← a 0]; exact min_le_right ..
    have hg : H≤G := by change obs 0≤G; rw [← b 0]; exact min_le_right ..
    have lo i (s : obs i<H) : x i + y i=obs i := by
      have e := a i; simp only [min_def] at e; split_ifs at e <;> linarith
    have t1 : x 1 + y 1=p := lo 1 hp; have t2 : x 2 + y 2=q := lo 2 hq
    have v := a 0; have w := b 0; change min _ F=H at v; change min _ G=H at w
    have zero : x 0 + y 0=H + extra ∧ F≤max H (p + q) := by
      dsimp only [extra]; by_cases eq : x 0 + y 0=H
      · rw [eq] at sum ⊢
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
      · have f : F=H := by simp only [min_def] at v; split_ifs at v <;> grind
        have g : G=H := by simp only [min_def] at w; split_ifs at w <;> grind
        have z := min_le_left (x 0 + y 0) F; rw [v] at z
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
    have every i : x i + y i=swaps i := by
      fin_cases i <;> first | exact zero.1 | exact t1 | exact t2
    exact ⟨every, by change G=T - F; dsimp [T]; linarith only [sum, t1, t2, zero.1], hf, zero.2⟩
  have realize (t : ℝ) (ht : t ∈ Set.Icc H (max H (p + q))) :
      ∃ x y, (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧ fits x y ∧ (∑ i, x i) = t := by
    obtain ⟨low, high⟩ := ht; have en : 0≤extra := le_max_left ..
    have tp : 0<T := by dsimp [T]; linarith
    have top : T - H=max H (p + q) := by dsimp [T, extra]; grind
    have back : H≤T - t := by linarith only [top, high]
    let x := fun i => t / T * swaps i; let y := fun i => swaps i - x i
    have ns i : 0≤swaps i := by fin_cases i <;> dsimp [swaps] <;> linarith
    have sum : (∑ i, swaps i)=T := by rw [Fin.sum_univ_three]; rfl
    have sx : (∑ i, x i)=t := by dsimp [x]; rw [← mul_sum, sum, div_mul_cancel₀ _ tp.ne']
    have sy : (∑ i, y i)=T - t := by dsimp only [y]; rw [sum_sub_distrib, sum, sx]
    have combined i : x i + y i=swaps i := by dsimp [y]; ring
    have lim : t / T≤1 := (div_le_one tp).2 (by linarith)
    refine ⟨x, y, fun i => ⟨mul_nonneg (div_nonneg (hp0.le.trans low) tp.le) (ns i), ?_⟩, ?_, sx⟩
    · dsimp [y, x]; nlinarith only [mul_le_mul_of_nonneg_right lim (ns i)]
    · intro i d; dsimp only [quote]; rw [combined, sx, sy]
      have z : extra=0 ∨ (t=H ∧ T - t=H) := by
        dsimp [T, extra] at *; grind
      cases d <;> fin_cases i <;> dsimp [swaps, obs] <;> rcases z with h|⟨h, g⟩ <;> grind
  refine ⟨fun x y h => ⟨(recover x y h).1, (recover x y h).2.1⟩, ?_, ?_⟩
  · ext t; constructor
    · rintro ⟨x, y, h, rfl⟩; exact (recover x y h).2.2
    · intro ht; obtain ⟨x, y, -, h, e⟩ := realize t ht; exact ⟨x, y, h, e⟩
  · ext t; constructor
    · rintro ⟨x, y, -, h, rfl⟩; exact (recover x y h).2.2
    · exact realize t

end MathlibExt.GameTheory.ForcedPartnerCycleLoss

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Designing paired audit lotteries with economies of scope -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedAuditFrontier

/-- **Feasibility of a two-account audit lottery.** Let $x,y$ be the probabilities of
inspecting just the first or just the second account, and $z$ that of inspecting both.
The remaining probability inspects neither. The two isolated violations must be detected
with probabilities at least $a,b$ respectively. A joint discrepancy leaves evidence in
either account, so its detection probability must be at least $g$. Detection ties meet
the target. No independence restriction is placed on the audits.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.1.4, p. 76, describes an inspection
decision. The joint and separate audit requirements are defined here. -/
def Meets (a b g x y z : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z ≤ 1 ∧
  a ≤ x + z ∧ b ≤ y + z ∧ g ≤ x + y + z

/-- **Three audit-budget regimes.** Suppose $0≤b≤a≤1$, $0≤g≤1$. A first-only audit
costs $c$, a second-only audit costs $d≥c>0$, and a combined audit costs $h$ with
$d<h<c+d$. Up to $g=a$, put the second audit inside the first and attain cost
$c(a-b)+hb$. Between $a$ and $a+b$, decrease the overlap while keeping both marginal
requirements tight. Beyond $a+b$, keep the second marginal at $b$ and add first-only
inspections. In one optimal lottery the overlap is $\min(b,\max(0,a+b-g))$ and the union
is $\max(a,g)$. The least expected cost is continuous and piecewise linear with slopes
zero, $c+d-h$, and $c$. If the separate audit costs tie the last regime need not have a
unique allocation of extra audits.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.1.4, p. 76, concerns inspecting or
not inspecting. The sharp budget and the joint-audit lottery are proved here. -/
theorem budget (a b g c d h : ℝ) (second : 0 ≤ b) (order : b ≤ a) (cap : a ≤ 1)
    (target : g ∈ Set.Icc 0 1) (cheap : 0 < c) (rank : c ≤ d) (both : d < h) (saving : h < c + d) :
    let z := min b (max 0 (a + b - g)); let x := max a g - b; let y := b - z
    let C := fun x y z : ℝ => c * x + d * y + h * z
    let L := c * (a - b) + h * b; let M := (h - d) * a + (h - c) * b + (c + d - h) * g
    let H := c * g + (d - c) * b
    Meets a b g x y z ∧ x + y + z=max a g ∧
      IsLeast {v | ∃ X Y Z, Meets a b g X Y Z ∧ C X Y Z=v} (C x y z) ∧
      C x y z=max L (max M H) ∧ C x y z=(if g ≤ a then L else if g ≤ a + b then M else H) ∧
      (g < a → ∀ X Y Z, Meets a b g X Y Z → C X Y Z=C x y z → Y=0 ∧ X + Z=a ∧ Y + Z=b) := by
  intro z x y C L M H
  have nn := second.trans order; have disc := sub_pos.mpr saving
  have hdc := sub_pos.mpr both; have hc : 0 < h - c := by linarith
  have union : x + y + z=max a g := by dsimp [x, y]; ring
  have feasible : Meets a b g x y z := by
    dsimp [Meets, x, y, z]; rcases le_or_gt g a with p|p
    · rw [max_eq_left p, max_eq_right (by linarith), min_eq_left (by linarith)]; grind
    · rw [max_eq_right p.le]; rcases le_or_gt g (a + b) with u|u
      · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; grind [target.2]
      · rw [max_eq_left (by linarith), min_eq_right second]; grind [target.2]
  have alt : C x y z=(if g ≤ a then L else if g ≤ a + b then M else H) := by
    dsimp [C, x, y, z, L, M, H]; split_ifs with p q
    · rw [max_eq_left p, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right second]; ring
  have bounds X Y Z (fit : Meets a b g X Y Z) : max L (max M H) ≤ C X Y Z := by
    obtain ⟨nx, ny, nz, _, fa, fb, fg⟩ := fit; apply max_le _ (max_le _ _)
    · dsimp [C, L]; nlinarith only [mul_nonneg cheap.le (sub_nonneg.mpr fa),
        mul_nonneg hc.le (sub_nonneg.mpr fb), mul_nonneg disc.le ny]
    · dsimp [C, M]; nlinarith only [mul_nonneg hdc.le (sub_nonneg.mpr fa),
        mul_nonneg hc.le (sub_nonneg.mpr fb), mul_nonneg disc.le (sub_nonneg.mpr fg)]
    · dsimp [C, H]; nlinarith only [mul_nonneg cheap.le (sub_nonneg.mpr fg),
        mul_nonneg (sub_nonneg.mpr rank) (sub_nonneg.mpr fb), mul_nonneg hdc.le nz]
  have formula : C x y z=max L (max M H) := by
    apply le_antisymm _ (bounds _ _ _ feasible); rw [alt]; split_ifs <;> grind
  refine ⟨feasible, union,⟨⟨x, y, z, feasible, rfl⟩, ?_⟩, formula, alt, ?_⟩
  · rintro _ ⟨X, Y, Z, ok, rfl⟩; exact formula ▸ bounds _ _ _ ok
  · intro low X Y Z ok eq; rw [alt, ite_eq_left low.le] at eq
    obtain ⟨_, ny, _, _, fa, fb, _⟩ := ok; dsimp [C, L] at eq
    have u := mul_nonneg cheap.le (sub_nonneg.mpr fa)
    have v := mul_nonneg hc.le (sub_nonneg.mpr fb)
    have w := mul_nonneg disc.le ny
    refine ⟨?_, ?_, ?_⟩
    · by_contra ne; nlinarith only [eq, u, v, mul_pos disc (lt_of_le_of_ne ny (Ne.symm ne))]
    · by_contra ne
      nlinarith only [eq, v, w, mul_pos cheap (sub_pos.mpr (lt_of_le_of_ne fa (Ne.symm ne)))]
    · by_contra ne
      nlinarith only [eq, u, w, mul_pos hc (sub_pos.mpr (lt_of_le_of_ne fb (Ne.symm ne)))]

end MathlibExt.GameTheory.PairedAuditFrontier

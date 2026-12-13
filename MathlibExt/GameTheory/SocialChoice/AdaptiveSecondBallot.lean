/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Selecting the second ballot after hearing the first -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AdaptiveSecondBallot

/-- **Expected number of hearings after choosing the order of two remaining voters.**
The panel must hear two matching votes to certify a majority. Hear $A$ first.
Write $x,y$ for the joint frequencies of a no by $A$ and a yes by $B,C$,
respectively. Write $u,v$ for a yes by $A$ and a no by $B,C$. After a no and
after a yes one may choose different second voters; true means choose $B$.
The final voter is heard exactly if the first two disagree. No independence
among votes is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
play. The public joint frequencies and the hearing rule are specified here. -/
def hearings (x y u v : ℝ) (afterNo afterYes : Bool) :=
  2 + (if afterNo then x else y) + (if afterYes then u else v)

/-- **Approval marginals and disagreement rates determine the entire adaptive saving.**
Let $p$ be the first voter's yes probability. The two alternative second voters'
stand-alone yes probabilities are $s=x+p-u$ and $t=y+p-v$. Let $D=x+u-y-v$ be
the difference in their unconditional disagreement probabilities with the first
voter. The best adaptive order saves exactly $\max(0,|s-t|-|D|)/2$ hearings over
the better fixed order. This is at most one half. Equality forces a fair first vote
and two opposite constant voters; conversely this configuration attains the bound.
In particular, equal marginal approval rates preclude any strict adaptive gain,
even when the first voter has different agreement rates with the two others.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the independent
choice convention. The comparison allows arbitrary vote dependence and is derived here. -/
theorem saving (p x y u v : ℝ) (hx : x ∈ Set.Icc 0 (1 - p)) (hy : y ∈ Set.Icc 0 (1 - p))
    (hu : u ∈ Set.Icc 0 p) (hv : v ∈ Set.Icc 0 p) :
    let H := hearings x y u v
    let F := min (H true true) (H false false)
    let K := H (decide (x≤y)) (decide (u≤v))
    let s := x + p - u; let t := y + p - v; let D := x + u - y - v
    (∀ l r, K≤H l r) ∧ F - K=max 0 (|s - t|-|D|) / 2 ∧
      (0<F - K ↔ |D| < |s - t|) ∧ F - K≤1 / 2 ∧
        (F - K=1 / 2 ↔ p=1 / 2 ∧ ((s=0 ∧ t=1) ∨ (s=1 ∧ t=0))) := by
  classical
  intro H F K s t D
  have x0 := hx.1; have x1 := hx.2; have y0 := hy.1; have y1 := hy.2
  have u0 := hu.1; have u1 := hu.2; have v0 := hv.1; have v1 := hv.2
  have k : K=2 + min x y + min u v := by
    dsimp [K, H, hearings]; simp only [min_def]; split_ifs <;> simp_all
  have f : F=2 + min (x + u) (y + v) := by
    dsimp [F, H, hearings]; simp only [min_def]; split_ifs <;> linarith
  have formula : F - K=max 0 (|s - t|-|D|) / 2 := by
    have av (z : ℝ) : |z|=if 0≤z then z else -z := by
      split_ifs with h
      · exact abs_of_nonneg h
      · exact abs_of_nonpos (le_of_not_ge h)
    rw [k, f]; dsimp [s, t, D]; simp only [av, min_def, max_def]; split_ifs <;> linarith
  have sn : s ∈ Set.Icc (0 : ℝ) 1 := by dsimp [s]; constructor <;> linarith
  have tn : t ∈ Set.Icc (0 : ℝ) 1 := by dsimp [t]; constructor <;> linarith
  have absB : |s - t|≤1 := abs_le.mpr ⟨by linarith [sn.1, tn.2], by linarith [sn.2, tn.1]⟩
  refine ⟨?_, formula, ?_, ?_, ?_⟩
  · intro l r; rw [k]; cases l <;> cases r <;> dsimp [H, hearings]
    all_goals linarith only [min_le_left x y, min_le_right x y, min_le_left u v, min_le_right u v]
  · rw [formula]; simp only [max_def]; split_ifs <;> constructor <;> intro h <;> linarith
  · rw [formula]; have b := abs_nonneg D; simp only [max_def]; split_ifs <;> linarith
  · rw [formula]; constructor
    · intro hit; have extreme : |s - t|=1 ∧ |D|=0 := by
        simp only [max_def] at hit; split_ifs at hit <;> constructor <;> linarith [abs_nonneg D]
      have same := abs_eq_zero.mp extreme.2; have e := extreme.1; dsimp [D] at same
      rcases le_total s t with l|r
      · rw [abs_of_nonpos (sub_nonpos.mpr l)] at e
        have a : s=0 := by linarith [sn.1, tn.2]
        have b : t=1 := by linarith [sn.1, tn.2]
        refine ⟨?_, Or.inl ⟨a, b⟩⟩; dsimp [s] at a; dsimp [t] at b; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr r)] at e
        have a : s=1 := by linarith [sn.2, tn.1]
        have b : t=0 := by linarith [sn.2, tn.1]
        refine ⟨?_, Or.inr ⟨a, b⟩⟩; dsimp [s] at a; dsimp [t] at b; linarith
    · rintro ⟨fair, h⟩; have equal : D=0 := by
        dsimp [D]; dsimp [s, t] at h; rcases h with ⟨a, b⟩|⟨a, b⟩ <;> linarith
      rw [equal, abs_zero, sub_zero]; rcases h with ⟨a, b⟩|⟨a, b⟩ <;> rw [a, b] <;> norm_num

end MathlibExt.GameTheory.AdaptiveSecondBallot

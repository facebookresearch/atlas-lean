/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Identifying two-bloc contest strength separately from agenda access -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ChallengerTurnoverAlias

/-- **Incumbency and turnover in two-bloc challenges.** A challenger is drawn from the
first bloc with probability $a$ independently of the incumbent. Whenever the contenders
are from opposite blocs the first bloc wins with probability $p$. A same-bloc contest
cannot change the incumbent bloc. Given current first-bloc incumbency mass $x$, the pair
records its next mass and the probability of a change of bloc in either direction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.2, p. 217, describes a runoff
contest. The repeated agenda and turnover readings are defined here. -/
def readings (a p x : ℝ) :=
  (x + (1 - x) * a * p - x * (1 - a) * (1 - p), (1 - x) * a * p + x * (1 - a) * (1 - p))

/-- **Stationary representation and turnover reveal an unordered pair.** Suppose both
agenda access $a$ and contest success $p$ lie strictly between zero and one. Set
$u=ap$, $v=(1-a)(1-p)$. The unique stationary first-bloc mass is $s=u/(u+v)$, and
stationary turnover is $t=2uv/(u+v)$. An interior parameter pair gives the same two
readings exactly when it equals $(a,p)$ or $(p,a)$. Thus the assignment is unique if
and only if $a=p$. Fixing challenger access experimentally at any known interior share
resolves the ambiguity: with access fixed, stationary representation is strictly
increasing in the bloc's contest success probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.2, p. 217, discusses voting in
a contest between finalists. The stationary inverse and controlled agenda test are proved here. -/
theorem identify (a p : ℝ) (agenda : a ∈ Set.Ioo 0 1) (success : p ∈ Set.Ioo 0 1) :
    let U := a * p; let V := (1 - a) * (1 - p); let S := U / (U + V); let T := 2 * U * V / (U + V)
    S ∈ Set.Ioo 0 1 ∧ (∀ x : ℝ, (readings a p x).1=x ↔ x=S) ∧ (readings a p S).2=T ∧
      (∀ b q : ℝ, b ∈ Set.Ioo 0 1 → q ∈ Set.Ioo 0 1 →
        (readings b q S=(S, T) ↔ (b=a ∧ q=p) ∨ (b=p ∧ q=a))) ∧
      ∀ k ∈ Set.Ioo (0 : ℝ) 1,
        StrictMonoOn (fun z => k * z / (k * z + (1 - k) * (1 - z))) (Set.Ioo 0 1) := by
  intro U V S T
  have up : 0 < U := mul_pos agenda.1 success.1
  have vp : 0 < V := mul_pos (sub_pos.mpr agenda.2) (sub_pos.mpr success.2)
  have pos := add_pos up vp
  have sp : 0 < S := div_pos up pos
  have sl : S < 1 := (div_lt_one pos).2 (by linarith)
  have fixed : (1 - S) * U=S * V := by dsimp [S]; field_simp [pos.ne']; ring
  have turn : S * V + S * V=T := by dsimp [T, S]; ring
  have fr b q x : (readings b q x).1=x + ((1 - x) * (b * q) - x * ((1 - b) * (1 - q))) := by
    dsimp [readings]; ring
  have tr b q x : (readings b q x).2=(1 - x) * (b * q) + x * ((1 - b) * (1 - q)) := by
    dsimp [readings]; ring
  refine ⟨⟨sp, sl⟩, ?_, by rw [tr, fixed]; exact turn, ?_, ?_⟩
  · intro x; rw [fr]; change x + ((1 - x) * U - x * V)=x ↔ x=U / (U + V)
    rw [eq_div_iff pos.ne']; constructor <;> intro eq <;> linarith only [eq]
  · intro b q _ _; constructor
    · intro eq; have e := congrArg Prod.fst eq; have t := congrArg Prod.snd eq
      rw [fr] at e; rw [tr] at t; dsimp only [Prod.fst, Prod.snd] at e t
      have entry : b * q=U := by
        apply mul_left_cancel₀ (sub_pos.mpr sl).ne' (a := 1 - S)
        linarith only [e, t, fixed, turn]
      have exitB : (1 - b) * (1 - q)=V := by
        apply mul_left_cancel₀ sp.ne' (a := S)
        linarith only [e, t, fixed, turn]
      change b * q=a * p at entry; change (1 - b) * (1 - q)=(1 - a) * (1 - p) at exitB
      have sum : b + q=a + p := by linarith only [exitB, entry]
      have product : (b - a) * (b - p)=0 := by linear_combination b * sum - entry
      rcases mul_eq_zero.mp product with left|right
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · have first : (readings a p S).1=S := by
        rw [fr]; change S + ((1 - S) * U - S * V)=S; rw [fixed]; ring
      have second : (readings a p S).2=T := by rw [tr, fixed]; exact turn
      rintro (⟨one, two⟩|⟨one, two⟩)
      · rw [one, two]; exact Prod.ext first second
      · rw [one, two]
        rw [show readings p a S=readings a p S by apply Prod.ext <;> dsimp [readings] <;> ring]
        exact Prod.ext first second
  · intro k hk z hz y hy less
    have den x (h : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < k * x + (1 - k) * (1 - x) :=
      add_pos (mul_pos hk.1 h.1) (mul_pos (sub_pos.mpr hk.2) (sub_pos.mpr h.2))
    apply (div_lt_div_iff₀ (den z hz) (den y hy)).2
    nlinarith only [mul_pos (mul_pos hk.1 (sub_pos.mpr hk.2)) (sub_pos.mpr less)]

end MathlibExt.GameTheory.ChallengerTurnoverAlias

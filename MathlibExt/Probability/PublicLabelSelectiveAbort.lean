/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Selective abort after a public label and a fair bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares joint
distributions to a uniform output independent of public information. This extremum is for
bit-dependent postselection with a fixed survival profile, not a universal extraction
construction.
-/

@[expose] public section
namespace MathlibExt.Probability.PublicLabelSelectiveAbort
open Finset
variable {Y : Type*} [Fintype Y]

/-- **Acceptance constraints at fixed public-label survival.** Given an initially fair
bit within each label, a selector retains the false and true bits with probabilities $a,b$.
Their average must equal the announced survival rate $s$. Selectors may randomize and
are allowed to use the bit itself when deciding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan studies output
uniformity with public information retained. The constraint set is a modeling choice of this
file: it models postselection, not a new source of independent randomness. -/
def fits (s a b : Y → ℝ) := ∀ y,0 ≤ a y ∧ a y ≤ 1 ∧ 0 ≤ b y ∧ b y ≤ 1 ∧ a y+b y=2*s y

/-- **Joint variation from a fair surviving bit.** Let the label have initial mass
$w_y$. The returned false and true joint masses before conditioning are $w_y a_y/2$ and
$w_y b_y/2$. Compare their conditional law with a fair bit independent of the actual
surviving label, not the initial label distribution. Here $Z$ is a free parameter; `worst`
instantiates it with $\sum_y w_y s_y$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3(7), p. 169; §6.2.1, Definition 6.16, p. 178. Definition 6.2
defines statistical difference as a maximum over events, and Lemma 6.3(7) gives it as half the
absolute sum used here. Here the reference label marginal is also changed by survival, and is
not replaced with its preselection law. -/
noncomputable def distance (w s a b : Y → ℝ) (Z : ℝ) := ∑ y,
  (|w y*a y/(2*Z)-w y*s y/(2*Z)|+|w y*b y/(2*Z)-w y*s y/(2*Z)|)/2

/-- **Sharp selective-abort frontier by label.** Given finitely many public labels,
nonnegative masses and per-label survival rates in the unit interval with positive total
survival, the worst conditional joint variation equals the surviving-mass-normalized sum
of $w_y\min(s_y,1-s_y)/2$. Equality holds exactly when every positive-mass row has an
acceptance endpoint: at least one of its two retention probabilities is zero or one.
There is one admissible selector attaining the bound in every row simultaneously. Labels
of zero mass are unconstrained in the equality test, but their selector must remain feasible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares an
output to uniform independent of public data. The bound, its equality characterization and the
attaining selector are derived here; they do not assert security under generic aborts. -/
theorem worst (w s : Y → ℝ) (nn : ∀ y, 0 ≤ w y) (rate : ∀ y, s y ∈ Set.Icc (0 : ℝ) 1)
    (pos : 0 < ∑ y, w y * s y) :
    let Z := ∑ y,w y*s y; let cap := (∑ y,w y*min (s y) (1-s y))/(2*Z)
    (∀ a b,fits s a b → distance w s a b Z ≤ cap ∧ (distance w s a b Z=cap ↔
      ∀ y,0 < w y → a y=0 ∨ b y=0 ∨ a y=1 ∨ b y=1)) ∧
      ∃ a b,fits s a b ∧ distance w s a b Z=cap := by
  classical
  intro Z cap
  have den : 0 < 2*Z := mul_pos (by norm_num) pos
  have calcRow a b (ok : fits s a b) : distance w s a b Z=(∑ y,w y*|a y-s y|)/(2*Z) := by
    dsimp [distance]; rw [sum_div]; apply sum_congr rfl; intro y _
    have e := (ok y).2.2.2.2
    have h : b y-s y= -(a y-s y) := by linarith
    simp only [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_nonneg (nn y),abs_of_pos den,h,abs_neg]
    ring
  have scalar a b (ok : fits s a b) y : |a y-s y| ≤ min (s y) (1-s y) ∧
      (|a y-s y|=min (s y) (1-s y) ↔ a y=0 ∨ b y=0 ∨ a y=1 ∨ b y=1) := by
    obtain ⟨a₀,a₁,b₀,b₁,total⟩ := ok y
    simp only [abs,max_def,min_def]; split_ifs <;> grind
  have result a b (ok : fits s a b) : distance w s a b Z ≤ cap ∧ (distance w s a b Z=cap ↔
      ∀ y,0 < w y → a y=0 ∨ b y=0 ∨ a y=1 ∨ b y=1) := by
    rw [calcRow a b ok]; dsimp [cap]; refine ⟨div_le_div_of_nonneg_right
      (sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (scalar a b ok y).1 (nn y))) den.le,?_⟩
    rw [div_left_inj₀ den.ne']; constructor
    · intro eq y positive
      have h := sum_eq_zero_iff_of_nonneg (s := univ)
        (fun j _ ↦ mul_nonneg (nn j) (sub_nonneg.mpr (scalar a b ok j).1))
      have z : (∑ j,w j*(min (s j) (1-s j)-|a j-s j|))=0 := by
        simp_rw [mul_sub,sum_sub_distrib,← eq,sub_self]
      have hz := (mul_eq_zero.mp (h.mp z y (mem_univ _))).resolve_left positive.ne'
      exact (scalar a b ok y).2.mp (sub_eq_zero.mp hz).symm
    · intro all; apply sum_congr rfl; intro y _; by_cases z : w y=0; · simp [z]
      rw [(scalar a b ok y).2.mpr (all _ (lt_of_le_of_ne (nn y) (Ne.symm z)))]
  refine ⟨result,?_⟩
  let a := fun y ↦ min 1 (2*s y); let b := fun y ↦ 2*s y-a y
  have valid : fits s a b := by
    intro y; obtain ⟨l,h⟩ := rate y; dsimp [a,b]; rw [min_def]
    split_ifs <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  refine ⟨a,b,valid,(result a b valid).2.mpr ?_⟩
  intro y _; dsimp [a,b]; rw [min_def]; split_ifs <;> simp

end MathlibExt.Probability.PublicLabelSelectiveAbort

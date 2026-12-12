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
# Adjacent-root bounds for integer score tails

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities, pp. 21–23; §3.5.4, variance method, pp. 68–69. Vadhan bounds sample
deviations using moment inequalities. The grid-adapted quadratic and the exact three-atom
attainment criterion are derived here, without an independence hypothesis.
-/

@[expose] public section
namespace MathlibExt.Probability.AdjacentRootIntegerTail
open Finset

/-- **Grid quadratic vanishing at adjacent ranks.** For integer inputs the two roots
$j$ and $j+1$ enclose no further rank. Thus even observations below the lower root contribute
nonnegative weight. This property would fail on a continuous interval between the roots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities, pp. 21–23; §3.5.4, variance method, pp. 68–69. Vadhan studies
deviations via moments. This polynomial uses integer spacing rather than a square centered at the
mean. -/
def quad (j x : ℕ) : ℝ := ((x:ℝ)-j)*((x:ℝ)-j-1)

/-- **Upper tail and sharp equality support.** On any finite nonnegative weighted law
of natural scores, take a threshold at least two above the lower root. The tail mass times
the polynomial at the threshold is bounded by the expectation of the quadratic, expressible
using only the first two moments and total mass. Equality holds exactly when every
positive-weight score is one of the two adjacent roots or the threshold. Normalization is
not required for the inequality; dividing by total mass gives the probability statement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities, pp. 21–23; §3.5.4, variance method, pp. 68–69. Vadhan derives tail
estimates for averages. This certificate uses arbitrary integer scores and no independence
assumption. -/
theorem tail {I : Type*} [Fintype I] (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (X : I → ℕ)
    (j t : ℕ) (gap : j + 2 ≤ t) :
    let lhs := (∑ i,if t ≤ X i then p i else 0)*quad j t
    let rhs := ∑ i,p i*quad j (X i)
    lhs ≤ rhs ∧ (lhs=rhs ↔ ∀ i,0 < p i → X i=j ∨ X i=j+1 ∨ X i=t) := by
  classical
  intro lhs rhs
  have scalar (x : ℕ) : (if t ≤ x then quad j t else 0) ≤ quad j x ∧
      ((if t ≤ x then quad j t else 0)=quad j x ↔ x=j ∨ x=j+1 ∨ x=t) := by
    have jt : (j:ℝ)+2 ≤ t := by exact_mod_cast gap
    by_cases h : t ≤ x
    · rw [ite_eq_left h]; by_cases eq : t=x
      · subst x; simp
      · have lt : (t:ℝ)<x := by exact_mod_cast lt_of_le_of_ne h eq
        have pos : (0:ℝ)<((x:ℝ)-t)*((x:ℝ)+t-2*j-1) := mul_pos (by linarith) (by linarith)
        have ltQ : quad j t<quad j x := by dsimp [quad]; nlinarith
        exact ⟨ltQ.le,⟨fun q ↦ (ltQ.ne q).elim,fun q ↦ by omega⟩⟩
    · rw [ite_eq_right h]; have ge : 0 ≤ quad j x := by
        by_cases b : x ≤ j
        · have b' : (x:ℝ) ≤ j := by exact_mod_cast b
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have b' : (j:ℝ)+1 ≤ x := by exact_mod_cast (by omega : j+1 ≤ x)
          exact mul_nonneg (by linarith) (by linarith)
      refine ⟨ge,⟨?_,?_⟩⟩
      · intro eq; rcases mul_eq_zero.mp eq.symm with a|a
        · left; exact_mod_cast sub_eq_zero.mp a
        · right; left; exact_mod_cast (show (x:ℝ)=j+1 by linarith)
      · rintro (rfl|rfl|rfl)
        · simp [quad]
        · simp [quad]
        · exact (h le_rfl).elim
  let d := fun i ↦ p i*(quad j (X i)-(if t ≤ X i then quad j t else 0))
  have non i : 0 ≤ d i := mul_nonneg (nn i) (sub_nonneg.mpr (scalar _).1)
  have id : rhs-lhs=∑ i,d i := by
    dsimp [rhs,lhs,d]; rw [sum_mul,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> ring
  have bound := sum_nonneg (s := univ) (fun i _ ↦ non i)
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro equal i pos; rw [equal,sub_self] at id
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ non i)).mp id.symm i (mem_univ _)
    exact (scalar _).2.mp (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne')).symm
  · intro supp; have z i : d i=0 := by
      by_cases zero : p i=0; · simp [d,zero]
      dsimp [d]; rw [(scalar _).2.mpr (supp _ (lt_of_le_of_ne (nn i) (Ne.symm zero)))]; ring
    simp_rw [z,sum_const_zero] at id; linarith

/-- **The unique three-atom candidate at prescribed moments.** Measure scores relative
to the lower root, so the support for equality is $0,1,v$ with $v\ge2$. Given its first
moment $m$ and the expectation $s$ of $Y(Y-1)$, the tail atom is forced to have mass
$s/(v(v-1))$. The other two masses are forced by the mean and total mass. Nonnegativity
of the three displayed candidates is necessary and sufficient for an attaining law there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities, pp. 21–23; §3.5.4, variance method, pp. 68–69. The source uses moment
bounds but does not assert this discrete attainment rule. This moment inversion refers to the
equality support above. -/
theorem atoms (v : ℕ) (hv : 2 ≤ v) (m s : ℝ) :
    let C := s/((v:ℝ)*(v-1)); let B := m-v*C; let A := 1-B-C
    (∀ a b c : ℝ,(a+b+c=1 ∧ b+v*c=m ∧ c*((v:ℝ)*(v-1))=s) ↔ a=A ∧ b=B ∧ c=C) ∧
      ((∃ a b c : ℝ,0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=1 ∧ b+v*c=m ∧ c*((v:ℝ)*(v-1))=s) ↔
        0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C) := by
  intro C B A; have pos : (2:ℝ) ≤ v := by exact_mod_cast hv
  have nz : (v:ℝ)*(v-1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have eq (a b c : ℝ) : (a+b+c=1 ∧ b+v*c=m ∧ c*((v:ℝ)*(v-1))=s) ↔ a=A ∧ b=B ∧ c=C := by
    constructor
    · rintro ⟨total,mean,sec⟩; have h : c=C := (eq_div_iff nz).mpr sec
      have b' : b=B := by dsimp [B]; rw [← h]; linarith
      exact ⟨by dsimp [A]; rw [← h,← b']; linarith,b',h⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨by dsimp [A]; ring,by dsimp [B]; ring,div_mul_cancel₀ s nz⟩
  refine ⟨eq,⟨?_,?_⟩⟩
  · rintro ⟨a,b,c,pa,pb,pc,h⟩; obtain ⟨rfl,rfl,rfl⟩ := (eq a b c).mp h; exact ⟨pa,pb,pc⟩
  · rintro ⟨pa,pb,pc⟩; exact ⟨A,B,C,pa,pb,pc,(eq A B C).mpr ⟨rfl,rfl,rfl⟩⟩

end MathlibExt.Probability.AdjacentRootIntegerTail

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Total-error slack for adjacent cyclic reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan averages bounded tests. Sampling neighboring pairs in a
fixed cycle gives a different error model with a separate global allowance.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OddWindowTotalErrorPrice
open Finset

/-- **Admissibility of a real error word on an odd cycle of adjacent-sum reports.**
There are $2m+1$ vertices, written alternately as even entries $u_j$ and odd
entries $v_j$, with a last even entry $u_m$. Bound each adjacent pair sum in
absolute value by $e$, including the closing edge. The total signed vertex
error is bounded in absolute value by $t$. Entries outside the named ranges
are irrelevant; no independence or stochastic noise assumption is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan uses a sampler to average values of a function. Here the
small local averages are read on every cyclic adjacent pair rather than at random sites. -/
def legal (m : ℕ) (e t : ℝ) (u v : ℕ → ℝ) : Prop :=
  (∀ j<m,|u j+v j|≤e ∧ |v j+u (j+1)|≤e) ∧ |u m+u 0|≤e ∧
    |u 0+∑ j∈range m,(v j+u (j+1))|≤t

/-- **A small total-error budget saves exactly the unspent part of a half-edge tolerance.**
For any odd length $2m+1$, nonnegative pair-sum tolerance $e$ and nonnegative
total-error allowance $t$, the greatest attainable absolute error at the
first vertex is $me+\min(t,e/2)$. This also covers a singleton cycle, whose
closing report counts its vertex twice. An extremizing word can have every
odd-starting pair at the negative tolerance and a common reading on all
remaining pairs. Thus the bound describes actual words rather than freely
chosen inconsistent local errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan motivates sampler accuracy by comparison with a global
mean. Local pair-report accuracy and a separate constraint on total error interact here. -/
theorem sharp (m : ℕ) (e t : ℝ) (nonneg : 0 ≤ e ∧ 0 ≤ t) :
    let bound := (m:ℝ)*e+min t (e/2)
    (∀ u v,legal m e t u v → |u 0|≤bound) ∧
      ∃ u v,legal m e t u v ∧ u 0=bound ∧ ∀ j<m,v j+u (j+1)= -e := by
  intro bound
  have telescope (u v : ℕ → ℝ) (n : ℕ) :
      (∑ j∈range n,(u j+v j))-(∑ j∈range n,(v j+u (j+1)))=u 0-u n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,sum_range_succ]; linear_combination ih
  have lim (u v : ℕ → ℝ) (ok : legal m e t u v) : u 0≤bound := by
    rcases ok with ⟨pairs,cap,budget⟩
    have lo := sum_le_sum (s:=range m) (fun j hj ↦ (abs_le.mp (pairs j (mem_range.mp hj)).2).1)
    have hi := sum_le_sum (s:=range m) (fun j hj ↦ (abs_le.mp (pairs j (mem_range.mp hj)).1).2)
    simp only [sum_const,card_range,nsmul_eq_mul] at lo hi
    dsimp [bound]; rw [add_min]; apply le_min
    · linarith only [(abs_le.mp budget).2,lo]
    · linarith only [telescope u v m,hi,lo,(abs_le.mp cap).2]
  constructor
  · intro u v ok; apply abs_le.mpr; refine ⟨?_,lim u v ok⟩
    have flip : legal m e t (fun j ↦ -u j) (fun j ↦ -v j) := by
      rcases ok with ⟨h,c,b⟩; dsimp [legal]
      simp only [←neg_add,sum_neg_distrib,abs_neg]; exact ⟨h,c,b⟩
    linarith only [lim _ _ flip]
  · let d := min t (e/2); let p := ((m:ℝ)*e+2*d)/(m+1)
    have dm : 0≤d := le_min nonneg.2 (by linarith [nonneg.1]); have du : d≤e/2 := min_le_right _ _
    have den : 0<(m:ℝ)+1 := by positivity
    have pe : p*((m:ℝ)+1)=(m:ℝ)*e+2*d := (div_mul_cancel₀ _ den.ne')
    have high : p≤e := (div_le_iff₀ den).mpr (by linarith only [du])
    have num := add_nonneg (mul_nonneg (Nat.cast_nonneg m) nonneg.1)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) dm)
    have low : 0≤p := div_nonneg num den.le
    let u := fun j : ℕ ↦ bound-j*(p+e); let v := fun j ↦ p-u j
    have uv j : u j+v j=p := by dsimp [v]; ring
    have vu j : v j+u (j+1)= -e := by dsimp [v,u]; push_cast; ring
    have close : u m+u 0=p := by dsimp [u,bound,d] at *; push_cast; linear_combination -pe
    have total : u 0+∑ j∈range m,(v j+u (j+1))=d := by
      simp only [vu,sum_const,card_range,nsmul_eq_mul]; dsimp [u,bound,d]; push_cast; ring
    refine ⟨u,v,⟨fun j _ ↦ ?_,?_,?_⟩,by simp [u],fun j _ ↦ vu j⟩
    · rw [uv,vu,abs_of_nonneg low,abs_neg,abs_of_nonneg nonneg.1]; exact ⟨high,le_rfl⟩
    · rw [close,abs_of_nonneg low]; exact high
    · rw [total,abs_of_nonneg dm]; exact min_le_left _ _

end MathlibExt.InformationTheory.OddWindowTotalErrorPrice

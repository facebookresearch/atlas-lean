/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Grid measurements of an affine variation curve

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan expresses statistical distance by absolute
discrepancies. The mesh information and an off-grid ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.VariationMeshBreakpointInventory
open Finset

/-- **Absolute deviation from an affine reference on a finite alphabet.** At
setting $t$, row $i$ has reference mass $a_i+t b_i$. The sum measures twice the statistical
distance when target and reference are probability laws. The algebra permits signed inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan uses the absolute discrepancies of finite laws.
The affine reference mesh is defined here. -/
noncomputable def dev {I : Type*} [Fintype I] (p a b : I → ℝ) (t : ℝ) :=
  ∑ i,|p i-(a i+t*b i)|

private theorem tent (z b : ℝ) : |z+b|-2*|z|+|z-b|=2*max 0 (|b|-|z|) := by
  simp only [abs_eq_max_neg,max_def]; split_ifs <;> linarith

/-- **Interior mesh curvature identifies triangularly weighted crossings, not exact knots.**
On the integer mesh $0,\ldots,n+1$, the centered second difference of the absolute-deviation
curve is twice a sum of nonnegative tents. A coordinate contributes only if its reference
crosses the target inside the adjacent two-step span. Together with both endpoint losses,
the interior tent sums describe exactly when two targets have identical mesh readings.
Even for normalized targets and a reference staying in the simplex, the loss between mesh
sites can differ. In the example this already happens halfway through the first step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan states the half-norm identity for variation. The
mesh characterization and off-grid ambiguity are proved here. -/
theorem recover {I : Type*} [Fintype I] (p q a b : I → ℝ) (n : ℕ) :
    let K := fun r (t : ℝ) ↦ ∑ i,max 0 (|b i|-|r i-(a i+t*b i)|)
    (∀ t : ℝ,dev p a b (t-1)-2*dev p a b t+dev p a b (t+1)=2*K p t) ∧
      ((∀ j : ℕ,j ≤ n+1 → dev p a b j=dev q a b j) ↔
        dev p a b 0=dev q a b 0 ∧ dev p a b (n+1)=dev q a b (n+1) ∧
        ∀ j : ℕ,j < n → K p (j+1)=K q (j+1)) ∧
      ∃ P Q A B : Fin 4 → ℝ,(∑ i,P i)=1 ∧ (∑ i,Q i)=1 ∧ (∀ i,0 ≤ P i ∧ 0 ≤ Q i) ∧
        (∀ t∈Set.Icc (0:ℝ) 2,(∑ i,(A i+t*B i))=1 ∧ ∀ i,0 ≤ A i+t*B i) ∧
        (∀ j : Fin 3,dev P A B j.val=dev Q A B j.val) ∧ dev P A B (1/2)≠dev Q A B (1/2) := by
  classical
  intro K
  have curvature r t : dev r a b (t-1)-2*dev r a b t+dev r a b (t+1)=2*K r t := by
    dsimp [dev,K]; rw [mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum]; apply sum_congr rfl
    intro i _; convert tent (r i-(a i+t*b i)) (b i) using 2 <;> ring_nf
  have grid r (j : ℕ) : dev r a b j-2*dev r a b (j+1)+dev r a b (j+2)=2*K r (j+1) := by
    simpa only [add_sub_cancel_right,add_assoc,one_add_one_eq_two] using curvature r ((j:ℝ)+1)
  refine ⟨curvature p,⟨?_,?_⟩,?_⟩
  · intro eq; have h (j : ℕ) (cap : j ≤ n+1) := eq j cap
    refine ⟨by simpa using h 0 (by omega),by simpa using h (n+1) (by omega),?_⟩
    intro j lt; have l := grid p j; have r := grid q j
    have s := h (j+1) (by omega); have u := h (j+2) (by omega); push_cast at s u
    linarith only [l,r,h j (by omega),s,u]
  · rintro ⟨start,stop,inner⟩; let f := fun j : ℕ ↦ dev p a b j-dev q a b j
    have z0 : f 0=0 := by simpa [f] using sub_eq_zero.mpr start
    have step j (lt : j < n) : f (j+2)-f (j+1)=f (j+1)-f j := by
      have hp := grid p j; have hq := grid q j; rw [inner _ lt] at hp
      dsimp [f]; push_cast; linarith only [hp,hq]
    have slope j (cap : j ≤ n) : f (j+1)-f j=f 1 := by
      induction j with
      | zero => simp [z0]
      | succ j ih => exact (step j (by omega)).trans (ih (by omega))
    have line j (cap : j ≤ n+1) : f j=j*f 1 := by
      induction j with
      | zero => simp [z0]
      | succ j ih => have h := slope j (by omega); rw [ih (by omega)] at h; push_cast; linarith
    have last : f (n+1)=0 := by dsimp [f]; push_cast; exact sub_eq_zero.mpr stop
    have endpt := line (n+1) le_rfl; rw [last] at endpt
    have flat := (mul_eq_zero.mp endpt.symm).resolve_left (by positivity)
    intro j cap; apply sub_eq_zero.mp; change f j=0; rw [line j cap,flat,mul_zero]
  · let A : Fin 4 → ℝ := ![0,1/2,0,1/2]; let B : Fin 4 → ℝ := ![1/4,-1/4,1/4,-1/4]
    let P : Fin 4 → ℝ := ![1/16,7/16,3/16,5/16]; let Q : Fin 4 → ℝ := ![1/8,3/8,1/8,3/8]
    refine ⟨P,Q,A,B,?_,?_,?_,?_,?_,?_⟩
    · norm_num [P,Fin.sum_univ_four]
    · norm_num [Q,Fin.sum_univ_four]
    · intro i; fin_cases i <;> norm_num [P,Q]
    · rintro t ⟨lo,hi⟩; constructor
      · simp [A,B,Fin.sum_univ_four]; ring
      · intro i; fin_cases i <;> norm_num [A,B] <;> linarith
    · intro j; fin_cases j <;> norm_num [P,Q,A,B,dev,Fin.sum_univ_four]
    · norm_num [P,Q,A,B,dev,Fin.sum_univ_four]

end MathlibExt.Probability.VariationMeshBreakpointInventory

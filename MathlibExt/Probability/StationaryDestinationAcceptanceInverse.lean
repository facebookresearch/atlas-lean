/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationary inversion of destination-selective observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite-state walks and transitions, pp. 35–37. Vadhan describes transition matrices of
finite walks. The destination censoring and the stationary identification result are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.StationaryDestinationAcceptanceInverse
open Finset

/-- **Undo destination censoring using inverse acceptance weights.** Conditional
on its start, an accepted move has table $T$. Multiplying each destination by its candidate
inverse acceptance weight and renormalizing the row produces the proposed original kernel.
The reciprocal row normalizer is the corresponding unconditional chance of acceptance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite-state walks and transitions, pp. 35–37. Vadhan describes transition matrices. This
inverse reweighting of accepted moves is defined here. -/
noncomputable def undo {I : Type*} [Fintype I] (T : I → I → ℝ) (a : I → ℝ) (i j : I) :=
  T i j*a j/(∑ k,T i k*a k)

/-- **A known stationary law fixes the hidden walk and all relative acceptance rates.**
On a finite nonempty state space, suppose all entries of the reported conditional table and
all supplied stationary masses are strictly positive. If two positive inverse acceptance
vectors yield the supplied stationary masses, they differ only by a positive scalar and
they give the same original transition table. A retention reading at one start removes the
scalar. Conversely an arbitrary positive common rescaling cannot change the recovered walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite-state walks and transitions, pp. 35–37. Vadhan uses finite walk transitions and
stationary mass. The uniqueness under destination-selective reporting and its one-rate
calibration are proved here. -/
theorem recover {I : Type*} [Fintype I] [Nonempty I] (T : I → I → ℝ) (w a b : I → ℝ)
    (tt : ∀ i j, 0 < T i j) (pw : ∀ i, 0 < w i) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    let Z := fun (x : I → ℝ) i ↦ ∑ j,T i j*x j
    let bal := fun x ↦ ∀ j,(∑ i,w i*undo T x i j)=w j
    (bal a → bal b → ∃ t : ℝ,0 < t ∧ (∀ j,a j=t*b j) ∧ undo T a=undo T b ∧
      (∀ i,1/Z a i=1/Z b i → a=b)) ∧
      ∀ t : ℝ,0 < t → undo T (fun j ↦ t*b j)=undo T b := by
  classical
  intro Z bal
  have pos x (p : ∀ i,0 < x i) i : 0 < Z x i :=
    sum_pos (fun j _ ↦ mul_pos (tt i j) (p j)) univ_nonempty
  have scale (t : ℝ) i : Z (fun j ↦ t*b j) i=t*Z b i := by
    dsimp [Z]; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  have same t (pt : 0 < t) : undo T (fun j ↦ t*b j)=undo T b := by
    funext i j; change T i j*(t*b j)/Z _ i=T i j*b j/Z b i; rw [scale]; field_simp
  refine ⟨?_,same⟩; intro A B
  let r := fun j ↦ a j/b j
  obtain ⟨k,_,eq⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty r
  let t := r k; have pt : 0 < t := div_pos (pa k) (pb k)
  have up j : a j ≤ t*b j := (div_le_iff₀ (pb j)).mp (by
    change r j ≤ r k; rw [← eq]; exact le_sup' r (mem_univ j))
  have atK : a k=t*b k := by dsimp [t,r]; field_simp [(pb k).ne']
  have bound i : Z a i ≤ t*Z b i := by
    rw [← scale]; exact sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (up j) (tt i j).le)
  have col i : undo T b i k ≤ undo T a i k := by
    change T i k*b k/Z b i ≤ T i k*a k/Z a i
    rw [div_le_div_iff₀ (pos b pb i) (pos a pa i),atK]
    nlinarith only [mul_le_mul_of_nonneg_left (bound i) (mul_pos (tt i k) (pb k)).le]
  have h := (sum_eq_sum_iff_of_le (s := univ)
    (fun i _ ↦ mul_le_mul_of_nonneg_left (col i) (pw i).le)).mp ((B k).trans (A k).symm)
  have hit := mul_left_cancel₀ (pw k).ne' (h k (mem_univ k))
  change T k k*b k/Z b k=T k k*a k/Z a k at hit
  rw [div_eq_div_iff (pos b pb k).ne' (pos a pa k).ne',atK] at hit
  have row : Z a k=t*Z b k := by
    apply mul_left_cancel₀ (mul_pos (tt k k) (pb k)).ne'; linear_combination hit
  rw [← scale] at row
  have all := (sum_eq_sum_iff_of_le (s := univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (up j) (tt k j).le)).mp row
  have ratio j := mul_left_cancel₀ (tt k j).ne' (all j (mem_univ j))
  have rep := funext ratio; refine ⟨t,pt,ratio,rep ▸ same _ pt,?_⟩
  intro i obs; have z : Z a i=Z b i := by simpa only [one_div,inv_inj] using obs
  rw [rep,scale] at z; have one : t=1 := by apply mul_right_cancel₀ (pos b pb i).ne'; simpa using z
  simpa [one] using rep

end MathlibExt.Probability.StationaryDestinationAcceptanceInverse

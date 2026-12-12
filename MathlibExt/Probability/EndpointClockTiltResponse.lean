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
# Discount response of an endpoint clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random-walk transition probabilities, pp. 35–36. Vadhan describes finite walks
through their transitions. The endpoint-conditioned clock response is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.EndpointClockTiltResponse
open Finset
variable {I : Type*} [Fintype I]

/-- **Mean duration at a reweighted endpoint.** Give each of finitely many terminal
histories a nonnegative mass and a natural duration. Histories outside the endpoint of
interest have mass zero. The conditional mean at clock factor $t$ weights each retained
history by $t$ to the power of its duration. It is used only at positive total mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random-walk transition probabilities, pp. 35–36. Vadhan defines finite walks by
their transitions. This finite-history clock statistic is defined here. -/
noncomputable def duration (p : I → ℝ) (n : I → ℕ) (t : ℝ) :=
  (∑ i,p i*t^(n i)*n i)/(∑ i,p i*t^(n i))

/-- **Increasing the clock tilt favors slower histories.** For finitely many endpoint
histories of nonnegative mass, fix a positive initial factor and multiply it by $r>1$.
The difference of the conditional mean durations, times twice the two normalizers,
equals a nonnegative sum indexed by pairs of histories. If the endpoint has positive
mass, equality of the two means is equivalent to all supported durations being equal.
If the endpoint is absent, both unnormalized totals vanish and no conditioning is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random-walk transition probabilities, pp. 35–36. Vadhan uses finite transition
probabilities. The duration-response identity and its strictness criterion are proved here. -/
theorem response (p : I → ℝ) (n : I → ℕ) (nn : ∀ i, 0 ≤ p i) (t r : ℝ)
    (pt : 0 < t) (pr : 1 < r) :
    let w := fun i ↦ p i*t^(n i); let k := fun i ↦ r^(n i)
    let A := ∑ i,w i; let B := ∑ i,w i*k i
    let gap := fun i j ↦ w i*w j*((n i:ℝ)-n j)*(k i-k j)
    (A=0 ↔ ∀ i,p i=0) ∧ (A=0 → B=0) ∧ (0<A →
      2*A*B*(duration p n (t*r)-duration p n t)=∑ i,∑ j,gap i j ∧
      duration p n t ≤ duration p n (t*r) ∧ (duration p n t=duration p n (t*r) ↔
        ∀ i j,0<p i → 0<p j → n i=n j)) := by
  intro w k A B gap
  have rp : 0<r := by linarith
  have wn i : 0 ≤ w i := mul_nonneg (nn i) (pow_nonneg pt.le _)
  have wp i : 0<w i ↔ 0<p i := mul_pos_iff_of_pos_right (pow_pos pt _)
  have zero : A=0 ↔ ∀ i,p i=0 := by
    constructor
    · intro h i; have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ wn j)).mp h i (mem_univ _)
      exact (mul_eq_zero.mp z).resolve_right (pow_pos pt _).ne'
    · intro z; dsimp [A,w]; simp [z]
  refine ⟨zero,fun h ↦ by dsimp [B,w]; simp [zero.mp h],?_⟩; intro pos
  have wit : ∃ i,0<p i := by
    by_contra! no; exact pos.ne' (zero.mpr fun i ↦ le_antisymm (no i) (nn i))
  obtain ⟨u,hu⟩ := wit
  have bp : 0<B := sum_pos' (fun i _ ↦ mul_nonneg (wn i) (pow_nonneg rp.le _))
    ⟨u,mem_univ _,mul_pos ((wp u).mpr hu) (pow_pos rp _)⟩
  let mass := fun (f : I → ℝ) ↦ ∑ i,w i*f i
  have sep (f h : I → ℝ) : (∑ i,∑ j,(w i*f i)*(w j*h j))=mass f*mass h := by
    dsimp [mass]; simp_rw [← mul_sum,← sum_mul]
  have pair i j : gap i j=(w i*((n i:ℝ)*k i))*(w j*1)-(w i*n i)*(w j*k j)-
      (w i*k i)*(w j*n j)+(w i*1)*(w j*((n j:ℝ)*k j)) := by dsimp [gap]; ring
  have ident : 2*A*B*(duration p n (t*r)-duration p n t)=∑ i,∑ j,gap i j := by
    simp_rw [pair,sum_add_distrib,sum_sub_distrib,sep]
    have one : mass (fun _ ↦ 1)=A := by simp [mass,A]
    rw [one]; have s i : p i*(t*r)^(n i)=w i*k i := by simp [w,k,mul_pow,mul_assoc]
    have wgt i : w i*k i*n i=w i*((n i:ℝ)*k i) := by ring
    dsimp only [duration]; simp_rw [s,wgt]; change 2*A*B*(mass _/B-mass _/A)=_
    change _=mass _*A-mass _*B-B*mass _+A*mass _; field_simp; ring
  have mono i j (h : n i<n j) : 0 < ((n i:ℝ)-n j)*(k i-k j) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast h)) (sub_neg.mpr (pow_lt_pow_right₀ pr h))
  have non i j : 0 ≤ gap i j := by
    dsimp only [gap]; rw [mul_assoc]; apply mul_nonneg (mul_nonneg (wn i) (wn j))
    rcases lt_trichotomy (n i) (n j) with h|h|h
    · exact (mono i j h).le
    · simp [h]
    · nlinarith [mono j i h]
  have row i : 0 ≤ ∑ j,gap i j := sum_nonneg fun j _ ↦ non i j
  have all : 0 ≤ ∑ i,∑ j,gap i j := sum_nonneg fun i _ ↦ row i
  have ab : 0<2*A*B := by positivity
  refine ⟨ident,by have g := nonneg_of_mul_nonneg_right (ident.symm ▸ all) ab; linarith,⟨?_,?_⟩⟩
  · intro eq i j pi pj; rw [← eq,sub_self,mul_zero] at ident
    have a := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ row i)).mp ident.symm i (mem_univ _)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non i j)).mp a j (mem_univ _)
    have prod : ((n i:ℝ)-n j)*(k i-k j)=0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (mul_pos ((wp i).mpr pi) ((wp j).mpr pj)).ne'
      simpa only [← mul_assoc] using z
    rcases lt_trichotomy (n i) (n j) with h|h|h
    · exact ((mono i j h).ne' prod).elim
    · exact h
    · nlinarith [mono j i h]
  · intro eq; have z i j : gap i j=0 := by
      by_cases a : p i=0; · simp [gap,w,a]
      by_cases b : p j=0; · simp [gap,w,b]
      simp [gap,eq i j (lt_of_le_of_ne (nn i) (Ne.symm a)) (lt_of_le_of_ne (nn j) (Ne.symm b))]
    simp_rw [z,sum_const_zero] at ident; linarith [(mul_eq_zero.mp ident).resolve_left ab.ne']

end MathlibExt.Probability.EndpointClockTiltResponse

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
# Common output mass under products and postprocessing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §6.1.1, statistical difference, p. 169. Vadhan
represents finite transitions and compares output laws. The universal refresh component, its
product law and equality under pooling are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonRefreshProductMass
open Finset

/-- **Common refresh mass at one symbol.** For a finite nonempty family of output
rows, take the smallest entry in the specified output column. In stochastic tables a
refresh component is the same subprobability vector subtracted from every row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §6.1.1, statistical difference, p. 169. Vadhan models
transitions by finite rows. The maximum shared component is the observable studied here. -/
noncomputable def shared {I Y : Type*} [Fintype I] [Nonempty I] (P : I → Y → ℝ) (y : Y) :=
  univ.inf' univ_nonempty (fun i ↦ P i y)

private theorem lower {I Y : Type*} [Fintype I] [Nonempty I] (P : I → Y → ℝ) i y :
    shared P y ≤ P i y := inf'_le _ (mem_univ i)

private theorem attains {I Y : Type*} [Fintype I] [Nonempty I] (P : I → Y → ℝ) y :
    ∃ i, P i y = shared P y := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (fun i ↦ P i y) univ_nonempty
  exact ⟨i,le_antisymm (le_inf' _ _ fun j _ ↦ h j (mem_univ j)) (lower _ _ _)⟩

private theorem equal {X : Type _} [Fintype X] (f g : X → ℝ) (le : ∀ x, f x ≤ g x) :
    (∑ x,f x)=(∑ x,g x) ↔ ∀ x,f x=g x := by
  constructor
  · intro h x; apply (le x).eq_of_not_lt; intro lt
    exact (sum_lt_sum (fun j _ ↦ le j) ⟨x,mem_univ _,lt⟩).ne h
  · intro h; simp_rw [h]

/-- **Products and pooling of the greatest common refresh component.** Assume two
nonnegative finite tables with nonempty input types. The first column-minimum vector
has greatest total mass among all common subdistributions, uniquely. For independent
product rows the two common masses multiply. Sending the first table through a stochastic
postprocessing kernel cannot lower this mass; equality holds exactly when, for each new
output, a single original row simultaneously attains every minimum feeding it with
positive weight. The algebra does not require the two input tables to be normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §6.1.1, statistical difference, p. 169. Vadhan studies
finite walk rows and statistical distance. The shared refresh extremum, product formula and
pooling equality are proved here. -/
theorem laws {I J Y V Z : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype Y] [Fintype V] [Fintype Z] (P : I → Y → ℝ) (Q : J → V → ℝ)
    (hp : ∀ i y, 0 ≤ P i y) (hq : ∀ j v, 0 ≤ Q j v) (K : Y → Z → ℝ)
    (hk : ∀ y z, 0 ≤ K y z) (rows : ∀ y, (∑ z, K y z) = 1) :
    let R := fun (ij : I × J) (yv : Y × V) ↦ P ij.1 yv.1*Q ij.2 yv.2
    let T := fun i z ↦ ∑ y,P i y*K y z
    (∀ b : Y → ℝ,(∀ i y,b y≤P i y) → (∑ y,b y)≤∑ y,shared P y) ∧
      (∀ b : Y → ℝ,(∀ i y,b y≤P i y) → ((∑ y,b y)=(∑ y,shared P y) ↔ b=shared P)) ∧
      (∑ yv,shared R yv)=(∑ y,shared P y)*(∑ v,shared Q v) ∧
      (∑ y,shared P y)≤(∑ z,shared T z) ∧ ((∑ y,shared P y)=(∑ z,shared T z) ↔
        ∀ z,∃ i,∀ y,0<K y z → P i y=shared P y) := by
  classical
  intro R T
  have greatest (b : Y → ℝ) (h : ∀ i y,b y≤P i y) y : b y≤shared P y := by
    obtain ⟨i,eq⟩ := attains P y; rw [← eq]; exact h i y
  have product (yv : Y × V) : shared R yv=shared P yv.1*shared Q yv.2 := by
    obtain ⟨i,ei⟩ := attains P yv.1; obtain ⟨j,ej⟩ := attains Q yv.2
    apply le_antisymm; · simpa only [R,ei,ej] using lower R (i,j) yv
    apply le_inf'; intro a _; exact mul_le_mul (lower P a.1 _) (lower Q a.2 _)
      (ej ▸ hq j _) (hp a.1 _)
  let B := fun z ↦ ∑ y,shared P y*K y z
  have low z : B z≤shared T z := by
    apply le_inf'; intro i _
    exact sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_right (lower P i y) (hk y z))
  have mass : (∑ z,B z)=∑ y,shared P y := by
    dsimp [B]; rw [sum_comm]; simp_rw [← mul_sum,rows,mul_one]
  refine ⟨fun b h ↦ sum_le_sum (fun y _ ↦ greatest b h y),?_,?_,?_,?_⟩
  · intro b h; rw [equal _ _ (greatest b h),funext_iff]
  · simp_rw [product]; rw [Fintype.sum_prod_type,sum_mul_sum]
  · rw [← mass]; exact sum_le_sum (fun z _ ↦ low z)
  · rw [← mass,equal B _ low]; constructor
    · intro h z; obtain ⟨i,ei⟩ := attains T z; refine ⟨i,?_⟩
      have eq := (equal (fun y ↦ shared P y*K y z) (fun y ↦ P i y*K y z)
        (fun y ↦ mul_le_mul_of_nonneg_right (lower P i y) (hk y z))).mp ((h z).trans ei.symm)
      intro y pos; exact (mul_left_inj' pos.ne').mp (eq y).symm
    · intro h z; obtain ⟨i,ei⟩ := h z; apply (low z).antisymm; apply (lower T i z).trans
      apply sum_le_sum; intro y _; by_cases pos : 0<K y z
      · rw [ei y pos]
      · simp [le_antisymm (le_of_not_gt pos) (hk y z)]

end MathlibExt.Probability.CommonRefreshProductMass

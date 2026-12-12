/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Common components of stochastic kernels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. Vadhan gives a
regular-graph spectral contraction and a matrix decomposition whose residual need not be
stochastic. The nonnegative common component and finite composition inequalities are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonRefreshWalkRates
open Finset
variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]

/-- **Stochastic table.** Each row is a nonnegative probability vector on its finite output
space. The starting law need not be stationary or uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The source uses row
transition probabilities. This notation allows different finite input and output spaces. -/
def Rows {A B : Type*} [Fintype B] (P : A → B → ℝ) := (∀ a b, 0 ≤ P a b) ∧ ∀ a, ∑ b, P a b = 1

/-- **Common mass by destination.** For each destination take the least entry across the
nonempty finite source space. Summing these numbers gives the amount available for a common
refresh without making any residual entry negative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The spectral
decomposition in the book may have negative residual entries; the column minimum is a different
construction here. -/
noncomputable def floorRow (P : X → Y → ℝ) (y : Y) := univ.inf' univ_nonempty (P · y)

omit [Nonempty Y] in
/-- **Maximal shared subprobability.** For a finite stochastic table with a nonempty starting
space, the sum of the column minima is the largest total mass of a nonnegative vector that
fits under every row. That mass lies between zero and one and is attained by the minima.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The exact positive
component shared by every row is derived here, not the spectral quantity in Lemma 2.51. -/
theorem maximum (P : X → Y → ℝ) (h : Rows P) :
    let a := ∑ y, floorRow P y
    0 ≤ a ∧ a ≤ 1 ∧ IsGreatest {t | ∃ v : Y → ℝ, (∀ y, 0 ≤ v y) ∧
      (∀ x y, v y ≤ P x y) ∧ t = ∑ y, v y} a := by
  have lo y : 0 ≤ floorRow P y := le_inf' _ _ fun x _ ↦ h.1 x y
  have hi x y : floorRow P y ≤ P x y := inf'_le _ (mem_univ _)
  intro a; refine ⟨sum_nonneg fun y _ ↦ lo y,?_,⟨floorRow P,lo,hi,rfl⟩,?_⟩
  · exact (sum_le_sum fun y _ ↦ hi (Classical.arbitrary X) y).trans_eq (h.2 _)
  · rintro _ ⟨v,_,hv,rfl⟩; exact sum_le_sum fun y _ ↦ le_inf' _ _ fun x _ ↦ hv x y

/-- **Mass left after removing the common part.** For a stochastic table, subtract the sum
of its column minima from one. This coefficient can be positive even if every two rows share
substantial mass: the same common component must work for all rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The coefficient here
is a common-refresh failure mass, not the graph's spectral contraction factor. -/
noncomputable def failure (P : X → Y → ℝ) := 1 - ∑ y, floorRow P y

/-- **Compose two transition tables.** Sum over a finite intermediate space. The convention
is to use the left table first and the right table second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The book describes
row-matrix evolution. This rectangular composition is used in the common-mass argument. -/
noncomputable def step (P : X → Y → ℝ) (Q : Y → Z → ℝ) (x : X) (z : Z) := ∑ y, P x y * Q y z

/-- **Independent opportunities for a common refresh.** For stochastic tables on nonempty
finite input and intermediate spaces, the unshared mass of their composition is at most the
product of their unshared masses. The bound concerns all starting rows simultaneously; no
reversibility or stationary law is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. Lemma 2.51 iterates
an L² contraction for regular graphs. This nonnegative common-component composition bound is
proved here. -/
theorem compose (P : X → Y → ℝ) (Q : Y → Z → ℝ) (hp : Rows P) (hq : Rows Q) :
    Rows (step P Q) ∧ failure (step P Q) ≤ failure P * failure Q := by
  have row x : ∑ z, step P Q x z = 1 := by
    unfold step; rw [sum_comm]; simp_rw [← mul_sum,hq.2,mul_one]; exact hp.2 x
  have pos x z : 0 ≤ step P Q x z := sum_nonneg fun y _ ↦ mul_nonneg (hp.1 ..) (hq.1 ..)
  refine ⟨⟨pos,row⟩,?_⟩
  let v := fun z ↦ (∑ y, floorRow P y * Q y z) + failure P * floorRow Q z
  have fit x z : v z ≤ step P Q x z := by
    have r : failure P = ∑ y, (P x y - floorRow P y) := by rw [sum_sub_distrib,hp.2,failure]
    dsimp [v,step]; rw [r,sum_mul,← sum_add_distrib]; apply sum_le_sum; intro y _
    have a : floorRow P y ≤ P x y := inf'_le _ (mem_univ x)
    have b : floorRow Q z ≤ Q y z := inf'_le _ (mem_univ y)
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have hv : ∑ z, v z ≤ ∑ z, floorRow (step P Q) z :=
    sum_le_sum fun z _ ↦ le_inf' _ _ fun x _ ↦ fit x z
  dsimp [v] at hv; rw [sum_add_distrib,sum_comm,← mul_sum] at hv
  simp_rw [← mul_sum,hq.2,mul_one] at hv; unfold failure at *; linarith

/-- **A homogeneous bound at every positive horizon.** For a finite nonempty state type,
apply a stochastic kernel once and then $n$ more times. Its common-refresh failure mass is
at most the one-step failure mass to power $n+1$. The estimate does not imply that a refresh
must occur when all rows have no global overlap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. The source gives
geometric decay in a spectral norm. The iterated shared-subprobability bound is proved here. -/
theorem iterate (P : X → X → ℝ) (hp : Rows P) (n : ℕ) :
    let W := (fun Q ↦ step Q P)^[n] P
    Rows W ∧ failure W ≤ (failure P)^(n+1) := by
  induction n with
  | zero => simpa using And.intro hp (le_refl (failure P))
  | succ n ih =>
    rw [Function.iterate_succ_apply']; obtain ⟨h,g⟩ := ih
    obtain ⟨r,b⟩ := compose _ _ h hp; refine ⟨r,?_⟩
    exact b.trans ((mul_le_mul_of_nonneg_right g (sub_nonneg.mpr (maximum P hp).2.1)).trans_eq
      (pow_succ ..).symm)

end MathlibExt.Probability.CommonRefreshWalkRates

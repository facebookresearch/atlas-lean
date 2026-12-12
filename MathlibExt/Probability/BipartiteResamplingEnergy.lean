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
# Energy of a bipartite resampling walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §4.1.2, spectral expansion, pp. 84–85. Vadhan describes
the spectral action of walk matrices. Here a supplied finite joint law defines both conditional
moves; their nonnegative quadratic form and the equality criteria are derived separately.
-/

@[expose] public section
namespace MathlibExt.Probability.BipartiteResamplingEnergy
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Conditional mean at a column.** A nonnegative finite table supplies masses at
row–column incidences. After a column is observed, divide its weighted row-score sum by
its mass. Empty columns have zero numerator and the value used there is immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §4.1.2, spectral expansion, pp. 84–85. Vadhan
describes finite walk transitions. The conditional average here uses the reverse step from an
intermediate column. -/
noncomputable def mean (w : I → J → ℝ) (g : I → ℝ) (j : J) :=
  (∑ i,w i j*g i)/(∑ i,w i j)

/-- **One sweep, acting on row scores.** Given the old row, draw a column conditionally
and then draw a row from that column. This expected score is defined even at zero-mass
rows using the zero-denominator convention. Positive total mass can be normalized to one
without changing either transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §4.1.2, spectral expansion, pp. 84–85. The source
multiplies one-step transition rows. This sweep composes two conditional draws of a single
bipartite law. -/
noncomputable def sweep (w : I → J → ℝ) (g : I → ℝ) (i : I) :=
  (∑ j,w i j*mean w g j)/(∑ j,w i j)

private lemma cancel {K : Type*} [Fintype K] (v f : K → ℝ) (pos : ∀ k, 0 ≤ v k) :
      (∑ k,v k)*((∑ k,v k*f k)/(∑ k,v k))=∑ k,v k*f k := by
    by_cases z : (∑ k,v k)=0
    · have all k := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ pos k)).mp z k (mem_univ _)
      simp [all]
    · field_simp

/-- **Quadratic form, dissipation and equality cases.** For nonnegative finite incidence
weights, pair a row score with its resampled value in the row-mass inner product. The result
is the column-weighted sum of squared conditional means. Its shortfall from initial energy
is exactly the within-column squared error. Thus the form vanishes precisely when every
positive-mass column has zero mean; there is no dissipation precisely when all incident
positive-weight rows take the conditional mean on each column. On positive-mass rows these
bounds in particular put every real eigenvalue of the sweep between zero and one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–37; §4.1.2, spectral expansion, pp. 84–85. Vadhan uses
spectral contraction for walks. The exact nonnegative form and its degeneracies here use the
two-step resampling structure. -/
theorem energy (w : I → J → ℝ) (hw : ∀ i j, 0 ≤ w i j) (g : I → ℝ) :
    let Q := ∑ i,(∑ j,w i j)*g i*sweep w g i
    let E := ∑ i,(∑ j,w i j)*(g i)^2
    Q=(∑ j,(∑ i,w i j)*(mean w g j)^2) ∧
      E-Q=(∑ j,∑ i,w i j*(g i-mean w g j)^2) ∧
      (Q=0 ↔ ∀ j,0<(∑ i,w i j) → mean w g j=0) ∧
      (E=Q ↔ ∀ i j,0<w i j → g i=mean w g j) := by
  intro Q E
  have col j : (∑ i,w i j)*mean w g j=∑ i,w i j*g i := cancel (fun i ↦ w i j) g (fun i ↦ hw i j)
  have row i : (∑ j,w i j)*sweep w g i=∑ j,w i j*mean w g j := cancel (w i) (mean w g) (hw i)
  have eq : Q=∑ j,(∑ i,w i j)*(mean w g j)^2 := by
    dsimp only [Q]; simp_rw [show ∀ i,(∑ j,w i j)*g i*sweep w g i=g i*(∑ j,w i j*mean w g j) by
      intro i; rw [← row]; ring,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    rw [pow_two,← mul_assoc,col,sum_mul]; apply sum_congr rfl; intro i _; ring
  have sub : E-Q=∑ j,∑ i,w i j*(g i-mean w g j)^2 := by
    dsimp [E]; rw [eq]; simp_rw [sum_mul]; rw [sum_comm,← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    have id i :
        w i j*(g i-mean w g j)^2=
          w i j*(g i)^2-2*(w i j*g i)*mean w g j+w i j*(mean w g j)^2 := by ring
    simp_rw [id,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← col]; ring
  have pos j : 0 ≤ ∑ i,w i j := sum_nonneg fun i _ ↦ hw i j
  refine ⟨eq,sub,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro z j hj; rw [eq] at z
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (pos j) (sq_nonneg _))).mp
      z j (mem_univ _)
    exact pow_eq_zero_iff (by decide) |>.mp ((mul_eq_zero.mp h).resolve_left hj.ne')
  · intro all; rw [eq]; apply sum_eq_zero; intro j _; by_cases z : (∑ i,w i j)=0
    · simp [z]
    · simp [all j (lt_of_le_of_ne (pos j) (Ne.symm z))]
  · intro h i j hj; rw [h,sub_self] at sub
    have nn j i := mul_nonneg (hw i j) (sq_nonneg (g i-mean w g j))
    have inner := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sum_nonneg (fun i _ ↦ nn j i))).mp
      sub.symm j (mem_univ _)
    have term := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn j i)).mp inner i (mem_univ _)
    have zero := (mul_eq_zero.mp term).resolve_left hj.ne'; nlinarith [sq_nonneg (g i-mean w g j)]
  · intro all; apply sub_eq_zero.mp; rw [sub]; apply sum_eq_zero; intro j _
    apply sum_eq_zero; intro i _
    by_cases z : w i j=0
    · simp [z]
    · rw [all i j (lt_of_le_of_ne (hw i j) (Ne.symm z))]; ring

end MathlibExt.Probability.BipartiteResamplingEnergy

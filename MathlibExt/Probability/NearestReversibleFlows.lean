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
# Reversible approximation of stationary traffic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, discussion of directed and undirected walk matrices, pp. 35–36; Definition 2.50, p. 37.
Vadhan relates graph edges to one-step walk probabilities and considers regular graphs. The two
metric minimizations over reversible traffic with prescribed stationary weights are derived here.

Application: under the hypotheses of `feasible` (nonnegative traffic whose row and column sums
both equal a strictly positive mass vector), the symmetrization is itself feasible, so dividing
its rows by the masses gives a stochastic kernel satisfying detailed balance; `absolute` and
`quadratic` then compare it with symmetric competitors.
-/

@[expose] public section
namespace MathlibExt.Probability.NearestReversibleFlows
open Finset
variable {I : Type*} [Fintype I]

/-- **Symmetric traffic.** Replace the directed mass on a pair of sites by the arithmetic
mean of its two directions. This acts on traffic, not directly on a transition probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, discussion of directed and undirected walk matrices, pp. 35–36; Definition 2.50, p. 37.
Vadhan describes row-walk matrices and symmetric edge multiplicities. This averaging on weighted
stationary flows is local. -/
noncomputable def sym (F : I → I → ℝ) (i j : I) := (F i j + F j i)/2

/-- **A feasible reversible kernel.** For a finite set with a strictly positive mass vector,
assume the incoming and outgoing nonnegative traffic at each state both sum to its mass.
Symmetric traffic has the same marginals. Dividing each row by its local mass therefore
gives a stochastic kernel satisfying detailed balance, including at diagonal entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, discussion of directed and undirected walk matrices, pp. 35–36; Definition 2.50, p. 37.
Vadhan discusses undirected graph walks. Feasibility for the symmetrized stationary flow with
unequal state weights is derived here. -/
theorem feasible (F : I → I → ℝ) (π : I → ℝ) (pos : ∀ i, 0 < π i) (nn : ∀ i j, 0 ≤ F i j)
    (row : ∀ i, ∑ j, F i j = π i) (col : ∀ i, ∑ j, F j i = π i) :
    let P := fun i j ↦ sym F i j / π i
    (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ ∀ i j, π i*P i j = π j*P j i := by
  intro P
  have mass i : ∑ j, sym F i j = π i := by unfold sym; rw [← sum_div,sum_add_distrib,row,col]; ring
  refine ⟨fun i j ↦ div_nonneg (div_nonneg (add_nonneg (nn ..) (nn ..)) (by norm_num)) (pos i).le,
    fun i ↦ ?_,fun i j ↦ ?_⟩
  · dsimp only [P]; rw [← sum_div,mass,div_self (pos i).ne']
  · dsimp [P,sym]; field_simp [(pos i).ne',(pos j).ne']; ring

private lemma doubled (g : I → I → ℝ) : (2:ℝ)*(∑ i, ∑ j,g i j) = ∑ i, ∑ j,(g i j+g j i) := by
  simp_rw [sum_add_distrib]; conv_rhs => rhs; rw [sum_comm]
  ring

/-- **Exact absolute-flow minimum and its equality face.** On a finite state space any
symmetric competitor has total absolute correction at least half the sum of the absolute
directional imbalances. It attains that bound exactly when each competitor entry lies between
the two original directional entries. In particular the arithmetic symmetrization attains
it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, discussion of directed and undirected walk matrices, pp. 35–36; Definition 2.50, p. 37.
The source's symmetric graph convention does not solve this optimization. The sharp absolute cost
and all equality cases are derived here. -/
theorem absolute (F G : I → I → ℝ) (hg : ∀ i j, G i j = G j i) :
    let d := fun A B : I → I → ℝ ↦ ∑ i, ∑ j, |A i j-B i j|
    let R := ∑ i, ∑ j, |F i j-F j i|
    2*d F (sym F) = R ∧ R ≤ 2*d F G ∧
      (2*d F G = R ↔ ∀ i j, min (F i j) (F j i) ≤ G i j ∧ G i j ≤ max (F i j) (F j i)) := by
  intro d R
  let gap := fun i j ↦ |F i j-G i j|+|F j i-G i j|-|F i j-F j i|
  have nn i j : 0 ≤ gap i j := by
    dsimp [gap]; have e := abs_sub_le (F i j) (G i j) (F j i)
    rwa [abs_sub_comm (G i j),← sub_nonneg] at e
  have total : 2*d F G-R = ∑ i, ∑ j, gap i j := by
    dsimp [d,R,gap]; rw [doubled]; simp_rw [sum_sub_distrib]; congr 1
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [hg j i]
  have eqv i j : gap i j=0 ↔ min (F i j) (F j i) ≤ G i j ∧ G i j ≤ max (F i j) (F j i) := by
    dsimp [gap]; grind
  have mid i j : 2*|F i j-sym F i j| = |F i j-F j i| := by unfold sym; grind
  refine ⟨?_,sub_nonneg.mp (total ▸ sum_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ nn i j)),?_⟩
  · dsimp [d,R]; simp_rw [mul_sum,mid]
  · rw [← sub_eq_zero,total,sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ nn i j)]
    simp only [mem_univ,true_implies]
    simp_rw [sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn _ j),eqv]; simp

/-- **Squared-flow projection.** On a finite state space the squared distance of the original
traffic to any symmetric competitor splits into the cost of its antisymmetric part and the
squared distance between the competitor and the symmetrization. Thus the latter is the unique
squared-cost minimizer among symmetric real tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, discussion of directed and undirected walk matrices, pp. 35–36; Definition 2.50, p. 37.
The orthogonal error decomposition and uniqueness for squared traffic cost are local results. -/
theorem quadratic (F G : I → I → ℝ) (hg : ∀ i j, G i j = G j i) :
    let D := fun A B : I → I → ℝ ↦ ∑ i, ∑ j,(A i j-B i j)^2
    D F G = D F (sym F) + D (sym F) G ∧ (D F G = D F (sym F) ↔ G = sym F) := by
  intro D
  have e : 2*D F G = 2*D F (sym F)+2*D (sym F) G := by
    dsimp [D]; simp_rw [doubled,← sum_add_distrib]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; rw [hg j i]; unfold sym; ring
  have id : D F G = D F (sym F)+D (sym F) G := by linarith
  refine ⟨id,?_⟩; constructor
  · intro h; have z : D (sym F) G = 0 := by linarith
    funext i j
    have r := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _)).mp z i
      (mem_univ i)
    have v := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp r j (mem_univ j)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp v)).symm
  · rintro rfl; rfl

end MathlibExt.Probability.NearestReversibleFlows

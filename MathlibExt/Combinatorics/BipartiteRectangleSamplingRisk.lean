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
# Variance of a random bipartite rectangle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp.
68–69. Vadhan bounds edge discrepancies on fixed vertex sets from spectral information. This
fluctuation identity instead randomizes the two sets and keeps the edge table fixed; no expansion
is assumed.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BipartiteRectangleSamplingRisk
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Weighted edges in a sampled rectangle.** The zero-one selector on each side says
which vertices were included. Both endpoints must be present for an edge to contribute.
Real edge weights may have either sign. Real selectors also give a bilinear statistic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp.
68–69. Vadhan measures edge mass between prescribed sets. Here the two selectors are drawn
independently but vertices on one side need not all be mutually independent. -/
noncomputable def edges (w : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) := ∑ i,x i*(∑ j,w i j*y j)

private theorem first {X : Type*} [Fintype X] (p : X → ℝ) (u : X → I → ℝ) (m c : I → ℝ)
    (h : ∀ i, (∑ x, p x * u x i) = m i) : (∑ x, p x * (∑ i, c i * u x i)) = ∑ i, c i * m i := by
  simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [← h, mul_sum]
  apply sum_congr rfl; intro x _; ring

private theorem second {X : Type*} [Fintype X] [DecidableEq I] (p : X → ℝ) (u : X → I → ℝ)
    (m d c : I → ℝ)
    (h : ∀ i k, (∑ x, p x * (u x i * u x k)) = m i * m k + if i = k then d i else 0) :
    (∑ x,p x*(∑ i,c i*u x i)^2)=(∑ i,c i*m i)^2+∑ i,c i^2*d i := by
  classical
  have pt x : (∑ i,c i*u x i)^2=∑ i,∑ k,c i*c k*(u x i*u x k) := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro k _; ring
  simp_rw [pt,mul_sum]; rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset I))]
  have inner i k : (∑ x,p x*(c i*c k*(u x i*u x k)))=c i*c k*(m i*m k+if i=k then d i else 0) := by
    rw [← h,mul_sum]; apply sum_congr rfl; intro x _; ring
  simp_rw [inner,mul_add,sum_add_distrib,mul_ite,mul_zero]; rw [sq,sum_mul]
  simp only [sum_ite_eq,mem_univ,ite_true]; congr 1
  · apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro k _; ring
  · apply sum_congr rfl; intro i _; ring

/-- **Exact variance of the sampled rectangle.** On each finite side assume the vertex
selectors have the displayed means and diagonal covariance table; only pairwise lack of
correlation is needed there. Use the product law between sides. The mean is the edge mass
at the two mean profiles. The variance splits into row and column terms using expected
opposite-side degrees and a remaining sum of squared edge weights times the two individual
variances. For indicator selectors each diagonal variance is the inclusion probability
times its complement. No regularity, expansion, or equal inclusion rates are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp.
68–69. Vadhan bounds discrepancy of fixed edge sets and expands sampling variance. Here the
random rectangle has an exact second moment rather than a spectral bound. -/
theorem moments {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J]
    (p : X → ℝ) (q : Y → ℝ) (u : X → I → ℝ) (v : Y → J → ℝ) (w : I → J → ℝ)
    (a d : I → ℝ) (b e : J → ℝ)
    (hu : ∀ i, (∑ x, p x * u x i) = a i) (hv : ∀ j, (∑ y, q y * v y j) = b j)
    (uu : ∀ i k, (∑ x, p x * (u x i * u x k)) = a i * a k + if i = k then d i else 0)
    (vv : ∀ j k, (∑ y, q y * (v y j * v y k)) = b j * b k + if j = k then e j else 0) :
    let row := fun i ↦ ∑ j,w i j*b j
    let col := fun j ↦ ∑ i,w i j*a i
    let μ := edges w a b
    (∑ y,q y*(∑ x,p x*edges w (u x) (v y)))=μ ∧
    (∑ y,q y*(∑ x,p x*(edges w (u x) (v y))^2))-μ^2=
      (∑ i,(row i)^2*d i)+(∑ j,(col j)^2*e j)+∑ i,∑ j,(w i j)^2*d i*e j := by
  classical
  intro row col μ
  let z := fun y i ↦ ∑ j,w i j*v y j
  have atY y x : edges w (u x) (v y)=∑ i,z y i*u x i := by
    unfold edges; simp only [mul_comm (u x _),z]
  have transpose (s : J → ℝ) : (∑ i,(∑ j,w i j*s j)*a i)=∑ j,col j*s j := by
    simp only [col,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _; ring
  have zMom y : (∑ i,z y i*a i)=∑ j,col j*v y j := transpose _
  have target : (∑ j,col j*b j)=μ := by
    rw [← transpose]; dsimp [μ,edges]; simp_rw [mul_comm _ (a _)]
  constructor
  · simp_rw [atY,first p u a _ hu,zMom]; exact (first q v b _ hv).trans target
  · simp_rw [atY,second p u a d _ uu,zMom,mul_add,sum_add_distrib]; rw [second q v b e _ vv,target]
    have zr i : (∑ y,q y*(z y i)^2)=(row i)^2+∑ j,(w i j)^2*e j := second q v b e _ vv
    have term : (∑ y,q y*(∑ i,(z y i)^2*d i))=(∑ i,(row i)^2*d i)+∑ i,∑ j,(w i j)^2*d i*e j := by
      simp_rw [mul_sum]; rw [sum_comm,← sum_add_distrib]; apply sum_congr rfl; intro i _
      rw [show (∑ y,q y*((z y i)^2*d i))=(∑ y,q y*(z y i)^2)*d i by
        rw [sum_mul]; apply sum_congr rfl; intro y _; ring,zr,add_mul,sum_mul]; congr 1
      apply sum_congr rfl; intro j _; ring
    rw [term]; ring

end MathlibExt.Combinatorics.BipartiteRectangleSamplingRisk

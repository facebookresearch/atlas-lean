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
# Edge correlations in balanced cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan samples vertex sides independently
and computes an expected unweighted cut. Here the sides have fixed equal sizes and the
second-order calculation is local.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BalancedCutCovariances
open Finset
variable {R V : Type*} [Fintype R] [Fintype V]

/-- **Balanced exchangeable sign moments.** In each finite sample a cut gives each vertex a
sign with square one and the signs sum to zero. Assume its expected product on a set depends
only on set size, as for a uniformly permuted balanced cut. Signed weights are allowed in
the algebra, while probability interpretations require nonnegative weights summing to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source assigns independent random
sides. The balanced moment hypothesis here is different. -/
def Balanced (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) :=
  (∀ r i, v r i * v r i = 1) ∧ (∀ r, ∑ i, v r i = 0) ∧
  ∀ S : Finset V, (∑ r, p r*(∏ i ∈ S, v r i)) = m S.card

/-- **Moment recurrence on a fixed-size bisection.** For balanced exchangeable signs on a
finite vertex set of size $N$, the expected products on $k-1$ and $k+1$ distinct vertices
satisfy $k m_{k-1}+(N-k)m_{k+1}=0$ whenever $k≤N$. This uses the absence of fluctuations in
the number on each side, not independence of any two vertex assignments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Algorithm 2.39 uses unrestricted cuts.
This balanced-slice recurrence is derived here. -/
theorem recurrence (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    (k:ℝ)*m (k-1) + (Fintype.card V-k:ℝ)*m (k+1) = 0 := by
  classical
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hk)
  let f := fun i ↦ ∑ r, p r * ((∏ j ∈ S, v r j)*v r i)
  have all : ∑ i, f i = 0 := by
    dsimp [f]; rw [sum_comm]; simp_rw [← mul_assoc,← mul_sum,h.2.1,mul_zero]; simp
  have inside i (hi : i ∈ S) : f i = m (k-1) := by
    have E r : (∏ j ∈ S, v r j)*v r i = ∏ j ∈ S.erase i, v r j := by
      rw [← prod_erase_mul S (v r) hi,mul_assoc,h.1,mul_one]
    dsimp [f]; simp_rw [E]; rw [h.2.2,card_erase_of_mem hi,sz]
  have outside i (hi : i ∈ Sᶜ) : f i = m (k+1) := by
    have notin := mem_compl.mp hi
    have E r : (∏ j ∈ S, v r j)*v r i = ∏ j ∈ insert i S, v r j := by
      rw [prod_insert notin,mul_comm]
    dsimp [f]; simp_rw [E]; rw [h.2.2,card_insert_of_notMem notin,sz]
  have a := sum_congr rfl inside; have b := sum_congr rfl outside
  have e := sum_add_sum_compl S f; rw [all,a,b,sum_const,sum_const,card_compl,sz] at e
  simpa [nsmul_eq_mul,Nat.cast_sub hk] using e

/-- **Pair and quartet moments.** For a probability law with balanced exchangeable signs on
at least four vertices, the two-sign product averages to $-1/(N-1)$ and the four-sign product
to $3/((N-1)(N-3))$. Only normalization and exchangeability of the stated products are used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan computes one edge's crossing
probability for independent signs. These balanced moments are proved here. -/
theorem moments (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) (hn : 4 ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    m 2 = -1/(N-1) ∧ m 4 = 3/((N-1)*(N-3)) := by
  intro N; have zero : m 0 = 1 := by simpa [hp] using (h.2.2 ∅).symm
  have a := recurrence p v m h 1 (by omega); have b := recurrence p v m h 3 (by omega)
  norm_num [zero] at a b
  have H : (4:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  change 1 + (N-1)*m 2 = 0 at a; change 3*m 2 + (N-3)*m 4 = 0 at b
  constructor
  · apply (eq_div_iff (by linarith : N-1 ≠ 0)).mpr; linarith
  · apply (eq_div_iff (mul_ne_zero (by linarith) (by linarith))).mpr
    linear_combination (N-1)*b - 3*a

/-- **Cut-edge covariance from odd-occurrence endpoints.** On a finite balanced sign law,
take two loopless edges. Let the product of all four endpoint signs have mean $z$: for the
same edge $z=1$, for adjacent edges it is the two-sign moment, and for disjoint edges it is
the four-sign moment. Their crossing-indicator covariance is $(z-m_2^2)/4$. Thus disjoint
edges need not be independent in a bisection, even though the vertices are exchangeable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source uses linearity of expectation
on independent vertex choices. This second-order formula is derived here. -/
theorem covariance (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) (a b c d : V) (ab : a ≠ b) (cd : c ≠ d) :
    let e := fun r i j ↦ (1-v r i*v r j)/2
    let z := ∑ r, p r*((v r a*v r b)*(v r c*v r d))
    (∑ r, p r*(e r a b*e r c d)) - ((1-m 2)/2)^2 = (z-(m 2)^2)/4 := by
  classical
  intro e z
  have two i j (n : i ≠ j) : ∑ r, p r*(v r i*v r j) = m 2 := by
    simpa [n] using h.2.2 {i,j}
  have ex r : p r*(e r a b*e r c d) =
      (p r - p r*(v r a*v r b) - p r*(v r c*v r d) + p r*((v r a*v r b)*(v r c*v r d)))/4 := by
    dsimp [e]; ring
  simp_rw [ex]
  rw [← sum_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hp,two _ _ ab,two _ _ cd]
  dsimp [z]; ring

/-- **Classify the three possible edge overlaps.** For a finite balanced sign law with
normalized weights, the expected four-endpoint product is one for repeated edges, the
second moment for edges sharing exactly one endpoint, and the fourth moment for disjoint
edges. Combined with the covariance identity this distinguishes all three cases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source's independent-cut expectation
does not give these joint probabilities under a size constraint. They are derived here. -/
theorem overlap (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ) (h : Balanced p v m)
    (hp : ∑ r, p r = 1) (a b c d : V) :
    let z := fun i j k l ↦ ∑ r, p r*((v r i*v r j)*(v r k*v r l))
    z a b a b = 1 ∧ (b ≠ c → z a b a c = m 2) ∧
      (a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → z a b c d = m 4) := by
  classical
  intro z
  have red (r : R) (u t : V) : (v r a*v r u)*(v r a*v r t) = v r u*v r t := by
    calc _ = (v r a*v r a)*(v r u*v r t) := by ring
         _ = _ := by rw [h.1,one_mul]
  refine ⟨?_,?_,?_⟩
  · dsimp [z]; simp_rw [red,h.1,mul_one]; exact hp
  · intro ne; dsimp [z]; simp_rw [red]; simpa [ne] using h.2.2 {b,c}
  · intro ab ac ad bc bd cd; dsimp [z]
    simpa [ab,ac,ad,bc,bd,cd,mul_assoc] using h.2.2 {a,b,c,d}

/-- **Weighted cut variance from all ordered edge pairs.** For a finite balanced sign law
on a finite vertex set and a finite indexed family of loopless edges, evaluate every edge
using the same sampled cut. The variance of the weighted sum equals the sum of the pair
covariances times the corresponding products of weights. Parallel edges are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. This second-order computation for a
weighted bisection is local. The source computes only an unrestricted first moment. -/
theorem weighted {E : Type*} [Fintype E] (p : R → ℝ) (v : R → V → ℝ) (m : ℕ → ℝ)
    (h : Balanced p v m) (hp : ∑ r, p r = 1) (a b : E → V) (hne : ∀ i, a i ≠ b i) (w : E → ℝ) :
    let e := fun r i ↦ (1-v r (a i)*v r (b i))/2
    let mu := (1-m 2)/2
    let z := fun i j ↦ ∑ r, p r*((v r (a i)*v r (b i))*(v r (a j)*v r (b j)))
    (∑ r, p r*(∑ i, w i*e r i)^2) - ((∑ i, w i)*mu)^2 =
      ∑ i, ∑ j, (w i*w j)*((z i j-(m 2)^2)/4) := by
  intro e mu z
  have cov i j : (z i j-(m 2)^2)/4 = (∑ r, p r*(e r i*e r j))-mu^2 :=
    (covariance p v m h hp _ _ _ _ (hne i) (hne j)).symm
  have expand (x : E → ℝ) : (∑ i, x i)^2 = ∑ i, ∑ j, x i*x j := by
    rw [pow_two,sum_mul_sum]
  simp_rw [cov,mul_sub,sum_sub_distrib]; congr 1
  · simp_rw [expand, mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro r _; ring
  · rw [mul_pow,expand,sum_mul]; apply sum_congr rfl; intro i _; rw [sum_mul]

end MathlibExt.Combinatorics.BalancedCutCovariances

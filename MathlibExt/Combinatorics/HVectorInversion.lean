/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CyclicPolytopeFaceCount
public import MathlibExt.Combinatorics.EulerianComplexDehnSommerville
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
# Face numbers from the h-vector

For a finite family `K` of finite subsets of `ℕ` and a natural number `d`, the h-vector
`EulerianComplex.hVector K d` is obtained from the numbers `W_i` of members of `K` with `i`
elements by the triangular transform `h_j = ∑_{i ≤ j} (-1)^(j-i) C(d-i, j-i) W_i`. This file
inverts it, `W_m = ∑_{j ≤ m} C(d-j, m-j) h_j` (`card_facesOfCard_eq_sum_choose_mul_hVector`), and
derives the comparison with the face numbers of the cyclic polytope used in the upper bound
theorem:

* `le_cyclicH_of_symm`: a sequence with `h_j = h_{d-j}` and `h_j ≤ C(n-d-1+j, j)` for `j ≤ d`
  is bounded by the cyclic polytope h-vector `cyclicH n d`;
* `card_facesOfCard_le_cyclicPolytopeFaceCount`: an h-vector bounded by `cyclicH n d` gives face
  numbers bounded by those of the cyclic polytope, `cyclicPolytopeFaceCount n d`.

These are the combinatorial steps that turn bounds on the h-vector into the upper bound theorem
for simplicial spheres, as in R. P. Stanley, "The upper bound conjecture and Cohen–Macaulay
rings", Studies in Appl. Math. 54 (1975), 135–142.
-/

@[expose] public section

open Finset MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
  UpperBoundSimplicialSpheresProblem

namespace MathlibExt.Combinatorics.EulerianComplex

/-- The product of binomial coefficients in the inversion of the h-vector transform. -/
private lemma choose_mul_choose_eq {d i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    (d - j).choose (m - j) * (d - i).choose (j - i) =
      (d - i).choose (m - i) * (m - i).choose (j - i) := by
  rw [Nat.choose_mul (by omega), mul_comm, show d - i - (j - i) = d - j by omega,
    show m - i - (j - i) = m - j by omega]

/-- **Face numbers from the h-vector.** Let $K$ be a finite family of finite subsets of
$\mathbb{N}$, let $d, m \in \mathbb{N}$, and let $W_i$ be the number of members of $K$ with
exactly $i$ elements. Then
$$W_m = \sum_{j=0}^{m} \binom{d-j}{m-j} h_j,$$
where $h_j = \sum_{i=0}^{j} (-1)^{j-i} \binom{d-i}{j-i} W_i$ is the h-vector
`EulerianComplex.hVector K d j`, and $d - j$ is read as $0$ when $j > d$.

For $m = k + 1$ with $k < d$, this is the expression of the number of $k$-dimensional faces of a
simplicial complex of dimension $d - 1$ in terms of its h-vector.
No hypothesis on $K$ is needed: the transform from $(W_i)$ to $(h_j)$ is unitriangular for
every $d$, and this is its inverse. -/
theorem card_facesOfCard_eq_sum_choose_mul_hVector (K : Finset (Finset ℕ)) (d m : ℕ) :
    ((facesOfCard K m).card : ℤ) =
      ∑ j ∈ range (m + 1), ((d - j).choose (m - j) : ℤ) * hVector K d j := by
  simp only [hVector, mul_sum, range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm, Finset.sum_congr rfl
    (g := fun i => if i = m then ((facesOfCard K m).card : ℤ) else 0), sum_ite_eq']
  · simp
  intro i hi
  rw [mem_Ico] at hi
  calc ∑ j ∈ Ico i (m + 1), ((d - j).choose (m - j) : ℤ) *
        ((-1) ^ (j - i) * ((d - i).choose (j - i) : ℤ) * ((facesOfCard K i).card : ℤ))
      = ∑ j ∈ Ico i (m + 1), ((facesOfCard K i).card : ℤ) * ((d - i).choose (m - i) : ℤ) *
          ((-1) ^ (j - i) * ((m - i).choose (j - i) : ℤ)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_Ico] at hj
        have h := congrArg (Nat.cast : ℕ → ℤ)
          (choose_mul_choose_eq (d := d) (m := m) hj.1 (by omega))
        push_cast at h
        linear_combination ((-1 : ℤ) ^ (j - i) * ((facesOfCard K i).card : ℤ)) * h
    _ = ((facesOfCard K i).card : ℤ) * ((d - i).choose (m - i) : ℤ) *
          ∑ t ∈ range (m - i + 1), ((-1) ^ t * ((m - i).choose t : ℤ)) := by
        rw [← mul_sum, sum_Ico_eq_sum_range, show m + 1 - i = m - i + 1 by omega]
        simp
    _ = if i = m then ((facesOfCard K m).card : ℤ) else 0 := by
        rw [Int.alternating_sum_range_choose]
        split_ifs with h1 h2 h2 <;> first | omega | (subst h2; simp)

/-- **Symmetric sequences below the cyclic polytope bound.** Let $n, d \in \mathbb{N}$ and let
$h : \mathbb{N} \to \mathbb{Z}$ satisfy $h_j = h_{d-j}$ and $h_j \le \binom{n-d-1+j}{j}$ for every
$j \le d$ (subtraction truncated at $0$). Then $h_j \le \binom{n-d-1+m}{m}$ with
$m = \min(j, d-j)$, that is $h_j \le$ `cyclicH n d j`, for every $j \le d$.

Applied to the h-vector of a simplicial sphere with $n$ vertices, this combines the
Dehn–Sommerville equations with the bounds $h_j \le \binom{n-d-1+j}{j}$ into the bound by the
h-vector of the cyclic polytope $C(n, d)$. -/
theorem le_cyclicH_of_symm {h : ℕ → ℤ} {n d : ℕ} (hsymm : ∀ j ≤ d, h j = h (d - j))
    (hle : ∀ j ≤ d, h j ≤ ((n - d - 1 + j).choose j : ℤ)) {j : ℕ} (hj : j ≤ d) :
    h j ≤ cyclicH n d j := by
  rw [cyclicH]
  rcases le_total j (d - j) with hjd | hjd
  · rw [min_eq_left hjd]
    exact hle j hj
  · rw [min_eq_right hjd, hsymm j hj]
    exact hle (d - j) (Nat.sub_le d j)

/-- **Face numbers below those of the cyclic polytope.** Let $K$ be a finite family of finite
subsets of $\mathbb{N}$ and let $n, d, k \in \mathbb{N}$. If the h-vector of $K$ satisfies
$h_j \le$ `cyclicH n d j` $= \binom{n-d-1+m_j}{m_j}$, $m_j = \min(j, d-j)$, for every
$j \le k + 1$, where $h_j = \sum_{i=0}^{j} (-1)^{j-i} \binom{d-i}{j-i} W_i$ and $W_i$ is the number
of members of $K$ with exactly $i$ elements, then the number $W_{k+1}$ of members of $K$ with
exactly $k + 1$ elements is at most `cyclicPolytopeFaceCount n d k`, that is
$$W_{k+1} \le \sum_{j=0}^{k+1} \binom{d-j}{k+1-j} \binom{n-d-1+m_j}{m_j}.$$

The bound holds because, by `card_facesOfCard_eq_sum_choose_mul_hVector`, $W_{k+1}$ is a
combination of $h_0, \dots, h_{k+1}$ with nonnegative coefficients. -/
theorem card_facesOfCard_le_cyclicPolytopeFaceCount {K : Finset (Finset ℕ)} {n d k : ℕ}
    (hh : ∀ j ≤ k + 1, hVector K d j ≤ cyclicH n d j) :
    (facesOfCard K (k + 1)).card ≤ cyclicPolytopeFaceCount n d k := by
  rw [← Nat.cast_le (α := ℤ), card_facesOfCard_eq_sum_choose_mul_hVector K d (k + 1),
    cyclicPolytopeFaceCount]
  push_cast
  exact sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hh j (Nat.lt_succ_iff.1 (mem_range.1 hj))) (Nat.cast_nonneg _)

end MathlibExt.Combinatorics.EulerianComplex

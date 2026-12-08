/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# Weighted compatibility on balanced rectangles

The expectations are uniform finite means. Averaging over all row permutation choices and then
all column permutation choices represents independent uniform sampling of every permutation.
-/

public section

open scoped BigOperators

namespace WeightedCompatibility

/-- On an $A$-row, $D$-column rectangle, let $r_i$ permute the columns in row $i$ and $c_k$
permute the rows in column $k$. The families are compatible if, for every original column $j$,
the map $i\mapsto c_{r_i(j)}(i)$ is injective. -/
def Compatible (A D : ℕ) (r : Fin A → Equiv.Perm (Fin D))
    (c : Fin D → Equiv.Perm (Fin A)) : Prop :=
  ∀ j : Fin D, Function.Injective (fun i : Fin A => c (r i j) i)

open Classical in
/-- There exist real $L,C_0>0$ and $m_0>1$ with the following property. Take $n=2^d$ for a
natural $d$ and natural $A,D$ with $AD=n$ (so $A$ and $D$ are powers of two), and set
$m=\sqrt n$ and $\theta=1-L/\log m$. Assume $m\ge m_0$, $\theta>0$, and $m/2\le A,D\le2m$.
Give each row a permutation $r_i$ of the $D$ columns, each column a permutation $c_k$ of the
$A$ rows, and nonnegative weights $w_i,v_k$ respectively on these finite groups. Call the pair
compatible if for every original column $j$ the map $i\mapsto c_{r_i(j)}(i)$ is injective.
Under independent uniform row and column permutations,
$$\frac{(AD)!}{(D!)^A(A!)^D}\,\mathbb E\left[\mathbf 1_{\rm compatible}\prod_i w_i(r_i)\prod_k
v_k(c_k)\right]
\le e^{C_0 n^{54/100}}\prod_i(\mathbb E w_i^{1/\theta})^\theta\prod_k(\mathbb E
v_k^{1/\theta})^\theta.$$
The expectations on the right are the separate uniform group means.

Source: OpenAI, *Compatibility entropy and the spectrum of a Thorp sweep*, September 26, 2026,
Section 1, Theorem 1.1 and equation (1), in the setting `n = 2^d` of Section 1.
-/
theorem_wanted weighted_compatibility_balanced_rectangles :
    ∃ L C₀ m₀ : ℝ, 0 < L ∧ 0 < C₀ ∧ 1 < m₀ ∧
      ∀ (d n A D : ℕ) (hn : n = 2 ^ d) (hAD : A * D = n),
        let m : ℝ := Real.sqrt (n : ℝ)
        let θ : ℝ := 1 - L / Real.log m
        ∀ (hm : m₀ ≤ m) (hθ : 0 < θ)
          (hA_lower : m / 2 ≤ (A : ℝ)) (hA_upper : (A : ℝ) ≤ 2 * m)
          (hD_lower : m / 2 ≤ (D : ℝ)) (hD_upper : (D : ℝ) ≤ 2 * m)
          (w : Fin A → Equiv.Perm (Fin D) → ℝ)
          (v : Fin D → Equiv.Perm (Fin A) → ℝ)
          (hw : ∀ i r, 0 ≤ w i r) (hv : ∀ k c, 0 ≤ v k c),
          ((Nat.factorial (A * D) : ℝ) /
              ((Nat.factorial D : ℝ) ^ A * (Nat.factorial A : ℝ) ^ D)) *
            (𝔼 r : Fin A → Equiv.Perm (Fin D),
              𝔼 c : Fin D → Equiv.Perm (Fin A),
                if Compatible A D r c then
                  (∏ i, w i (r i)) * (∏ k, v k (c k))
                else 0) ≤
            Real.exp (C₀ * (n : ℝ) ^ (54 / 100 : ℝ)) *
              (∏ i : Fin A, (𝔼 r : Equiv.Perm (Fin D), w i r ^ (1 / θ)) ^ θ) *
              (∏ k : Fin D, (𝔼 c : Equiv.Perm (Fin A), v k c ^ (1 / θ)) ^ θ)

end WeightedCompatibility

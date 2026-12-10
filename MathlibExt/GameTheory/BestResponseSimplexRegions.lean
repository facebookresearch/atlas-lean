/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pure best response regions in the opponent's probability simplex

Fix a pure strategy, and vary the opponent's mixed strategy. `bestResponseRegion A i` is
von Stengel's $Y(i)$; `bestResponseRegion (Function.swap B) j` is $X(j)$. The region is a
bounded polytope in probability coordinates, with no restriction on the signs of the payoffs.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity LemkeHowsonWanted Set

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Pure best response region.** For a finite payoff matrix $A$, the region $Y(i)$ consists
of the opponent's probability vectors against which the pure row $i$ is a best response.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, definition of $Y(i)$. -/
def bestResponseRegion (A : M → N → ℝ) (i : M) : Set (N → ℝ) :=
  (fun μ : StdSimplex ℝ N => (μ.weights : N → ℝ)) '' {μ | i ∈ bestResponses₁ A μ}

/-- **Row membership.** A mixed strategy $y$ has its weight vector in $Y(i)$ exactly when
$i$ belongs to player 1's pure best responses to $y$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, definition of $Y(i)$. -/
theorem weights_mem_bestResponseRegion_iff (A : M → N → ℝ) (i : M) (y : StdSimplex ℝ N) :
    (y.weights : N → ℝ) ∈ bestResponseRegion A i ↔ i ∈ bestResponses₁ A y :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ N).injective.mem_set_image

/-- **Column membership.** For player 2's payoff matrix $B$, the row player's mixed strategy
$x$ lies in the column region $X(j)$ exactly when $j$ is a pure best response to $x$.
The region uses the rows of the transposed payoff matrix $B^{\mathsf T}$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, definition of $X(j)$. -/
theorem weights_mem_bestResponseRegion_swap_iff (B : M → N → ℝ) (j : N) (x : StdSimplex ℝ M) :
    (x.weights : M → ℝ) ∈ bestResponseRegion (Function.swap B) j ↔ j ∈ bestResponses₂ B x := by
  classical
  rw [weights_mem_bestResponseRegion_iff]
  simp [bestResponses₁, bestResponses₂, Function.swap, mul_comm]

/-- **Finite halfspace description.** The pure best response region for row $i$ is cut out by
coordinate nonnegativity, the equation $\sum_j y_j=1$, and one weak inequality
$(A_i-A_k)\cdot y\ge 0$ for each competing row $k\ne i$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, the inequalities defining $Y(i)$. -/
theorem bestResponseRegion_eq_halfspaces (A : M → N → ℝ) (i : M) :
    bestResponseRegion A i =
      ((⋂ j : N, {y : N → ℝ | 0 ≤ y j}) ∩ {y | ∑ j, y j = 1}) ∩
        ⋂ k : {k : M // k ≠ i}, {y | 0 ≤ (A i - A k) ⬝ᵥ y} := by
  classical
  rw [← StdSimplex.range_toFun_comp_weights]
  ext y
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    have h : ∀ k, A k ⬝ᵥ μ.weights ≤ A i ⬝ᵥ μ.weights := by
      simpa [bestResponses₁, dotProduct] using hμ
    exact ⟨⟨μ, rfl⟩, mem_iInter.mpr fun k => by simpa [sub_dotProduct] using h k⟩
  · rintro ⟨⟨μ, rfl⟩, h⟩
    rw [weights_mem_bestResponseRegion_iff]
    simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k
    obtain rfl | hk := eq_or_ne k i
    · exact le_rfl
    · have hk' : 0 ≤ (A i - A k) ⬝ᵥ μ.weights := mem_iInter.mp h ⟨k, hk⟩
      rwa [sub_dotProduct, sub_nonneg] at hk'

/-- **Convexity of a pure best response region.** If $i$ is a best response at two opponent
probability vectors, it is a best response at every convex combination of them.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, for the description of the region by
linear inequalities; convexity is proved here. -/
theorem convex_bestResponseRegion (A : M → N → ℝ) (i : M) : Convex ℝ (bestResponseRegion A i) := by
  rw [bestResponseRegion_eq_halfspaces]
  refine ((convex_iInter fun j => convex_halfSpace_ge (LinearMap.proj j).isLinear 0).inter
    (convex_hyperplane ?_ 1)).inter (convex_iInter fun k =>
      convex_halfSpace_ge ((dotProductBilin ℝ ℝ) (A i - A k)).isLinear 0)
  exact ⟨fun _ _ => Finset.sum_add_distrib, fun _ _ => by
    simp only [Pi.smul_apply, Finset.smul_sum]⟩

/-- **Compactness of a pure best response region.** For a finite payoff matrix with arbitrary
real entries, $Y(i)$ is compact in the ambient real coordinate space, including when the region
is empty.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, which describes each region as a bounded
polytope; compactness is proved here. -/
theorem isCompact_bestResponseRegion (A : M → N → ℝ) (i : M) :
    IsCompact (bestResponseRegion A i) := by
  rw [bestResponseRegion_eq_halfspaces, ← StdSimplex.range_toFun_comp_weights]
  refine (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ N).continuous).inter_right
    (isClosed_iInter fun k => isClosed_le continuous_const ?_)
  unfold dotProduct
  fun_prop

/-- **Boundedness of a pure best response region.** For a finite payoff matrix and each pure
row $i$, the set $Y(i)$ of opponent probabilities at which it is optimal is bounded in the
ambient coordinate space.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.4, pp. 168–169, boundedness of each region. -/
theorem isBounded_bestResponseRegion (A : M → N → ℝ) (i : M) :
    Bornology.IsBounded (bestResponseRegion A i) :=
  (isCompact_bestResponseRegion A i).isBounded

end MathlibExt.GameTheory

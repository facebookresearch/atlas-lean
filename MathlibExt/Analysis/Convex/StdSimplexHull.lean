/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# The finite standard simplex as a convex hull

For a finite index type `ι`, the weight vectors of `Convexity.StdSimplex 𝕜 ι` form the set
`{f : ι → 𝕜 | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}`. This file proves that this set is convex and is
the convex hull of the standard basis vectors `Pi.single i 1`.

Mathlib states these facts for the set `stdSimplex 𝕜 ι` (`convex_stdSimplex`,
`convexHull_basis_eq_stdSimplex`), which the pinned Mathlib deprecates in favour of the type
`Convexity.StdSimplex 𝕜 ι`, and deprecates `convexHull_basis_eq_stdSimplex` with no replacement.
The statements here use the range of `Convexity.StdSimplex.weights`, characterised by
`Convexity.StdSimplex.range_toFun_comp_weights`, so clients need no deprecated declaration.

## Main results

* `mem_range_weights_iff`: membership in the set of weight vectors.
* `convex_range_weights`: the set of weight vectors is convex.
* `convexHull_range_single_eq_range_weights`: it is the convex hull of the basis vectors.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.StdSimplexHull

open Set Convexity

variable {𝕜 ι : Type*}

/-- **Weight vectors of the standard simplex.** A vector $f \colon \iota \to \Bbbk$ over a
finite index type is the weight vector of a point of the standard simplex exactly when all its
coordinates are nonnegative and they sum to $1$. -/
theorem mem_range_weights_iff [Fintype ι] [Semiring 𝕜] [PartialOrder 𝕜] {f : ι → 𝕜} :
    f ∈ range (fun t : StdSimplex 𝕜 ι => ⇑t.weights) ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 := by
  rw [StdSimplex.range_toFun_comp_weights]
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- **Convexity of the standard simplex.** The set of weight vectors of the standard simplex over
a finite index type is convex: a convex combination of nonnegative vectors with coordinate sum
$1$ is again nonnegative with coordinate sum $1$. -/
theorem convex_range_weights [Finite ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    Convex 𝕜 (range (fun t : StdSimplex 𝕜 ι => ⇑t.weights)) := by
  have := Fintype.ofFinite ι
  intro f hf g hg a b ha hb hab
  rw [mem_range_weights_iff] at hf hg ⊢
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hf.2, hg.2, mul_one, hab]

/-- **The standard simplex is the convex hull of the basis vectors.** Over a finite index type
$\iota$, the convex hull of the standard basis vectors $e_i$ of $\Bbbk^\iota$ is the set of
vectors with nonnegative coordinates summing to $1$, that is, the set of weight vectors of the
standard simplex. -/
theorem convexHull_range_single_eq_range_weights [Finite ι] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [DecidableEq ι] :
    convexHull 𝕜 (range fun i : ι => (Pi.single i 1 : ι → 𝕜)) =
      range (fun t : StdSimplex 𝕜 ι => ⇑t.weights) := by
  have := Fintype.ofFinite ι
  refine Subset.antisymm (convexHull_min ?_ convex_range_weights) ?_
  · rintro _ ⟨i, rfl⟩
    rw [mem_range_weights_iff]
    exact ⟨fun j => (Pi.single_nonneg.2 (zero_le_one : (0 : 𝕜) ≤ 1) : (0 : ι → 𝕜) ≤ _) j, by simp⟩
  · intro f hf
    rw [mem_range_weights_iff] at hf
    rw [pi_eq_sum_univ' f]
    exact (convex_convexHull 𝕜 _).sum_mem (fun i _ => hf.1 i) hf.2
      fun i _ => subset_convexHull 𝕜 _ ⟨i, rfl⟩

end MathlibExt.Analysis.Convex.StdSimplexHull

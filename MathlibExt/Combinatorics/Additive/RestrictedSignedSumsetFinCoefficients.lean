/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset

/-!
# Indexing coefficients for restricted signed sumsets

An injective enumeration of a finite set lets us supply its signed-sum coefficients by index
instead of by integer value.

## References

* A private analogue, `mem_four_of_indexed_coefficients`, appears in the unequal-outer-gaps
  proof in https://github.com/facebookresearch/atlas-lean/pull/13832. The one-regular-gap proof
  in https://github.com/facebookresearch/atlas-lean/pull/14152 also extends coefficients from
  indices to integer values.
-/

namespace MetaMathlibExt

/-- **Membership from five indexed coefficients.** Given an injective sequence of five integers,
a sum with coefficients in $\{-1,0,1\}$ and exactly $h$ nonzero coefficients belongs to the
restricted signed $h$-fold sumset of its values. -/
public theorem mem_restrictedSignedSumset_of_fin5_coefficients {h : ℕ} {a : Fin 5 → ℤ}
    (ha : Function.Injective a) (c : Fin 5 → ℤ) (hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hcard : ∑ i, |c i| = (h : ℤ)) :
    (∑ i, c i * a i) ∈ restrictedSignedSumset h (orderedFinset a) := by
  classical
  let w := Function.extend a c 0
  have hw (i : Fin 5) : w (a i) = c i := ha.extend_apply _ _ i
  refine (mem_restrictedSignedSumset_iff h (orderedFinset a) _).mpr ⟨w, ?_, ?_, ?_⟩
  · simpa only [orderedFinset, Finset.forall_mem_image, Finset.mem_univ, true_implies, hw] using hc
  · simpa only [orderedFinset, Finset.sum_image ha.injOn, hw] using hcard
  · simp only [orderedFinset, Finset.sum_image ha.injOn, hw]

end MetaMathlibExt

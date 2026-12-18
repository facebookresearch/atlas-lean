/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# The smallest conjugation-stable set containing a subset

For a subset $X$ of a group $G$, the set of all conjugates $gxg^{-1}$ of elements $x \in X$ is the
least subset of $G$ that contains $X$ and is mapped into itself by every inner automorphism.

## Main results

* `Group.isLeast_conjugatesOfSet`: Mathlib's `Group.conjugatesOfSet X` is the least
  conjugation-stable subset of $G$ containing $X$.

## Implementation notes

The conjugation-stable sets are written with Mathlib's conjugation homomorphism `MulAut.conj`, as
the sets $T$ with $i_g(T) \subseteq T$ for every $g$. Asking for $i_g(T) = T$ for every $g$ gives
the same sets (`Group.forall_conj_image_subset_iff`).

## References

* [J. S. Milne, *Group Theory* (Lemma 1.39, p. 20)][milne2025gt]
-/

@[expose] public section

namespace Group

variable {G : Type*} [Group G]

/-- **The smallest conjugation-stable set containing a subset.** Let $G$ be a group and $X$ a
subset of $G$. For $g \in G$, write $i_g \colon G \to G$, $i_g(h) = ghg^{-1}$, for the inner
automorphism of $G$ given by conjugation by $g$. Let
$Y = \{gxg^{-1} : x \in X,\ g \in G\}$ be the set of all conjugates of elements of $X$. Then
$X \subseteq Y$, $i_g(Y) \subseteq Y$ for every $g \in G$, and $Y$ is contained in every subset
$T$ of $G$ such that $X \subseteq T$ and $i_g(T) \subseteq T$ for every $g \in G$. That is, $Y$ is
the least, under inclusion, among the subsets of $G$ that contain $X$ and are mapped into
themselves by every inner automorphism of $G$.

Source: [J. S. Milne, *Group Theory* (Lemma 1.39, p. 20)][milne2025gt]. -/
theorem isLeast_conjugatesOfSet (X : Set G) :
    IsLeast {T : Set G | X ⊆ T ∧ ∀ g : G, MulAut.conj g '' T ⊆ T} (conjugatesOfSet X) := by
  refine ⟨⟨subset_conjugatesOfSet, fun g => ?_⟩, fun T ⟨hXT, hT⟩ => fun y hy => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact conj_mem_conjugatesOfSet hy
  · obtain ⟨x, hx, hxy⟩ := mem_conjugatesOfSet_iff.1 hy
    obtain ⟨g, rfl⟩ := isConj_iff.1 hxy
    exact hT g ⟨x, hXT hx, rfl⟩

-- Every inner automorphism maps a set into itself exactly when every inner automorphism maps it
-- onto itself, since conjugation by `g⁻¹` undoes conjugation by `g`.
theorem forall_conj_image_subset_iff (T : Set G) :
    (∀ g : G, MulAut.conj g '' T ⊆ T) ↔ ∀ g : G, MulAut.conj g '' T = T := by
  refine ⟨fun h g => (h g).antisymm fun t ht => ⟨g⁻¹ * t * g⁻¹⁻¹, ?_, ?_⟩,
    fun h g => (h g).le⟩
  · exact h g⁻¹ ⟨t, ht, rfl⟩
  · simp [mul_assoc]

end Group

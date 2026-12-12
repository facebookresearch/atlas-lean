/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.GroupAction.Hom
public import MathlibExt.GroupTheory.AdmissibleSubgroup

/-!
# The correspondence theorem for groups with operators

For a surjective admissible homomorphism `φ : G → Ḡ` of `A`-groups and a subgroup `H` of `G`
containing the kernel, an element `x` lies in `H` exactly when `φ x` lies in `φ(H)`. Since `φ`
commutes with the operators, admissibility of `H` and of `φ(H)` are then the same condition.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01
  (2025), Chapter 6, "Groups with operators", Theorem 6.28, p. 97.
-/

public section

namespace Subgroup

/-- **Correspondence theorem for groups with operators.** Let $A$ be a group, let $G$ and
$\bar G$ be groups on which $A$ acts by automorphisms ($A$-groups), and let
$\varphi\colon G \to \bar G$ be a surjective admissible homomorphism, that is, a surjective group
homomorphism with $\varphi({}^\alpha x) = {}^\alpha \varphi(x)$ for all $\alpha \in A$ and
$x \in G$. Call a subgroup $K$ of an $A$-group admissible if, for all $\alpha \in A$ and all
elements $x$, $x \in K$ exactly when ${}^\alpha x \in K$. Then a subgroup $H$ of $G$ containing
$\ker\varphi$ is admissible exactly when its image $\varphi(H)$ is admissible.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Theorem 6.28, p. 97,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, which states this in terms of the one-to-one
correspondence $H \mapsto \varphi(H)$ between the subgroups of $G$ containing $\ker\varphi$ and
the subgroups of $\bar G$ (his Theorem 1.47): that bijection matches the admissible subgroups of
$G$ containing $\ker\varphi$ with the admissible subgroups of $\bar G$. -/
theorem isAdmissible_iff_isAdmissible_map {A G G' : Type*} [Group A] [Group G] [Group G']
    [MulDistribMulAction A G] [MulDistribMulAction A G'] (φ : G →*[A] G')
    (hφ : Function.Surjective φ) (H : Subgroup G) (hH : (φ : G →* G').ker ≤ H) :
    H.IsAdmissible A ↔ (H.map (φ : G →* G')).IsAdmissible A := by
  have key (z : G) : φ z ∈ H.map (φ : G →* G') ↔ z ∈ H := by
    change (φ : G →* G') z ∈ H.map (φ : G →* G') ↔ z ∈ H
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hH]
  constructor
  · intro h α y
    obtain ⟨x, rfl⟩ := hφ y
    rw [← map_smul, key, key]
    exact h α x
  · intro h α x
    rw [← key, ← key, map_smul]
    exact h α (φ x)

end Subgroup

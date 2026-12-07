/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

namespace MathlibExt.GroupTheory.AdmissibleSubgroupWanted

/-- A subgroup of a group with operators is *admissible* (or *invariant*) if membership
is preserved and reflected by every operator.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 6, "Groups with operators",
p. 96, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
def IsAdmissible (A : Type*) {G : Type*} [Group A] [Group G]
    [MulDistribMulAction A G] (H : Subgroup G) : Prop :=
  ∀ (α : A) (x : G), x ∈ H ↔ α • x ∈ H

/-- An admissible subgroup is equivalently closed under every operator. For the conjugation
action of `G` on itself, implemented by `ConjAct G` using `MulAut.conj`, admissibility is
equivalent to normality. For the natural action of `MulAut G`, it is equivalent to being
characteristic.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 6, "Groups with operators",
p. 96 and Example 6.25, p. 97, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted admissible_subgroup_characterizations (A : Type*) {G : Type*}
    [Group A] [Group G] [MulDistribMulAction A G] (H : Subgroup G) :
    (IsAdmissible A H ↔ ∀ (α : A) (x : G), x ∈ H → α • x ∈ H) ∧
    (IsAdmissible (ConjAct G) H ↔ H.Normal) ∧
    (IsAdmissible (MulAut G) H ↔ H.Characteristic)

end MathlibExt.GroupTheory.AdmissibleSubgroupWanted

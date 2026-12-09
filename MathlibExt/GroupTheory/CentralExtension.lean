/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Central extension

`IsCentral` says that the image of the kernel of a group extension lies in the center.
`central_extension_abelian_kernel` proves that the kernel of a central extension is commutative.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
p. 50, https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CentralExtensionWanted

/-- **Central extension.** A group extension `1 → N → E → G → 1` is *central* when the image
`ι(N)` of the inclusion `ι : N → E` is contained in the center `Z(E)` of `E`.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
p. 50, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
def IsCentral {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) : Prop :=
  S.inl.range ≤ Subgroup.center E

/-- **A central extension has abelian kernel.** If `1 → N → E → G → 1` is a central group
extension, then `N` is commutative. -/
public theorem central_extension_abelian_kernel {N E G : Type*} [Group N] [Group E]
    [Group G] (S : GroupExtension N E G) (h : IsCentral S) : IsMulCommutative N
    := by
  refine IsMulCommutative.of_comm fun a b => S.inl_injective ?_
  simpa only [map_mul] using
    (Subgroup.mem_center_iff.mp (h ⟨b, rfl⟩) (S.inl a))

end MathlibExt.GroupTheory.CentralExtensionWanted

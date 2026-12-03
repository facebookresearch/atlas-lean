/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Central extension

A group extension `1 → N → E → G → 1` is central when the image of `N` lies in
the center of `E`; a central extension has abelian kernel.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

namespace MathlibExt.GroupTheory.CentralExtensionWanted

/-!
Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
pp. 50–51, https://www.jmilne.org/math/CourseNotes/GT.pdf.

A group extension `S : GroupExtension N E G` is central when
`S.inl.range ≤ Subgroup.center E`. Since `S.inl` is injective and the center is abelian, the
kernel `N` of a central extension is abelian. The page also gives a semidirect-product example
(central exactly when the action is trivial and `N` is abelian); that characterization is an
example, not part of this statement, and is left for a separate page.
-/

/-- **Central extension.** A group extension `1 → N → E → G → 1` is *central* when the image
`ι(N)` of the inclusion `ι : N → E` is contained in the center `Z(E)` of `E`. -/
def IsCentral {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) : Prop :=
  S.inl.range ≤ Subgroup.center E

/-- **A central extension has abelian kernel.** Let `1 → N → E → G → 1` be a central group
extension. Since the inclusion `N → E` is injective and the center `Z(E)` is abelian, the kernel
`N` is abelian.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
pp. 50–51, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted central_extension_abelian_kernel {N E G : Type*} [Group N] [Group E]
    [Group G] (S : GroupExtension N E G) (h : IsCentral S) : IsMulCommutative N

end MathlibExt.GroupTheory.CentralExtensionWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Central extension

A group extension `1 → N → E → G → 1` is central when the image of `N` lies in
the center of `E`. The wanted theorem says that such an extension has abelian kernel.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.CentralExtension

@[expose] public section

namespace MathlibExt.GroupTheory.CentralExtensionWanted

/-!
A group extension `S : GroupExtension N E G` is central when
`S.inl.range ≤ Subgroup.center E` (J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3,
"Extensions of groups", p. 50, https://www.jmilne.org/math/CourseNotes/GT.pdf). The wanted
theorem `central_extension_abelian_kernel` says that the kernel `N` of a central extension is
commutative.
-/

/-- **A central extension has abelian kernel.** If `1 → N → E → G → 1` is a central group
extension, then `N` is commutative. -/
public theorem_wanted central_extension_abelian_kernel {N E G : Type*} [Group N] [Group E]
    [Group G] (S : GroupExtension N E G) (h : S.IsCentral) : IsMulCommutative N

end MathlibExt.GroupTheory.CentralExtensionWanted

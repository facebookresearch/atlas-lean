/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Central extension

The canonical predicate `S.IsCentral` says that the kernel of the projection
is contained in the center of the total group. Exactness identifies that
kernel with the image of the inclusion, giving the equivalent image formulation.
The wanted theorem says that such an extension has abelian kernel.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.CentralExtension

@[expose] public section

namespace MathlibExt.GroupTheory.CentralExtensionWanted

/-!
For `S : GroupExtension N E G`, the imported predicate `GroupExtension.IsCentral S`
is `S.rightHom.ker ≤ Subgroup.center E`. The exactness identity
`S.range_inl_eq_ker_rightHom` makes this equivalent to
`S.inl.range ≤ Subgroup.center E`. The wanted theorem
`central_extension_abelian_kernel` states that `N` is commutative.

References: C. A. Weibel, *The K-book*, Chapter III, Definition 5.3.1;
J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 3, "Extensions of groups".
-/

/-- **A central extension has abelian kernel.** If `1 → N → E → G → 1` is a central group
extension, then `N` is commutative. -/
public theorem_wanted central_extension_abelian_kernel {N E G : Type*} [Group N] [Group E]
    [Group G] (S : GroupExtension N E G) (h : S.IsCentral) : IsMulCommutative N

end MathlibExt.GroupTheory.CentralExtensionWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralExtension

/-!
# Tests for central extensions

For a central group extension, these corollaries show that powers distribute over products
in the kernel and that conjugation by the included kernel acts trivially on the kernel.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
p. 50, https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.CentralExtension

open MathlibExt.GroupTheory.CentralExtensionWanted

example {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (h : IsCentral S) (a b : N) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n := by
  have hc := isMulCommutative_iff.mp (central_extension_abelian_kernel S h)
  exact Commute.mul_pow (hc a b) n

example {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (h : IsCentral S) (a b : N) :
    S.conjAct (S.inl a) b = b := by
  have hc := isMulCommutative_iff.mp (central_extension_abelian_kernel S h)
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← map_mul, hc a b, map_mul, mul_inv_cancel_right]

end MathlibExtTest.GroupTheory.CentralExtension

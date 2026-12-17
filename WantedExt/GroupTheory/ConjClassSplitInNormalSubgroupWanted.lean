/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace WantedExt.GroupTheory.ConjClassSplitInNormalSubgroupWanted

/-- Number of `H`-conjugacy classes in a `G`-class contained in a normal subgroup: let `H` be a
normal subgroup of a finite group `G`, let `K` be a `G`-conjugacy class (`∃ g, K = conjClass g`)
with `K ⊆ H`, and let `x ∈ K`. The `H`-conjugacy classes in `K` (sets of `H`-conjugates
`{z | ∃ h : H, h * y * h⁻¹ = z}` for `y ∈ K`) have equal size (`ENat.card`), and their number
(`ENat.card` of the type of distinct such classes) is `[G : H * C_G(x)]`, where `C_G(x)` is
`Subgroup.centralizer {x}` and `H * C_G(x)` is `H ⊔ C_G(x)` (whose coercion is the set product
by `Subgroup.mul_normal`).

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 4, Exercise 4-11, p. 74;
solution in Appendix B, p. 130, using the tower law (Proposition 1.31, p. 18). -/
public theorem_wanted conjClassSplitInNormalSubgroup {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [H.Normal] (K : Finset G) (x : G)
    (hKclass : ∃ g : G, K = BurnsidePaqb.conjClass g)
    (hxK : x ∈ K)
    (hKH : ∀ y ∈ K, y ∈ H) :
    (∀ y1 ∈ K, ∀ y2 ∈ K,
      ENat.card { z : G // ∃ h : H, (h : G) * y1 * (h : G)⁻¹ = z } =
      ENat.card { z : G // ∃ h : H, (h : G) * y2 * (h : G)⁻¹ = z }) ∧
    ENat.card { C : Set G // ∃ y ∈ K, C = { z : G | ∃ h : H, (h : G) * y * (h : G)⁻¹ = z } } =
      ↑((H ⊔ Subgroup.centralizer {x}).index)

end WantedExt.GroupTheory.ConjClassSplitInNormalSubgroupWanted

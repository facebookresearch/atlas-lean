/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fusion in the center of a Sylow subgroup

Let `p` be prime and `P` a Sylow `p`-subgroup of a finite group `G`. If `X` is a
nonempty subset of the center `Z(P)` and `g ∈ G` satisfies `g⁻¹Xg ⊆ Z(P)`, then
there is `n ∈ N_G(P)` with `n⁻¹xn = g⁻¹xg` for every `x ∈ X`: the normalizer of
`P` controls fusion in `Z(P)`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Sylow

@[expose] public section

namespace MathlibExt.GroupTheory.FusionCenterSylowWanted

/-- **Fusion in the center of a Sylow subgroup** (Burnside). Let `p` be prime and `P` a Sylow
`p`-subgroup of a finite group `G`. If `X` is a nonempty subset of the center of `P` (viewed
as a set of `G`) and `g ∈ G` satisfies `g⁻¹ * x * g ∈ Z(P)` for every `x ∈ X`, then there is
`n` in the normalizer of `P` with `n⁻¹ * x * n = g⁻¹ * x * g` for every `x ∈ X`.

Source: David A. Craven, Finite Group Theory, Hilary Term 2012, §1.3, Proposition 1.18, p. 13,
https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf. -/
public theorem_wanted fusion_center_sylow {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact (Nat.Prime p)] (P : Sylow p G)
    (X : Set G) (hX : X.Nonempty)
    (hXZ : X ⊆ (Subtype.val : ↥(P.toSubgroup) → G) '' ↑(Subgroup.center ↥(P.toSubgroup)))
    (g : G)
    (hg : ∀ x ∈ X, g⁻¹ * x * g ∈ (Subtype.val : ↥(P.toSubgroup) →
      G) '' ↑(Subgroup.center ↥(P.toSubgroup))) :
    ∃ n ∈ Subgroup.normalizer (↑P : Set G), ∀ x ∈ X, n⁻¹ * x * n = g⁻¹ * x * g

end MathlibExt.GroupTheory.FusionCenterSylowWanted

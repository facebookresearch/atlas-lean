/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SubgroupConjugates
public import MathlibExt.GroupTheory.PolynormalParanormalSubgroupKourovka14Problem50

@[expose] public section

namespace MathlibExt.GroupTheory.SubgroupConjugatesWanted

open MathlibExt.GroupTheory.PolynormalParanormalSubgroupKourovka14Problem50Wanted

/-- Left cosets of the normalizer of a subgroup `H` correspond bijectively to its conjugates,
with `g N_G(H)` sent to `g H g⁻¹ = conjSubgroup H g⁻¹`. If the left coset space is finite,
the conjugate set is finite and has cardinality `[G : N_G(H)]`. If `G` is finite, this number
divides its order.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 4, Corollary 4.8 and
Example 4.6, and Chapter 1, Theorem 1.26 (Lagrange),
https://www.jmilne.org/math/CourseNotes/GT.pdf; the mathlib Community, *mathlib4*, revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Subgroup.index_dvd_card` in
`Mathlib.GroupTheory.Index`. -/
public theorem_wanted normalizerCosetsEquivConjugates (G : Type*) [Group G] (H : Subgroup G) :
    (∃ e : (G ⧸ Subgroup.normalizer (H : Set G)) ≃ H.conjugateSubgroups,
      ∀ g : G, (e (QuotientGroup.mk g) : Subgroup G) = conjSubgroup H g⁻¹) ∧
    (Finite (G ⧸ Subgroup.normalizer (H : Set G)) →
      Finite H.conjugateSubgroups ∧
        Nat.card H.conjugateSubgroups = (Subgroup.normalizer (H : Set G)).index) ∧
    (Finite G → Nat.card H.conjugateSubgroups ∣ Nat.card G)

end MathlibExt.GroupTheory.SubgroupConjugatesWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Sylow

@[expose] public section

namespace MathlibExt.GroupTheory.SylowNormalizerOvergroupWanted

/-- **Subgroups containing the normalizer of a Sylow subgroup are self-normalizing.**
Let `G` be a finite group, `p` a prime, `P` a Sylow `p`-subgroup of `G`, and `H` a subgroup
of `G` containing `N_G(P)`. Then `N_G(H) = H`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Lemma 6.19, p. 95,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted normalizer_eq_self_of_sylow_normalizer_le
    (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) (H : Subgroup G) (h : Subgroup.normalizer (P : Set G) ≤ H) :
    Subgroup.normalizer (H : Set G) = H

end MathlibExt.GroupTheory.SylowNormalizerOvergroupWanted

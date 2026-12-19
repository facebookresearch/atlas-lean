/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub

@[expose] public section

namespace MathlibExt.Logic.MultisetExtensionWanted

universe u

/-- **Multiset extension.** Let `M` be nonempty and `r` a binary relation on `M`, so `(M, r)`
is an abstract reduction system. Finite multisets over `M` are `Multiset M`. The multiset
extension `rel` of `r` satisfies, for all `S₁ S₂`, `rel S₁ S₂ ↔ ∃ X Y, ∅ ≠ X ∧ X ≤ S₁ ∧
S₂ = (S₁ - X) + Y ∧ ∀ y ∈ Y, ∃ x ∈ X, r x y`: `S₂` comes from `S₁` by replacing the
nonempty part `X` with `Y` whose elements are each below some removed element. Here `+` is
multiset sum, `-` is truncated difference, and `≤` is pointwise `≤` on counts; this differs
from Mathlib's `∪` (max) and `⊆` (support). `DecidableEq M` is needed for `-`.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, Section 1.4, pp. 8–9
(multisets over a set and the multiset extension for `(M, ≻)`), with Section 1.2, p. 3, for
abstract reduction systems on a nonempty set,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. The extension is due to
N. Dershowitz and Z. Manna (1979). -/
public def_wanted multisetExtension
    (M : Type u) [Nonempty M] [DecidableEq M] (r : M → M → Prop) :
    { rel : Multiset M → Multiset M → Prop //
      ∀ S1 S2 : Multiset M,
        rel S1 S2 ↔
          ∃ X Y : Multiset M,
            ∅ ≠ X ∧ X ≤ S1 ∧ S2 = (S1 - X) + Y ∧
              ∀ y ∈ Y, ∃ x ∈ X, r x y }

end MathlibExt.Logic.MultisetExtensionWanted

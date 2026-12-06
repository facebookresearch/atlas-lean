/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.PCP
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Stream.Defs

@[expose] public section

namespace Cslib.Decidability.Post.InfinitePostCorrespondenceWanted

abbrev Instance (A B : Type*) :=
  (FreeMonoid A →* FreeMonoid B) × (FreeMonoid A →* FreeMonoid B)

/-- One domino per domain letter, retaining repeated image pairs. -/
noncomputable def dominoes (A B : Type*) [Fintype A] (I : Instance A B) :
    List (Domino B) :=
  (Fintype.elems (α := A)).toList.map fun a ↦
    ((I.1 (FreeMonoid.of a)).toList, (I.2 (FreeMonoid.of a)).toList)

/-- Data and defining properties of the infinite Post correspondence problem. -/
structure Specification (A B : Type*) [Fintype A] where
  instanceSize : Instance A B → ℕ
  comparable : List B → List B → Prop
  finiteSolution : Instance A B → FreeMonoid A → Prop
  infiniteSolution : Instance A B → Stream' A → Prop
  problem : Instance A B → Prop
  ultimatelyPeriodic : Stream' A → Prop
  instanceSize_eq_card (I : Instance A B) : instanceSize I = Fintype.card A
  instanceSize_eq_length (I : Instance A B) : instanceSize I = (dominoes A B I).length
  comparable_iff (u v : List B) : comparable u v ↔ List.IsPrefix u v ∨ List.IsPrefix v u
  finiteSolution_iff (I : Instance A B) (w : FreeMonoid A) :
    finiteSolution I w ↔ w ≠ 1 ∧ I.1 w = I.2 w
  pcp_iff (I : Instance A B) :
    PCP (dominoes A B I) ↔ ∃ w : FreeMonoid A, finiteSolution I w
  infiniteSolution_iff (I : Instance A B) (ω : Stream' A) :
    infiniteSolution I ω ↔ ∀ n : ℕ,
      comparable (I.1 (FreeMonoid.ofList (ω.take n))).toList
        (I.2 (FreeMonoid.ofList (ω.take n))).toList
  problem_iff (I : Instance A B) : problem I ↔ ∃ ω : Stream' A, infiniteSolution I ω
  ultimatelyPeriodic_iff (ω : Stream' A) :
    ultimatelyPeriodic ω ↔ ∃ (u v : List A) (hv : v ≠ []),
      ω = Stream'.appendStream' u (Stream'.cycle v hv)

/-- **The infinite Post correspondence problem.** For finite alphabets `A` and `B`,
provide the predicates and instance size specified above: finite solutions are nonempty
words with equal morphism images; infinite solutions have comparable images at every
finite prefix, and the problem asks whether such an infinite solution exists.
The indexed domino list has size `|A|` and its finite solvability is the existing `PCP`.
Ultimately periodic words have the form `u v v …` with `v` nonempty.
Erasing morphisms are allowed, including letters with both images empty; no output
length divergence is required.

Source: V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem
for instances of size 9", RAIRO – Theoretical Informatics and Applications 40(4)
(2006), 551–557, Section 1, doi:10.1051/ita:2006039.
https://www.numdam.org/item/10.1051/ita:2006039.pdf
-/
public def_wanted infinite_post_correspondence_problem (A B : Type*)
    [Fintype A] [Fintype B] : Specification A B

end Cslib.Decidability.Post.InfinitePostCorrespondenceWanted

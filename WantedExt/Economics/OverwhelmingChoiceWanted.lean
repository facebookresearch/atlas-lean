/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Defs.Unbundled

@[expose] public section

namespace WantedExt.Economics.OverwhelmingChoiceWanted

abbrev Menu (X : Type*) := {S : Set X // S.Nonempty}

def IsCompetitionFilter (X : Type*) (Γ : Menu X → Menu X) : Prop :=
  (∀ S : Menu X, (Γ S).val ⊆ S.val) ∧
    ∀ (S T : Menu X) (x : X),
      x ∈ S.val → S.val ⊆ T.val → x ∈ (Γ T).val → x ∈ (Γ S).val

def SatisfiesWarpCO (X : Type*) (c : Menu X → X) : Prop :=
  ∀ S : Menu X, ∃ b : X, b ∈ S.val ∧
    ∀ T : Menu X, b ∈ T.val → c T ∈ S.val →
      (∃ T' : Menu X, T.val ⊆ T'.val ∧ c T' = b) → c T = b

def IsOverwhelmingChoice (X : Type*) (c : Menu X → X) : Prop :=
  ∃ (succ : X → X → Prop) (Γ : Menu X → Menu X),
    IsStrictTotalOrder X succ ∧ IsCompetitionFilter X Γ ∧
      ∀ S : Menu X, c S ∈ (Γ S).val ∧
        ∀ x : X, x ∈ (Γ S).val → x ≠ c S → succ (c S) x

/-- **WARP under choice overload characterizes overwhelming choice.** Let `X` be finite
and nonempty, with menus all its nonempty subsets, and let `c` select an element of every menu.
Then `c` satisfies WARP-CO if and only if it is an overwhelming choice.

WARP-CO requires that every menu `S` contain an element `b` such that, for every menu `T`
containing `b`, if `c T` belongs to `S` and some superset `T'` of `T` selects `b`, then `c T = b`.
Overwhelming choice means that there exist a strict linear preference order `succ` and a
competition filter `Γ` for which `c S` belongs to `Γ S` and is preferred to every distinct
member of `Γ S`. Here `succ x y` means that `x` is preferred to `y`. A competition filter
assigns a nonempty subset `Γ S` of each menu `S`, and satisfies contraction: if `x ∈ S`,
`S ⊆ T`, and `x ∈ Γ T`, then `x ∈ Γ S`.

Source: J. S. Lleras, Y. Masatlioglu, D. Nakajima and E. Y. Ozbay,
"When more is less: limited consideration", Journal of Economic Theory 170 (2017), 70–85,
Section 2, Theorem 1, pp. 74–76, https://doi.org/10.1016/j.jet.2017.04.004. -/
theorem_wanted warpCO_iff_overwhelmingChoice (X : Type*) [Finite X] [Nonempty X]
    (c : Menu X → X) (hc : ∀ S : Menu X, c S ∈ S.val) :
    SatisfiesWarpCO X c ↔ IsOverwhelmingChoice X c

end WantedExt.Economics.OverwhelmingChoiceWanted

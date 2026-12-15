/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.SLDResolution
public import CSLibExt.Foundations.Unification.Basic
public import Mathlib.ModelTheory.Syntax

/-!
# SLD resolution

Infinite and failed SLD derivations of definite logic programs, and the leftmost selection
rule.
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

universe u v

/-- **Infinite SLD derivations.** A sequence of steps is an infinite SLD derivation of `Q₀` when
every finite prefix of it is an SLD derivation of `Q₀`. -/
def InfiniteDerivation {L : FirstOrder.Language.{u, v}} (P : Set (Clause L))
    (Q₀ : Query L) (d : ℕ → Step L) : Prop :=
  ∀ n, Derivation P Q₀ ((List.range n).map d)

/-- **Failed SLD derivations.** Failure at a selected occurrence means that no applicable fresh
input clause permits another SLD step at that occurrence. -/
def Failed {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L)
    (d : List (Step L)) (selected : Fin (terminal Q₀ d).length) : Prop :=
  Derivation P Q₀ d ∧
    ¬ ∃ s : Step L, s.selected.val = selected.val ∧ Derivation P Q₀ (d ++ [s])

/-- **The leftmost selection rule.** Prolog's rule chooses the leftmost occurrence independently of
the preceding history. -/
def Leftmost {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L)
    (R : SelectionRule P Q₀) : Prop :=
  ∀ d hd hne, (R d hd hne).val = 0

end Cslib.LogicProgramming.SLD

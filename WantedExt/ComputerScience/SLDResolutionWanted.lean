/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logic.SLDResolution
public import CSLibExt.Foundations.Unification.Basic
public import Mathlib.ModelTheory.Syntax

/-!
# SLD resolution

Standardized-apart SLD derivations of definite logic programs and the independence of
history-dependent selection rules.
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

/-- **Independence of the selection rule.** For a definite logic program `P` and finite
ordered query `Q₀`, every successful SLD derivation can be replaced, for any history-dependent
selection rule `R`, by a successful derivation via `R` of the same length and with exactly the
same computed answer substitution restricted to `Var(Q₀)`.

Substitutions use the standard finite-support convention; terms are ordinary first-order
terms with a countably infinite supply of variables. Input clauses are consistently renamed
and standardized apart from the initial query and all earlier input clauses and substitutions.

Source: H. Strass (based on M. Thielscher's slides), *SLD Resolution*, Lecture 3 of
*Foundations of Logic Programming*, TU Dresden, 2026, definitions of SLD derivations and
Theorem 3.33, https://iccl.inf.tu-dresden.de/w/images/b/b2/FLP2026-03.pdf;
J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987. -/
theorem_wanted exists_successful_via_selectionRule (L : FirstOrder.Language.{u, v})
    (P : Set (Clause L)) (Q₀ : Query L) (d : List (Step L)) (h : Successful P Q₀ d) :
    ∀ R : SelectionRule P Q₀, ∃ d' : List (Step L),
      Successful P Q₀ d' ∧ Via P Q₀ R d' ∧ d'.length = d.length ∧
        computedAnswer Q₀ d' = computedAnswer Q₀ d

end Cslib.LogicProgramming.SLD

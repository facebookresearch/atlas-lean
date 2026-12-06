/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.GroupKnapsack

/-!
# Word-input knapsack and exponent equations
-/

@[expose] public section

namespace MathlibExt.GroupTheory.KnapsackProblemWanted

/-- Interpret a word in generators from `X`, with `false` marking an inverse. -/
def wordValue {G : Type*} [Group G] {X : Set G} (w : List (X × Bool)) : G :=
  FreeGroup.lift (fun a : X => a.val) (FreeGroup.mk w)

/-- Interpret the word-valued constants and bases of an exponent equation. -/
def interpretFactor {G : Type*} [Group G] {X : Set G} :
    GroupKnapsack.ExponentFactor (List (X × Bool)) ℕ → GroupKnapsack.ExponentFactor G ℕ
  | .const w => .const (wordValue w)
  | .pow w i => .pow (wordValue w) i

/-- **Knapsack and exponent equations for a finitely generated group.** Fix a finite generating
set `X` of `G`. Natural and integer knapsack take any finite sequence of words and a target word
over `X` and its inverses, and ask whether their ordered power product equals the target.
Exponent equations take a finite system of words with constant and powered factors, and ask
whether one natural-number assignment makes every equation equal to the identity. Variable
indices may repeat within and across equations. The usual form
`h₀ * g₁ ^ x₁ * h₁ * ... * gₙ ^ xₙ * hₙ = 1` is represented by alternating constant and powered
factors. No solvable-word-problem hypothesis or decidability assertion is part of the definition.

Sources: P. Bergsträßer, M. Ganardi and G. Zetzsche, *A characterization of wreath products where
knapsack is decidable*, STACS 2021, LIPIcs 187, article 11, §2, arXiv:2101.06132v1,
https://doi.org/10.4230/LIPIcs.STACS.2021.11; A. Mishchenko and A. Treier, *Knapsack problem for
nilpotent groups*, Groups Complexity Cryptology 9 (2017), no. 1, introduction,
arXiv:1606.08584v1, https://doi.org/10.1515/gcc-2017-0006. -/
theorem_wanted knapsackProblem_spec {G : Type*} [Group G] (X : Set G)
    (hX : X.Finite) (hgen : Subgroup.closure X = ⊤) :
    (∀ (n : ℕ) (bases : Fin n → List (X × Bool)) (target : List (X × Bool)),
      GroupKnapsack.NatSolvable (fun i => wordValue (bases i)) (wordValue target) ↔
        ∃ x : Fin n → ℕ,
          (List.ofFn fun i => wordValue (bases i) ^ x i).prod = wordValue target) ∧
    (∀ (n : ℕ) (bases : Fin n → List (X × Bool)) (target : List (X × Bool)),
      GroupKnapsack.IntSolvable (fun i => wordValue (bases i)) (wordValue target) ↔
        ∃ x : Fin n → ℤ,
          (List.ofFn fun i => wordValue (bases i) ^ x i).prod = wordValue target) ∧
    (∀ equations : List (List (GroupKnapsack.ExponentFactor (List (X × Bool)) ℕ)),
      GroupKnapsack.ExponentSystemSolvable
          (equations.map fun equation => equation.map interpretFactor) ↔
        ∃ x : ℕ → ℕ, ∀ equation ∈ equations,
          (equation.map fun factor =>
            match factor with
            | .const w => wordValue w
            | .pow w i => wordValue w ^ x i).prod = 1)

end MathlibExt.GroupTheory.KnapsackProblemWanted

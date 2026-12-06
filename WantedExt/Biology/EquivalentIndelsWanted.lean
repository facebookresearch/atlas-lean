/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.OfFn
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit

/-! # Equivalent indels and Universal Positioning System coordinates -/

@[expose] public section

namespace WantedExt.Biology.EquivalentIndelsWanted

/-- An indel call with a pattern of length `n`; validity requires `n > 0`. -/
structure IndelCall (α : Type*) (n : ℕ) where
  /-- `true` for insertion and `false` for deletion. -/
  isInsertion : Bool
  /-- Number of reference symbols preceding the indel. -/
  position : ℕ
  /-- The inserted or deleted symbols, in sequence order. -/
  pattern : Fin n → α

/-- A nonempty indel within the reference; deletion must match the entire removed block.
Insertion positions range from `0` through `R.length`, inclusive. -/
def IsValid {α : Type*} {n : ℕ} (R : List α) (c : IndelCall α n) : Prop :=
  0 < n ∧ c.position ≤ R.length ∧
    (if c.isInsertion then True else
      c.position + n ≤ R.length ∧
        (R.drop c.position).take n = List.ofFn c.pattern)

/-- Alternate sequence produced by a call; the biological interpretation requires `IsValid`. -/
def alternate {α : Type*} {n : ℕ} (R : List α) (c : IndelCall α n) : List α :=
  if c.isInsertion then
    R.take c.position ++ List.ofFn c.pattern ++ R.drop c.position
  else
    R.take c.position ++ R.drop (c.position + n)

/-- Valid calls of the same type and length producing the same alternate sequence. -/
def Equivalent {α : Type*} {n m : ℕ} (R : List α)
    (c₁ : IndelCall α n) (c₂ : IndelCall α m) : Prop :=
  IsValid R c₁ ∧ IsValid R c₂ ∧ c₁.isInsertion = c₂.isInsertion ∧
    n = m ∧ alternate R c₁ = alternate R c₂

/-- A UPS interval contains exactly all equivalent positions and records an equivalent
pattern at its left endpoint, relative to the same reference. -/
def IsUPSCoordinate {α : Type*} {n : ℕ} (R : List α) (c : IndelCall α n)
    (left right : ℕ) (pattern : Fin n → α) : Prop :=
  left ≤ right ∧ Equivalent R c ⟨c.isInsertion, left, pattern⟩ ∧
    ∀ q : ℕ, (∃ d : Fin n → α, Equivalent R c ⟨c.isInsertion, q, d⟩) ↔
      left ≤ q ∧ q ≤ right

/-- Equivalent nonempty indels in a finite reference sequence occupy one maximal contiguous
region. Their strings are cyclic permutations: equivalent strings have the form `u ++ v`
and `v ++ u`. Every intermediate position admits an equivalent rotation of the left-end
pattern. The maximal endpoints and left-end pattern are unique, giving a canonical UPS
coordinate. Two calls on the same reference represent the same variant exactly when their
types, UPS intervals and left-end strings agree, regardless of their reported alignments.

The alphabet is arbitrary; repeated symbols and coincident rotations are allowed.
Positions count preceding reference symbols, including both insertion boundaries. Deletions
must be wholly in bounds and match the reference block, and all indel lengths are positive.

Sources: M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning
System for Indels", Scientific Reports 7 (2017), Theorem 1 and the UPS-indel algorithm,
https://doi.org/10.1038/s41598-017-14400-1.
R. C. Lyndon and M.-P. Schützenberger, "The equation a^M = b^N c^P in a free group",
Michigan Mathematical Journal 9 (1962), 289–298, https://doi.org/10.1307/mmj/1028998766. -/
public theorem_wanted equivalentIndels_cyclicPermutations {α : Type*} (R : List α) :
    (∀ (n : ℕ) (c : IndelCall α n), IsValid R c →
      ∃ left right : ℕ, ∃ dLeft : Fin n → α,
        IsUPSCoordinate R c left right dLeft ∧
        (∀ q : ℕ, left ≤ q → q ≤ right →
          ∃ d : Fin n → α, Equivalent R c ⟨c.isInsertion, q, d⟩ ∧
            d ∈ MetaMathlibExt.tupleRotationOrbit dLeft) ∧
        (∀ (left' right' : ℕ) (dLeft' : Fin n → α),
          IsUPSCoordinate R c left' right' dLeft' →
            left' = left ∧ right' = right ∧ dLeft' = dLeft)) ∧
    (∀ (n : ℕ) (c₁ c₂ : IndelCall α n), Equivalent R c₁ c₂ →
      c₂.pattern ∈ MetaMathlibExt.tupleRotationOrbit c₁.pattern ∧
        ∃ u v : List α, List.ofFn c₁.pattern = u ++ v ∧
          List.ofFn c₂.pattern = v ++ u) ∧
    (∀ (n m : ℕ) (c₁ : IndelCall α n) (c₂ : IndelCall α m)
        (left₁ right₁ left₂ right₂ : ℕ) (dLeft₁ : Fin n → α) (dLeft₂ : Fin m → α),
      IsUPSCoordinate R c₁ left₁ right₁ dLeft₁ →
      IsUPSCoordinate R c₂ left₂ right₂ dLeft₂ →
        (Equivalent R c₁ c₂ ↔ c₁.isInsertion = c₂.isInsertion ∧
          left₁ = left₂ ∧ right₁ = right₂ ∧ List.ofFn dLeft₁ = List.ofFn dLeft₂))

end WantedExt.Biology.EquivalentIndelsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax

/-!
# General and uniform one-dimensional fragments

These fragments use equality-free relational atoms. An existential block must leave at most
one free variable in its matrix. The matrix may combine relational atoms with already formed
fragment formulas. In the uniform fragment, its exposed relation atoms of arity at least two
must all mention the same set of variables. Boolean combinations outside a block need not
share a free variable.

See Hella and Kuusisto, [*One-dimensional fragment of first-order logic*]
(https://arxiv.org/abs/1404.4004v1), Sections 3 and 5.
-/

@[expose] public section

namespace FirstOrder.Language.Formula

universe u v w

variable {L : Language.{u, v}} {α : Type w} {n : ℕ}

/-- Existentially bind the named variables in `bound` using Mathlib's finite block quantifier.
The empty block leaves the formula unchanged. -/
noncomputable def existsBlock [DecidableEq α] (bound : Finset α) (φ : L.Formula α) :
    L.Formula α :=
  if bound = ∅ then φ
  else iExs (↥bound) (φ.relabel fun x ↦ if hx : x ∈ bound then .inr ⟨x, hx⟩ else .inl x)

/-- A relation applied directly to named variables, with no functions or equality. -/
def relationAtom (r : L.Relations n) (xs : Fin n → α) : L.Formula α :=
  r.formula fun j ↦ Term.var (xs j)

/-- In a uniform matrix, an exposed atom of arity at least two must use precisely `support`. -/
def HasUniformSupport [DecidableEq α] (uniform : Bool) (support : Finset α) (xs : Fin n → α) :
    Prop :=
  uniform = true → 2 ≤ n → Finset.univ.image xs = support

mutual

/-- Membership in the general (`uniform = false`) or uniform (`uniform = true`)
one-dimensional fragment. The block rule bounds the free variables left by that block. -/
inductive IsOneDimensional [DecidableEq α] (uniform : Bool) : L.Formula α → Prop
  | unary (r : L.Relations 1) (x : α) : IsOneDimensional uniform (relationAtom r (fun _ ↦ x))
  | falsum : IsOneDimensional uniform (⊥ : L.Formula α)
  | neg {φ : L.Formula α} : IsOneDimensional uniform φ → IsOneDimensional uniform φ.not
  | conj {φ ψ : L.Formula α} :
      IsOneDimensional uniform φ → IsOneDimensional uniform ψ → IsOneDimensional uniform (φ ⊓ ψ)
  | block {φ : L.Formula α} (bound support : Finset α) :
      IsOneDimensionalMatrix uniform support φ → (φ.freeVarFinset \ bound).card ≤ 1 →
      IsOneDimensional uniform (existsBlock bound φ)

/-- A Boolean combination of admitted fragment formulas and exposed relational atoms.
Only exposed relation atoms are tested for uniformity, not atoms inside admitted formulas. -/
inductive IsOneDimensionalMatrix [DecidableEq α] (uniform : Bool) :
    Finset α → L.Formula α → Prop
  | fragment {support : Finset α} {φ : L.Formula α} : IsOneDimensional uniform φ →
      IsOneDimensionalMatrix uniform support φ
  | atom {support : Finset α} {n : ℕ} (r : L.Relations n) (xs : Fin n → α) :
      HasUniformSupport uniform support xs →
      IsOneDimensionalMatrix uniform support (relationAtom r xs)
  | neg {support : Finset α} {φ : L.Formula α} : IsOneDimensionalMatrix uniform support φ →
      IsOneDimensionalMatrix uniform support φ.not
  | conj {support : Finset α} {φ ψ : L.Formula α} : IsOneDimensionalMatrix uniform support φ →
      IsOneDimensionalMatrix uniform support ψ → IsOneDimensionalMatrix uniform support (φ ⊓ ψ)
  | disj {support : Finset α} {φ ψ : L.Formula α} : IsOneDimensionalMatrix uniform support φ →
      IsOneDimensionalMatrix uniform support ψ → IsOneDimensionalMatrix uniform support (φ ⊔ ψ)
  | implies {support : Finset α} {φ ψ : L.Formula α} : IsOneDimensionalMatrix uniform support φ →
      IsOneDimensionalMatrix uniform support ψ → IsOneDimensionalMatrix uniform support (φ.imp ψ)

end

end FirstOrder.Language.Formula

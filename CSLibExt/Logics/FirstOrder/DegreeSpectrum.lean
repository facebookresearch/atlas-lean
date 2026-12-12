/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Degrees
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Semantics

/-!
# Degree spectrum of a countable structure

The spectrum consists of oracles computing the atomic diagram of *some* isomorphic presentation
on `ℕ`, not just those with degree equal to that of a particular presentation. Syntax is numbered
independently of the structure. Constants are nullary function symbols.

Source: A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, Definitions I.1,
I.2, and V.1 (June 25, 2019 draft, pp. 1–2 and 67).
-/

@[expose] public section

namespace Cslib.ComputableModelTheory

open FirstOrder FirstOrder.Language Cslib.Decidability
open scoped FirstOrder Computability

/-- A numbering of symbols with decidable valid codes and computable arity. An initial-segment
numbering, finite or infinite, is the usual special case. -/
structure SymbolNumbering (S : ℕ → Type*) where
  coding : Primcodable (Σ n, S n)
  arity_computable : letI := coding; Computable (fun s : Σ n, S n ↦ s.1)

/-- Fix numberings of the function and relation symbols of a first-order language. -/
structure Vocabulary (L : Language) where
  functions : SymbolNumbering L.Functions
  relations : SymbolNumbering L.Relations

variable {L : Language}

/-- An atomic query is either an equation of terms or a relation applied to a tuple of terms
of exactly its arity. The variables are indexed by the natural numbers. -/
abbrev AtomicQuery (L : Language) :=
  (L.Term ℕ × L.Term ℕ) ⊕ (Σ s : (Σ n, L.Relations n), Fin s.1 → L.Term ℕ)

/-- Express a query in Mathlib's first-order formula syntax. -/
def AtomicQuery.formula : AtomicQuery L → L.Formula ℕ
  | .inl (t, u) => t.equal u
  | .inr ⟨⟨_, r⟩, ts⟩ => r.formula ts

/-- Decode the standard disjoint-sum, term and tuple codes for atomic syntax. Unused numbers
repeat the harmless query `x₀ = x₀`, making the enumeration total. -/
def Vocabulary.queryAt (V : Vocabulary L) (i : ℕ) : AtomicQuery L :=
  letI := V.functions.coding
  letI := V.relations.coding
  (Encodable.decode (α := AtomicQuery L) i).getD (.inl (.var 0, .var 0))

/-- The fixed enumeration includes every equation and every relation query. -/
theorem Vocabulary.queryAt_surjective (V : Vocabulary L) : Function.Surjective V.queryAt := by
  let _ := V.functions.coding
  let _ := V.relations.coding
  intro q
  exact ⟨Encodable.encode q, by simp [Vocabulary.queryAt]⟩

/-- The set of indices of true atomic queries in the presentation `N` on `ℕ`. Each variable
`xⱼ` is assigned `j`; validity under all assignments is not being tested. -/
def atomicDiagram (V : Vocabulary L) (N : L.Structure ℕ) (i : ℕ) : Prop :=
  (V.queryAt i).formula.Realize (id : ℕ → ℕ)

/-- The degree of a particular presentation, as opposed to the spectrum of its isomorphism type. -/
noncomputable def presentationDegree (V : Vocabulary L) (N : L.Structure ℕ) : TuringDegree :=
  turingDegreeOf (atomicDiagram V N)

/-- The degree spectrum of a structure is the set of oracles computing a copy on `ℕ`. In
particular a structure with no presentation on `ℕ` supplies no witness. -/
def degreeSpectrum (V : Vocabulary L) (M : Type*) [L.Structure M] : Set (ℕ → Prop) :=
  {X | ∃ N : L.Structure ℕ, Nonempty (M ≃[L] ℕ) ∧ TuringReduciblePred (atomicDiagram V N) X}

/-- The degree spectrum is upward closed under Turing reducibility. -/
theorem mem_degreeSpectrum_of_reduces {V : Vocabulary L} {M : Type*} [L.Structure M]
    {X Y : ℕ → Prop} (hX : X ∈ degreeSpectrum V M) (hXY : TuringReduciblePred X Y) :
    Y ∈ degreeSpectrum V M := by
  obtain ⟨N, e, h⟩ := hX
  exact ⟨N, e, turingReduciblePred_trans h hXY⟩

/-- Replacing the original structure by an isomorphic one leaves the spectrum unchanged. -/
theorem degreeSpectrum_congr (V : Vocabulary L) {M M' : Type*} [L.Structure M] [L.Structure M']
    (e : M ≃[L] M') : degreeSpectrum V M = degreeSpectrum V M' := by
  ext X
  constructor
  · rintro ⟨N, ⟨f⟩, h⟩
    exact ⟨N, ⟨f.comp e.symm⟩, h⟩
  · rintro ⟨N, ⟨f⟩, h⟩
    exact ⟨N, ⟨f.comp e⟩, h⟩

/-- The spectrum contains a computable oracle exactly when there is a computable copy. -/
theorem exists_computable_mem_iff (V : Vocabulary L) (M : Type*) [L.Structure M] :
    (∃ X ∈ degreeSpectrum V M, ComputablePred X) ↔
      ∃ N : L.Structure ℕ, Nonempty (M ≃[L] ℕ) ∧ ComputablePred (atomicDiagram V N) := by
  constructor
  · rintro ⟨X, ⟨N, e, h⟩, hX⟩
    exact ⟨N, e, Cslib.Decidability.ComputablePred.of_turingReducible h hX⟩
  · rintro ⟨N, e, h⟩
    exact ⟨atomicDiagram V N, ⟨N, e, turingReduciblePred_refl _⟩, h⟩

/-- If a computable copy exists, every oracle computes a copy. -/
theorem degreeSpectrum_eq_univ_of_computable_copy (V : Vocabulary L) (M : Type*) [L.Structure M]
    (N : L.Structure ℕ) (e : M ≃[L] ℕ) (hN : ComputablePred (atomicDiagram V N)) :
    degreeSpectrum V M = Set.univ := by
  apply Set.eq_univ_of_forall
  intro X
  exact ⟨N, ⟨e⟩, (computablePred_iff_partrec_charFun.mp hN).turingReducible⟩

end Cslib.ComputableModelTheory

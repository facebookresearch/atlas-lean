/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.MarkovRandomField
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite relational Markov logic networks

First-order grounding semantics and Gibbs factorization of the resulting distribution.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.MarkovLogicNetwork

/-- A relational vocabulary with one symbol for each predicate and its specified arity. -/
def relationalLanguage {R : Type*} (arity : R → ℕ) : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun n => {r : R // arity r = n}

/-- Ground predicate atoms over the named domain. -/
abbrev Atom (C R : Type*) (arity : R → ℕ) := Σ r : R, Fin (arity r) → C

/-- The relational structure determined by a Boolean world. -/
@[instance_reducible]
def worldStructure {C R : Type*} (arity : R → ℕ) (x : Atom C R arity → Bool) :
    (relationalLanguage arity).Structure C where
  funMap := fun f => Empty.elim f
  RelMap := fun r cs => x ⟨r.1, fun j => cs (Fin.cast r.2 j)⟩ = true

/-- Add one constant name for every domain element, interpreted as that element. -/
@[instance_reducible]
def namedStructure {C R : Type*} (arity : R → ℕ) (x : Atom C R arity → Bool) :
    ((relationalLanguage arity).withConstants C).Structure C :=
  letI := worldStructure arity x
  inferInstance

/-- Evaluate a term using the fixed interpretation of the named constants. -/
def termValue {C R α : Type*} (arity : R → ℕ) (v : α → C)
    (t : ((relationalLanguage arity).withConstants C).Term α) : C :=
  letI := namedStructure (C := C) arity (fun _ => false)
  t.realize v

/-- Syntactically occurring atoms; a quantifier includes every domain instantiation. -/
def atomSupport {C R α : Type*} [Fintype C] [DecidableEq C] [DecidableEq R]
    (arity : R → ℕ) :
    ∀ {n : ℕ}, ((relationalLanguage arity).withConstants C).BoundedFormula α n →
      (α → C) → (Fin n → C) → Finset (Atom C R arity)
  | _, .falsum, _, _ => ∅
  | _, .equal _ _, _, _ => ∅
  | _, .rel r ts, v, xs =>
    r.elim (fun r => {⟨r.1, fun j =>
      termValue arity (Sum.elim v xs) (ts (Fin.cast r.2 j))⟩}) Empty.elim
  | _, .imp φ ψ, v, xs => atomSupport arity φ v xs ∪ atomSupport arity ψ v xs
  | _, .all φ, v, xs => Finset.univ.biUnion fun c => atomSupport arity φ v (Fin.snoc xs c)

/-- The indicator of first-order truth, with all quantifiers ranging over the named domain. -/
noncomputable def indicator {C R α : Type*} (arity : R → ℕ)
    (φ : ((relationalLanguage arity).withConstants C).Formula α)
    (v : α → C) (x : Atom C R arity → Bool) : ℕ := by
  classical
  letI := namedStructure arity x
  exact if φ.Realize v then 1 else 0

/-- Distinct atoms are adjacent precisely when they share a grounding support. -/
def groundGraph {A J : Type*} (S : J → Finset A) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ j, a ∈ S j ∧ b ∈ S j
  symm := ⟨by
    intro a b h
    obtain ⟨hne, j, ha, hb⟩ := h
    exact ⟨hne.symm, j, hb, ha⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- **Finite relational Markov logic networks.** A finite family of first-order formulas with
real log-weights defines a strictly positive normalized log-linear distribution. Its graph is
exactly syntactic co-occurrence, and its grounding potentials give a Gibbs factorization.

The predicate vocabulary is finite, constants name the entire nonempty domain distinctly,
and there are no positive-arity function symbols. `hfree` fixes an ordering of exactly the
free variables: groundings are all tuples, including repeated values and the unique empty
tuple for a closed formula. Quantifiers use the same domain. Grounding factors remain indexed
individually even when their supports coincide; normalization may use the empty clique.

Sources: Richardson and Domingos, *Markov Logic Networks*, Machine Learning 62 (2006),
Definition 4.1; Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment
With Counting Quantifiers*, JAIR 70 (2021), §2.4.1, Eq. (1), doi:10.1613/jair.1.12320;
Van den Broeck et al., *Lifted probabilistic inference by first-order knowledge compilation*,
IJCAI 2011, §3.1, doi:10.5591/978-1-57735-516-8/IJCAI11-363. -/
public theorem_wanted gibbsFactorization_probability
    {C R I : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype R] [DecidableEq R] [Fintype I]
    (arity : R → ℕ) (k : I → ℕ)
    (F : (i : I) → ((relationalLanguage arity).withConstants C).Formula (Fin (k i)))
    (hfree : ∀ i, (F i).freeVarFinset = Finset.univ) (w : I → ℝ) :
    let J := Σ i : I, Fin (k i) → C
    let S : J → Finset (Atom C R arity) := fun j =>
      atomSupport arity (F j.1) j.2 Fin.elim0
    let f : J → (Atom C R arity → Bool) → ℕ := fun j => indicator arity (F j.1) j.2
    let n : I → (Atom C R arity → Bool) → ℕ := fun i x => ∑ v : Fin (k i) → C, f ⟨i, v⟩ x
    let ψ : J → (Atom C R arity → Bool) → ℝ := fun j x => Real.exp (w j.1 * f j x)
    let q : (Atom C R arity → Bool) → ℝ := fun x => Real.exp (∑ i, w i * n i x)
    let Z : ℝ := ∑ x : Atom C R arity → Bool, q x
    let p : (Atom C R arity → Bool) → ℝ := fun x => q x / Z
    let G := groundGraph S
    (Fintype.card (Atom C R arity) = ∑ r, Fintype.card C ^ arity r) ∧
    (Fintype.card (Atom C R arity → Bool) = 2 ^ Fintype.card (Atom C R arity)) ∧
    (∀ i, Fintype.card (Fin (k i) → C) = Fintype.card C ^ k i) ∧
    (∀ j x, f j x = 0 ∨ f j x = 1) ∧
    (∀ i x, n i x = (Finset.univ.filter fun v => indicator arity (F i) v x = 1).card) ∧
    (∀ j x, ψ j x = if f j x = 1 then Real.exp (w j.1) else 1) ∧
    (∀ i, (0 < w i → 1 < Real.exp (w i)) ∧ (w i < 0 → Real.exp (w i) < 1)) ∧
    (∀ x, q x = ∏ j : J, ψ j x) ∧
    0 < Z ∧ (∀ x, 0 < p x) ∧ (∑ x, p x = 1) ∧
    (∀ a b, G.Adj a b ↔ a ≠ b ∧ ∃ j : J, a ∈ S j ∧ b ∈ S j) ∧
    (∀ j, G.IsClique (S j : Set (Atom C R arity))) ∧
    (∀ j, DependsOn (f j) (S j : Set (Atom C R arity))) ∧
    (∀ j, DependsOn (ψ j) (S j : Set (Atom C R arity))) ∧
    (∀ x, p x = (1 / Z) * ∏ j : J, ψ j x) ∧
    GibbsFactorization G p

end Cslib.MachineLearning.GraphicalModels.MarkovLogicNetwork

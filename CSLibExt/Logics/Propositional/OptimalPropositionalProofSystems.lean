/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CookReckhowProperties

@[expose] public section

namespace MathlibExt.Logic.OptimalPropositionalProofSystemsWanted

open MetaMathlibExt (BitstringEncoding)
open Cslib.Complexity
open Cslib.Logic.LegacyPL (Proposition)

def Simulates {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Γ'] [BitstringEncoding Δ]
    {e : Computability.Encoding (Proposition (WithBot ℕ)) Δ}
    (P : PropositionalProofSystem Γ e) (Q : PropositionalProofSystem Γ' e) : Prop :=
  ∃ p : Polynomial ℕ, ∀ π : List Γ', ∃ ρ : List Γ,
    P.prove ρ = Q.prove π ∧ ρ.length ≤ p.eval π.length

/-- **Optimal and p-optimal propositional proof systems.** For a fixed formula encoding `e`
over a finite alphabet `Δ`, this consists of three classes of proof systems on the finite
alphabet `Γ` and a hard-sequence predicate. A system `P` belongs to the first class exactly
when it simulates every propositional proof system `Q` for `e`, to the second exactly when
its underlying Cook–Reckhow system p-simulates every such `Q`, and to the third exactly when
it is polynomially bounded. The quantifiers include every finite proof alphabet and every
canonical bitstring encoding of its symbols, so the proof alphabets of `P` and `Q` may differ.

Simulation means that one natural-coefficient polynomial bounds the length of some `P`-proof
of `Q.prove π` in terms of the length of every `Q`-proof `π`. P-simulation uses the existing
polynomial-time translator preserving conclusions. Polynomial boundedness means that one
natural-coefficient polynomial bounds the length of some `P`-proof of every encoded tautology
in terms of that tautology's length.

The predicate holds of `P` and `φ : ℕ → List Δ` exactly when every `φ n` is an encoded
tautology, a polynomial-time function constructs `φ n` from `List.replicate n true`, and
there is no single natural-coefficient polynomial bounding the length of some `P`-proof
of every `φ n` in terms of `(φ n).length`.

Lengths count symbols; polynomial time uses the canonical bitstring encodings. The tautology
language consists of canonical encodings of formulas over natural-number variables with the
distinguished bottom atom interpreted as false. No efficiency condition is imposed on `e`
itself.

Sources: Olaf Beyersdorff, "On the correspondence between arithmetic theories and
propositional proof systems – a survey", Mathematical Logic Quarterly 55(2), 2009, §3
and §12 (pre-review numbering), https://doi.org/10.1002/malq.200710069;
Pavel Pudlák, "Incompleteness in the finite domain", Bulletin of Symbolic Logic 23(4), 2017,
§5 and §6.1, Definition 9, https://doi.org/10.1017/bsl.2017.32. -/
public def optimalAndPOptimalPropositionalProofSystems
    (Γ Δ : Type) [Fintype Γ] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Δ]
    (e : Computability.Encoding (Proposition (WithBot ℕ)) Δ) :
    { notions :
        (Set (PropositionalProofSystem Γ e) × Set (PropositionalProofSystem Γ e) ×
          Set (PropositionalProofSystem Γ e)) ×
        (PropositionalProofSystem Γ e → (ℕ → List Δ) → Prop) //
      (∀ P, P ∈ notions.1.1 ↔
        ∀ (Γ' : Type) [Fintype Γ'] [BitstringEncoding Γ']
          (Q : PropositionalProofSystem Γ' e), Simulates P Q) ∧
      (∀ P, P ∈ notions.1.2.1 ↔
        ∀ (Γ' : Type) [Fintype Γ'] [BitstringEncoding Γ']
          (Q : PropositionalProofSystem Γ' e),
          P.toCookReckhowSystem.PSimulates Q.toCookReckhowSystem) ∧
      (∀ P, P ∈ notions.1.2.2 ↔ P.toCookReckhowSystem.PolynomiallyBounded) ∧
      (∀ P φ, notions.2 P φ ↔
        (∀ n, φ n ∈ tautologyLanguage e) ∧
        (∃ f : List Bool → List Δ, IsPolyTime f ∧
          ∀ n, f (List.replicate n true) = φ n) ∧
        ¬ ∃ p : Polynomial ℕ, ∀ n, ∃ π : List Γ,
          P.prove π = φ n ∧ π.length ≤ p.eval (φ n).length) } :=
  ⟨(({P | ∀ (Γ' : Type) [Fintype Γ'] [BitstringEncoding Γ']
          (Q : PropositionalProofSystem Γ' e), Simulates P Q},
      {P | ∀ (Γ' : Type) [Fintype Γ'] [BitstringEncoding Γ']
          (Q : PropositionalProofSystem Γ' e),
          P.toCookReckhowSystem.PSimulates Q.toCookReckhowSystem},
      {P | P.toCookReckhowSystem.PolynomiallyBounded}),
    fun P φ =>
      (∀ n, φ n ∈ tautologyLanguage e) ∧
      (∃ f : List Bool → List Δ, IsPolyTime f ∧
        ∀ n, f (List.replicate n true) = φ n) ∧
      ¬ ∃ p : Polynomial ℕ, ∀ n, ∃ π : List Γ,
        P.prove π = φ n ∧ π.length ≤ p.eval (φ n).length),
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end MathlibExt.Logic.OptimalPropositionalProofSystemsWanted

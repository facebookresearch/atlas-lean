/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import CSLibExt.Logics.Propositional.CookReckhowProperties
public import CSLibExt.Logics.Propositional.NaturalDeduction.Interpolation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.Encoding
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Disjoint
public import Mathlib.Order.WithBot

/-!
# Feasible interpolation for Cook–Reckhow propositional proof systems

An unsatisfiable formula `F = A₀(x, z) ∧ A₁(y, z)` split into private variables
`x` of `A₀` and `y` of `A₁` and shared variables `z` has an *interpolation
function*: a Boolean function `f` of `z` with `f α = false` only if `A₀` is
unsatisfiable under the shared assignment `α`, and `f α = true` only if `A₁` is.
A proof system *admits feasible interpolation* when polynomial-size refutations
always yield polynomial-size circuits computing interpolation functions.

Conventions: formulas are `Cslib.Logic.LegacyPL.Proposition` over atoms `WithBot ℕ`
(natural-number variables together with the constant `⊥` read as false); a
refutation of `F` is a proof of `¬F`; formula size counts symbols
(`symbolCount`: each atom and each binary connective counts 1) and refutation
size counts proof-alphabet symbols, as in
`CookReckhowSystem.PolynomiallyBounded`; circuits use the De Morgan basis
(`Boolean.signature` with `Boolean.interpretation`: NOT, binary AND/OR and the
constants false and true) with fan-in at most two, and size counts gates
including constants. The zero-arity constant gates make the empty-shared-variable
case satisfiable: a constant interpolation function is computed by a one-gate
circuit.
-/

@[expose] public section

namespace Cslib.Logic.FeasibleInterpolation

open Cslib.Circuits
open Cslib.Complexity
open Cslib.Logic.LegacyPL
open MetaMathlibExt

-- **Split-formula data.** A pair of propositional formulas `A₀` and `A₁` over
-- atoms `WithBot ℕ` (natural-number variables together with the constant `⊥` read as
-- false), together with finite sets `X` and `Y` of variables meant as private to `A₀`
-- and `A₁` and a finite set `Z` of variables meant as shared, the number `m` of shared
-- variables and an enumeration of `Z` by `Fin m` inputs; `IsSplit` states the
-- constraints.
structure SplitData where
  /-- The left formula `A₀(x, z)`. -/
  A₀ : Proposition (WithBot ℕ)
  /-- The right formula `A₁(y, z)`. -/
  A₁ : Proposition (WithBot ℕ)
  /-- The variables private to `A₀`. -/
  X : Finset ℕ
  /-- The variables private to `A₁`. -/
  Y : Finset ℕ
  /-- The variables shared by `A₀` and `A₁`. -/
  Z : Finset ℕ
  /-- The number of shared variables. -/
  m : ℕ
  /-- The enumeration of the shared variables by circuit inputs. -/
  enum : Fin m ≃ ↥Z

-- **The shared-variable atom of an input.** The atom of the shared variable
-- enumerated by the circuit input `i`.
def SplitData.zvar (D : SplitData) (i : Fin D.m) : WithBot ℕ :=
  ((D.enum i).val : WithBot ℕ)

-- **Split formulas.** Split-formula data is split when its variable sets `X`, `Y`
-- and `Z` are pairwise disjoint, every atom of `A₀` is `⊥` or a variable of `X ∪ Z`,
-- every atom of `A₁` is `⊥` or a variable of `Y ∪ Z`, and every shared variable
-- occurs as an atom of `A₀` or `A₁`.
def IsSplit (D : SplitData) : Prop :=
  Disjoint D.X D.Y ∧ Disjoint D.X D.Z ∧ Disjoint D.Y D.Z ∧
  (∀ a ∈ D.A₀.atoms, a = ⊥ ∨ ∃ n : ℕ, (n : WithBot ℕ) = a ∧ (n ∈ D.X ∨ n ∈ D.Z)) ∧
  (∀ a ∈ D.A₁.atoms, a = ⊥ ∨ ∃ n : ℕ, (n : WithBot ℕ) = a ∧ (n ∈ D.Y ∨ n ∈ D.Z)) ∧
  (∀ n ∈ D.Z, (n : WithBot ℕ) ∈ D.A₀.atoms ∪ D.A₁.atoms)

-- **Interpolation functions.** For split-formula data with formulas `A₀` and `A₁`,
-- a Boolean function `f` of an assignment `α` to the shared variables is an
-- interpolation function when `f α = false` only if `A₀` is unsatisfiable under `α`
-- (every valuation extending `α` with `⊥` false makes `A₀` false) and `f α = true`
-- only if `A₁` is unsatisfiable under `α`.
--
-- Source: M. L. Bonet, T. Pitassi and R. Raz, "On interpolation and automatization
-- for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939–1967,
-- doi:10.1137/S0097539798353230, Section 1, pp. 1939–1940.
def IsInterpolationFunction (D : SplitData) (f : (Fin D.m → Bool) → Bool) : Prop :=
  (∀ α : Fin D.m → Bool, f α = false →
    ∀ v : WithBot ℕ → Bool, v ⊥ = false → (∀ i, v (D.zvar i) = α i) →
      D.A₀.evalBool v = false) ∧
  (∀ α : Fin D.m → Bool, f α = true →
    ∀ v : WithBot ℕ → Bool, v ⊥ = false → (∀ i, v (D.zvar i) = α i) →
      D.A₁.evalBool v = false)

-- **Symbol count of a propositional formula.** The number of symbols in the
-- formula: each atom counts 1, and each binary connective (`∧`, `∨`, `→`)
-- counts 1.
def symbolCount {Atom : Type*} : Proposition Atom → ℕ
  | .atom _ => 1
  | .and A B => symbolCount A + symbolCount B + 1
  | .or A B => symbolCount A + symbolCount B + 1
  | .imp A B => symbolCount A + symbolCount B + 1

/-- **Feasible interpolation.** A propositional proof system admits feasible
interpolation when the following holds: for every family `D` of split
unsatisfiable formulas, if there is one polynomial `p` such that, for every `n`,
some refutation of `D n` (an `S`-proof of `¬(A₀ ∧ A₁)`) has symbol length at most
`p` of the symbol count of `A₀ ∧ A₁`, then a further polynomial `q` bounds the
gate counts of Boolean circuits computing interpolation functions for the `D n`
in the symbol counts. Split means the variable sets `X`, `Y` and `Z` are
pairwise disjoint, every atom of `A₀` is `⊥` or a variable of `X ∪ Z`, every
atom of `A₁` is `⊥` or a variable of `Y ∪ Z`, and every shared variable occurs
in `A₀` or `A₁`. An interpolation function `f` of a shared assignment `α`
satisfies both implications: `f α = false` only if `A₀` is unsatisfiable under
`α`, and `f α = true` only if `A₁` is unsatisfiable under `α`. A refutation of
a formula `F` is a proof of `¬F`; unsatisfiable means no valuation with `⊥`
false makes `A₀ ∧ A₁` true; circuits use the De Morgan basis (NOT, binary
AND/OR and the constants false and true) with fan-in at most two, so the
empty-shared-variable case is satisfiable by a constant gate.

Source: M. L. Bonet, T. Pitassi and R. Raz, "On interpolation and automatization
for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939–1967,
doi:10.1137/S0097539798353230, Section 1, pp. 1939–1940. -/
def AdmitsFeasibleInterpolation {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Δ]
    (e : Computability.Encoding (Proposition (WithBot ℕ)) Δ)
    (S : PropositionalProofSystem Γ e) : Prop :=
  ∀ D : ℕ → SplitData,
    (∀ n, IsSplit (D n)) →
    (∀ n, ¬ BoolSatisfiable ({(D n).A₀ ∧ (D n).A₁} : Set (Proposition (WithBot ℕ)))) →
    ∀ p : Polynomial ℕ,
      (∀ n, ∃ x : List Γ, S.prove x = e.encode (¬((D n).A₀ ∧ (D n).A₁)) ∧
        x.length ≤ p.eval (symbolCount ((D n).A₀ ∧ (D n).A₁))) →
      ∃ q : Polynomial ℕ, ∀ n,
        ∃ (f : (Fin (D n).m → Bool) → Bool) (C : Circuit Boolean.signature (D n).m 1),
          IsInterpolationFunction (D n) f ∧
          C.Computes Boolean.interpretation (single f) ∧
          C.FanInAtMost 2 ∧
          C.size ≤ q.eval (symbolCount ((D n).A₀ ∧ (D n).A₁))

/-- **Feasible interpolation for Cook–Reckhow propositional proof systems.** The
predicate recording when a proof system admits feasible interpolation: for every
family of split unsatisfiable formulas, if there is one polynomial `p` such that,
for every `n`, some refutation of the `n`-th formula (an `S`-proof of `¬(A₀ ∧ A₁)`)
has symbol length at most `p` of the symbol count of `A₀ ∧ A₁`, then a further
polynomial `q` bounds, for every `n`, the gate count of some fan-in-two De Morgan
circuit computing an interpolation function for the `n`-th formula by `q` of the
symbol count of `A₀ ∧ A₁`. Unsatisfiable means no valuation with `⊥` false makes `A₀ ∧ A₁` true.
Split means
pairwise-disjoint `X`, `Y` and `Z`, atoms of `A₀` in `{⊥} ∪ X ∪ Z` and of `A₁`
in `{⊥} ∪ Y ∪ Z`, with every shared variable occurring in `A₀` or `A₁`; an
interpolation function outputs false only when `A₀` is unsatisfiable under the
shared assignment and true only when `A₁` is. Circuits use the De Morgan basis
with fan-in at most two.

Source: M. L. Bonet, T. Pitassi and R. Raz, "On interpolation and automatization
for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939–1967,
doi:10.1137/S0097539798353230, Section 1, pp. 1939–1940. -/
def_wanted feasibleInterpolation (Γ : Type) {Δ : Type} [Fintype Γ] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Δ]
    (e : Computability.Encoding (Proposition (WithBot ℕ)) Δ) :
    { admits : PropositionalProofSystem Γ e → Prop //
      ∀ S : PropositionalProofSystem Γ e, admits S ↔ AdmitsFeasibleInterpolation e S }

end Cslib.Logic.FeasibleInterpolation

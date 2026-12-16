/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.PNat.Defs
public import Mathlib.ModelTheory.Syntax

/-!
# Polynomial interpretations of ranked signatures

A polynomial interpretation assigns to every function symbol a polynomial with
natural-number coefficients over the positive integers, subject to a constant
of at least one for nullary symbols and an occurrence condition for positive
arities. Terms evaluate to polynomials by substitution, and one term exceeds
another when its polynomial is pointwise strictly greater on all positive
assignments.
-/

public section

namespace MathlibExt.Logic.PolynomialInterpretationWanted

open FirstOrder FirstOrder.Language

universe u v w

/-- A _polynomial interpretation_ of a ranked signature `L` over the universe
`U = { n ∈ ℕ ∣ n ≥ 1 }` of positive integers: to each function symbol `f` of
arity `n` it assigns a polynomial `P_f ∈ ℕ[X₁, …, Xₙ]` with natural-number
coefficients. Nullary symbols receive a constant of at least one; for positive
arity every indeterminate occurs in some monomial with exponent at least one
(and hence nonzero coefficient). These are the source's closure and
monotonicity requirements. Relations of `L`, if any, play no role: the page
concerns function symbols only. -/
structure PolynomialInterpretation (L : FirstOrder.Language.{u, v}) where
  /-- The polynomial `P_f` assigned to the function symbol `f`. -/
  poly : ∀ {n : ℕ}, L.Functions n → MvPolynomial (Fin n) ℕ
  /-- Nullary symbols are interpreted by a constant of at least one. -/
  const_ge_one : ∀ (c : L.Functions 0),
    ∃ k : ℕ, 1 ≤ k ∧ poly c = MvPolynomial.C k
  /-- For positive arity, every indeterminate occurs in some monomial with
  exponent at least one (membership in the support means nonzero coefficient). -/
  occurs : ∀ {n : ℕ} (f : L.Functions (n + 1)) (i : Fin (n + 1)),
    ∃ s ∈ (poly f).support, 1 ≤ s i

/-- The semantics of a polynomial interpretation on the positive integers consists of symbol
operations, term polynomials, and a strict comparison satisfying the following laws. For each
function symbol `f` of arity `n` and each positive integer tuple `a`, the operation returns the
positive integer `P_f(a)`. The polynomial of a variable is `P_x = X_x`; for an application,
`P_{f(t₁,…,tₙ)} = P_f(P_{t₁},…,P_{tₙ})`. For terms `s` and `t` over the same variables, `s` exceeds
`t` if and only if `P_s(a) > P_t(a)` for every assignment `a` of positive integers to those
variables. -/
structure Semantics {L : FirstOrder.Language.{u, v}} (I : PolynomialInterpretation L) where
  /-- The operation `f_𝒜` on positive integers induced by `P_f`. -/
  funEval : ∀ {n : ℕ}, L.Functions n → (Fin n → PNat) → PNat
  /-- The polynomial `P_t` of the term `t`. -/
  termPoly : ∀ {α : Type w}, L.Term α → MvPolynomial α ℕ
  /-- The strict comparison `P_s > P_t` of term polynomials. -/
  gt : ∀ {α : Type w}, L.Term α → L.Term α → Prop
  /-- `f_𝒜(a₁, …, aₙ) = P_f(a₁, …, aₙ)`; the codomain `PNat` is closure in `U`. -/
  funEval_spec : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → PNat),
    (funEval f a).val = MvPolynomial.eval (fun i => (a i).val) (I.poly f)
  /-- Variables become indeterminates: `P_x = X_x`. -/
  termPoly_var : ∀ {α : Type w} (x : α),
    termPoly (Term.var x) = MvPolynomial.X x
  /-- Compound terms substitute: `P_{f(t₁, …, tₙ)} = P_f(P_{t₁}, …, P_{tₙ})`. -/
  termPoly_func : ∀ {α : Type w} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α),
    termPoly (Term.func f ts) =
      MvPolynomial.eval₂ MvPolynomial.C (fun i => termPoly (ts i)) (I.poly f)
  /-- `P_s > P_t` holds when `P_s` is pointwise strictly greater than `P_t` on
  every assignment of positive integers. Both terms share the variable type `α`,
  so their polynomials already live over the union of their variable sets; for
  ground terms this compares the two constant values. -/
  gt_spec : ∀ {α : Type w} (s t : L.Term α),
    gt s t ↔ ∀ (a : α → PNat),
      MvPolynomial.eval (fun x => (a x).val) (termPoly s) >
        MvPolynomial.eval (fun x => (a x).val) (termPoly t)

/-- **Polynomial interpretation.** Over the universe `U = { n ∈ ℕ ∣ n ≥ 1 }` of
positive integers, a polynomial interpretation assigns to each function symbol
`f` of arity `n` a polynomial `P_f ∈ ℕ[X₁, …, Xₙ]`: a constant of at least one
for `n = 0`, and for `n ≥ 1` a polynomial in which every indeterminate occurs
in some monomial with exponent at least one. Terms extend recursively with
`P_x = X_x` and `P_{f(t₁, …, tₙ)} = P_f(P_{t₁}, …, P_{tₙ})`, and `P_s > P_t`
means pointwise strict inequality on every assignment of positive integers.

Source: U. Waldmann, _Automated Reasoning_, winter semester 2019/20, §4.5,
pp. 116–117, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf :
the positive-integer carrier, closure and monotonicity requirements, extension
to terms, and pointwise strict comparison on all positive assignments. -/
public def_wanted semantics {L : FirstOrder.Language.{u, v}}
  (I : PolynomialInterpretation L) : Semantics I

end MathlibExt.Logic.PolynomialInterpretationWanted

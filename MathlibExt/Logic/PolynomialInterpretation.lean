/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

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

The symbol operations take positive values because every interpreting polynomial is nonzero:
a nonzero polynomial with natural-number coefficients is at least one at every positive
assignment.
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

/-- A nonzero polynomial with natural-number coefficients is at least one at every assignment
of positive values: some monomial has a nonzero coefficient, and its value is a positive
summand of the evaluation. -/
private theorem one_le_eval_of_ne_zero {σ : Type*} {p : MvPolynomial σ ℕ} (hp : p ≠ 0)
    (a : σ → ℕ) (ha : ∀ i, 1 ≤ a i) : 1 ≤ MvPolynomial.eval a p := by
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hp
  have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  rw [MvPolynomial.eval_eq]
  calc 1 ≤ p.coeff d * ∏ i ∈ d.support, a i ^ d i :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr
          fun i _ => pow_ne_zero _ (Nat.one_le_iff_ne_zero.mp (ha i))))
    _ ≤ ∑ e ∈ p.support, p.coeff e * ∏ i ∈ e.support, a i ^ e i :=
        Finset.single_le_sum (f := fun e => p.coeff e * ∏ i ∈ e.support, a i ^ e i)
          (fun _ _ => Nat.zero_le _) hmem

/-- Every polynomial of a polynomial interpretation is nonzero: a nullary symbol gets a
constant of at least one, and a symbol of positive arity has a monomial in its support. -/
private theorem poly_ne_zero {L : FirstOrder.Language.{u, v}} (I : PolynomialInterpretation L) :
    ∀ {n : ℕ} (f : L.Functions n), I.poly f ≠ 0
  | 0, f => by
    obtain ⟨k, hk, h⟩ := I.const_ge_one f
    rw [h]
    intro h0
    have : k = 0 := MvPolynomial.C_eq_zero.mp h0
    omega
  | _ + 1, f => by
    obtain ⟨s, hs, _⟩ := I.occurs f 0
    intro h
    rw [h] at hs
    simp at hs

/-- The polynomial of a term, by recursion: `X_x` for a variable `x`, and the substitution of the
argument polynomials into `P_f` for an application of `f`. -/
private noncomputable def termPolyOf {L : FirstOrder.Language.{u, v}}
    (I : PolynomialInterpretation L) {α : Type w} : L.Term α → MvPolynomial α ℕ
  | .var x => MvPolynomial.X x
  | .func f ts => MvPolynomial.eval₂ MvPolynomial.C (fun i => termPolyOf I (ts i)) (I.poly f)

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
noncomputable def semantics {L : FirstOrder.Language.{u, v}}
    (I : PolynomialInterpretation L) : Semantics.{u, v, w} I where
  funEval f a := ⟨MvPolynomial.eval (fun i => (a i).val) (I.poly f),
    one_le_eval_of_ne_zero (poly_ne_zero I f) _ fun i => (a i).pos⟩
  termPoly := termPolyOf I
  gt s t := ∀ (a : _ → PNat),
    MvPolynomial.eval (fun x => (a x).val) (termPolyOf I s) >
      MvPolynomial.eval (fun x => (a x).val) (termPolyOf I t)
  funEval_spec _ _ := rfl
  termPoly_var _ := by rw [termPolyOf]
  termPoly_func _ _ := by rw [termPolyOf]
  gt_spec _ _ := Iff.rfl

end MathlibExt.Logic.PolynomialInterpretationWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.Mathieu
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Init.Data.Int.ToString
public import Batteries.Util.ProofWanted

/-!
# A polynomial construction for the Mathieu group M23

Source: Epoch Open Problems, `inverse-galois`, `full_problem`, source record 23.
The exact prompt SHA-256 is `9caf76d2935e9bcc2dcc59a787243309cf7ea1c61aef2d2441d084daa673d4ff`.
This module states the requested construction; it does not provide a polynomial or a proof.
Interpreting the rendered string through Magma is an external transport step;
agreement with the Lean polynomial semantics is not proved by a Magma-parser equivalence here.
-/

@[expose] public section

namespace MathlibExt.Algebra.Mathieu23InverseGaloisWanted

/-- Polynomial output syntax using integer literals, `x`, `+`, `-`, `*`, `^`, and parentheses.
Powers use nonnegative integer exponents; rendering fully parenthesizes operations and literals.
-/
inductive MagmaPolynomialExpression where
  | integer (z : ℤ)
  | indeterminate
  | neg (e : MagmaPolynomialExpression)
  | add (e f : MagmaPolynomialExpression)
  | sub (e f : MagmaPolynomialExpression)
  | mul (e f : MagmaPolynomialExpression)
  | pow (e : MagmaPolynomialExpression) (n : ℕ)
  | parentheses (e : MagmaPolynomialExpression)

namespace MagmaPolynomialExpression

/-- The integer polynomial denoted by a permitted output expression. -/
noncomputable def eval : MagmaPolynomialExpression → Polynomial ℤ
  | integer z => Polynomial.C z
  | indeterminate => Polynomial.X
  | neg e => -e.eval
  | add e f => e.eval + f.eval
  | sub e f => e.eval - f.eval
  | mul e f => e.eval * f.eval
  | pow e n => e.eval ^ n
  | parentheses e => e.eval

/-- A single fully parenthesized Magma polynomial expression, with no surrounding code.
Interpreting this string through Magma is an external transport step; agreement with `eval`
is not established by a proved Magma-parser equivalence. -/
def render : MagmaPolynomialExpression → String
  | integer z => "(" ++ toString z ++ ")"
  | indeterminate => "x"
  | neg e => "(-" ++ e.render ++ ")"
  | add e f => "(" ++ e.render ++ "+" ++ f.render ++ ")"
  | sub e f => "(" ++ e.render ++ "-" ++ f.render ++ ")"
  | mul e f => "(" ++ e.render ++ "*" ++ f.render ++ ")"
  | pow e n => "(" ++ e.render ++ "^" ++ toString n ++ ")"
  | parentheses e => "(" ++ e.render ++ ")"

end MagmaPolynomialExpression

/-- Epoch's requested degree-23 integer polynomial and single Magma expression, with fewer than
100 decimal digits in each coefficient and splitting-field Galois group isomorphic to `M23`.
-/
def Mathieu23PolynomialConstruction : Prop :=
  ∃ (p : Polynomial ℤ) (expression : String) (e : MagmaPolynomialExpression),
    e.eval = p ∧ e.render = expression ∧ p.natDegree = 23 ∧
      (∀ n : ℕ, (p.coeff n).natAbs.repr.length < 100) ∧
      Nonempty ((p.map (Int.castRingHom ℚ)).Gal ≃* MathieuGroup.M23)

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Expert human authors;
computer-certified Galois group; unrefereed. The polynomial-expression helper, computation
evidence, and source audits are retained with the target. This records only the registered
targets as reported, unrefereed. Retained companion definitions are not promoted to proved or
wanted assertions; no external proof was replayed or imported by this migration. Source: X.
Huang, B. Jackson, K.-H. Lee, B. Poonen, R. Pries, S. Zhang, The Mathieu group M23 is a Galois
group over Q, arXiv:2608.08538v2 (7 Oct 2026), Theorem 1.1, Theorem 1.3, Example 1.2,
https://arxiv.org/abs/2608.08538. Moved from `OpenConjectures/Algebra/Mathieu23InverseGalois`.
-/
public theorem_wanted Mathieu23PolynomialConstruction_holds : Mathieu23PolynomialConstruction

end MathlibExt.Algebra.Mathieu23InverseGaloisWanted

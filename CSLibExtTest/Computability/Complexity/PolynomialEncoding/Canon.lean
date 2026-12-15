/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Canon
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListPoly

/-!
# Tests for polynomially realized functions and canonical re-encoding

A predicate of a list of natural numbers built from the list combinators is polynomially realized,
and `isPolyTime_of_canonPoly` turns it into a polynomial-time decision problem on all bit strings,
including the noncanonical encodings of each list and the bit strings that decode to nothing.
-/

namespace CSLibExtTest.PolynomialEncodingCanon

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyFun
open Cslib.Complexity.PolynomialEncoding.NatArith

/-- "At most three entries, and every entry below `10`" is polynomially realized. -/
theorem polyFun_short_small :
    PolyFun (fun l : List ℕ => decide (l.length ≤ 3) && l.all fun k => decide (k < 10)) := by
  have h1 : PolyFun (fun l : List ℕ => decide (l.length ≤ 3)) :=
    (pair length (const 3)).comp polyFun_le
  have h2 : PolyFun (fun l : List ℕ => l.all fun k => decide (k < 10)) :=
    ((pair (const 0) id').comp
      (allCtx (P := fun q : ℕ × ℕ => decide (q.2 < 10)) ((pair snd (const 10)).comp polyFun_lt)))
  exact (ite h1 h2 (const false)).congr fun l => by cases decide (l.length ≤ 3) <;> rfl

/-- The corresponding decision problem on bit strings is polynomial-time. -/
example : IsPolyTime (fun x : List Bool => match bitDecode (α := List ℕ) x with
    | some l => decide (l.length ≤ 3) && l.all fun k => decide (k < 10)
    | none => false) := by
  convert isPolyTime_of_canonPoly (canonPoly_list canonPoly_nat) polyFun_short_small using 1
  funext x
  split
  · next l h => rw [h]
  · next h => rw [h]

/-- Canonical re-encoding composes through products and lists. -/
example : CanonPoly (List ℕ × List (ℕ × ℕ)) :=
  canonPoly_prod (canonPoly_list canonPoly_nat)
    (canonPoly_list (canonPoly_prod canonPoly_nat canonPoly_nat))

/-- `prefixFlags n l` has length `min n l.length`. -/
example : prefixFlags 2 [[1], [2], [3]] = [true, true] := by decide

example : prefixFlags 5 [7, 8] = [true, true] := by decide

example : (prefixFlags 0 [7, 8]).length = 0 := by rw [length_prefixFlags]; rfl

end CSLibExtTest.PolynomialEncodingCanon

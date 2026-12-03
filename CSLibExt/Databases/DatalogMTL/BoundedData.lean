/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.DatalogMTL.StableModel
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Defs

/-!
# Effective inputs for stable model existence over the rationals

A bounded dataset is presented by a finite list of records. Each endpoint has a signed integer
numerator, a positive natural denominator and an inclusion flag. The record types use the
primitive recursive encodings of integers, products and lists; the machine input is the binary
encoding of the resulting natural number. Different fractions for the same rational have the
same meaning. Invalid denominators and empty intervals are rejected, not silently repaired.

Source: Wałęga, Tena Cucala, Cuenca Grau and Kostylev, arXiv:2306.07625v1, §2.1 and Theorem 4.1.
-/

@[expose] public section

namespace Cslib.Databases.DatalogMTL

/-- A finite rational endpoint code: numerator, denominator, and closed-end flag. -/
abbrev EndpointCode := ℤ × ℕ × Bool

/-- A fact code records the proposition, lower endpoint and upper endpoint. -/
abbrev FactCode := ℕ × EndpointCode × EndpointCode

/-- Convert a rational time and bracket to a reduced endpoint code. -/
def encodeEndpoint (q : ℚ) (closed : Bool) : EndpointCode := (q.num, q.den, closed)

/-- Decode a finite endpoint, requiring a nonzero denominator. -/
def decodeEndpoint (c : EndpointCode) : Option Endpoint :=
  if c.2.1 = 0 then none else some ((c.1 : ℚ) / c.2.1, c.2.2)

@[simp] theorem decodeEndpoint_encodeEndpoint (q : ℚ) (b : Bool) :
    decodeEndpoint (encodeEndpoint q b) = some (q, b) := by
  simp [decodeEndpoint, encodeEndpoint, q.den_ne_zero, Rat.num_div_den]

/-- Encode the two endpoints and label of a bounded fact. -/
def encodeFact (f : Fact) : FactCode :=
  (f.atom, encodeEndpoint f.span.lo f.span.leftClosed, encodeEndpoint f.span.hi f.span.rightClosed)

/-- Decode a relational fact exactly when its two endpoints define a nonempty bounded interval. -/
def decodeFact (c : FactCode) : Option Fact := do
  let (l, b) ← decodeEndpoint c.2.1
  let (u, d) ← decodeEndpoint c.2.2
  if h : l < u ∨ (l = u ∧ b = true ∧ d = true) then
    return ⟨c.1, l, u, b, d, h⟩
  else none

@[simp] theorem decodeFact_encodeFact (f : Fact) : decodeFact (encodeFact f) = some f := by
  rcases f with ⟨p, l, u, b, d, h⟩
  simp [decodeFact, encodeFact, h]

/-- Decode every fact, rejecting the entire dataset if any input record is malformed. -/
def decodeData (x : List FactCode) : Option (List Fact) := x.mapM decodeFact

/-- Every bounded dataset has an effective record-list representation that decodes to it. -/
@[simp] theorem decodeData_map_encodeFact (D : List Fact) :
    decodeData (D.map encodeFact) = some D := by
  induction D with
  | nil => rfl
  | cons f fs ih =>
    change (fs.map encodeFact).mapM decodeFact = some fs at ih
    simp only [decodeData, List.map_cons, List.mapM_cons, decodeFact_encodeFact, ih]
    rfl

/-- Decision predicate on codes: malformed inputs are no-instances; a valid bounded dataset
is accepted just when it has a stable model together with the fixed program `P`. -/
def HasStableModelOn (P : List Rule) (x : List FactCode) : Prop :=
  ∃ D, decodeData x = some D ∧ ∃ T, Stable P D T

/-- On an encoded dataset the coding convention neither gains nor loses any models. -/
@[simp] theorem hasStableModelOn_map_encodeFact (P : List Rule) (D : List Fact) :
    HasStableModelOn P (D.map encodeFact) ↔ ∃ T, Stable P D T := by
  simp [HasStableModelOn]

end Cslib.Databases.DatalogMTL

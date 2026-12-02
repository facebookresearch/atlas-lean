/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Order.Bounds.Basic
public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic

@[expose] public section

/-!
# Class-number maxima and fundamental discriminants

OEIS A038552 explicitly proposes the maximum-discriminant statement and its
parity formulation. Both remain unproved here. The reported mod24 observation
is held rather than promoted to an unbounded conjecture. Canonical class numbers
of AdjoinRoot fields are used. The totalized default at reducible polynomials is
outside the negative fundamental-discriminant domain of the targets.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA38552

open Polynomial NumberField

/-- The imaginary quadratic field construction has the specified class number. -/
def HasImaginaryQuadraticClassNumber (k n : ℕ) : Prop :=
  ∃ h : Irreducible (X ^ 2 + C (k : ℚ)),
    haveI := Fact.mk h
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ))) = n

/-- Greatest squarefree parameter with the given imaginary quadratic class number. -/
def IsGreatestSquarefreeClassParameter (n k : ℕ) : Prop :=
  IsGreatest {m : ℕ | Squarefree m ∧ HasImaginaryQuadraticClassNumber m n} k

/-- Class number of the AdjoinRoot construction when it is a field, zero otherwise. -/
noncomputable def adjoinRootClassNumberOrZero (d : ℤ) : ℕ := by
  classical
  exact if h : Irreducible (X ^ 2 - C (d : ℚ)) then
    letI := Fact.mk h
    NumberField.classNumber (AdjoinRoot (X ^ 2 - C (d : ℚ)))
  else 0

/-- The source negative fundamental-discriminant parameters for a class number. -/
def negativeFundamentalClassParameters (n : ℕ) : Set ℕ :=
  {m : ℕ | MetaMathlibExt.IsFundamentalDiscriminant (-m : ℤ) ∧
    adjoinRootClassNumberOrZero (-m : ℤ) = n}

/-- The source conjecture identifying squarefree and fundamental-discriminant maxima. -/
def maximal_squarefree_class_number_is_maximal_discriminant : Prop :=
  ∀ n k : ℕ, IsGreatestSquarefreeClassParameter n k →
    IsGreatest (negativeFundamentalClassParameters n) k

/-- The source parity formulation, conditional on both maxima existing. -/
def maximal_even_discriminant_below_maximal_odd : Prop :=
  ∀ n k k' : ℕ, Even n →
    IsGreatest {m : ℕ | Odd m ∧ m ∈ negativeFundamentalClassParameters n} k →
    IsGreatest {m : ℕ | Even m ∧ m ∈ negativeFundamentalClassParameters n} k' → k' < k

end OpenConjectures.NumberTheory.OeisA38552

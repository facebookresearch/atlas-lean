/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
-/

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
OeisA38552: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.RingTheory.AdjoinRoot
public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic

@[expose] public section

open NumberField Polynomial

namespace OpenConjectures.NumberTheory.OeisA38552







def HasClassNumber (k n : ℕ) : Prop :=
  ∃ (h : Irreducible (X ^ 2 + C (k : ℚ))),
  haveI := Fact.mk h
  NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ))) = n


def IsA038552 (n k : ℕ) : Prop :=
  MaximalFor (fun m => Squarefree m ∧ HasClassNumber m n) id k


noncomputable def classNumberOfDiscriminant (d : ℤ) : ℕ :=
  haveI := Classical.dec (Irreducible (X ^ 2 - C (d : ℚ)))
  if h : Irreducible (X ^ 2 - C (d : ℚ)) then
    haveI := Fact.mk h
    NumberField.classNumber (AdjoinRoot (X ^ 2 - C (d : ℚ)))
  else 0



def IsLargestNegFundDiscrForClassNumber {n : ℕ} (absD : ℕ) : Prop :=
  IsGreatest {m : ℕ | MetaMathlibExt.IsFundamentalDiscriminant (-m : ℤ) ∧
    (-m : ℤ) ≠ 1 ∧
    classNumberOfDiscriminant (-m : ℤ) = n} absD


def starkHeegner_classNumberOne : Prop :=
  {k : ℕ | Squarefree k ∧ HasClassNumber k 1} =
    {1, 2, 3, 7, 11, 19, 43, 67, 163}


def mod_24_of_isA038552 : Prop :=
  ∀ {n k : ℕ} (_h : IsA038552 n k), k % 24 = 19


def isA038552_eq_largestNegFundDisc : Prop :=
  ∀ {n k : ℕ} (_h : IsA038552 n k),
    IsLargestNegFundDiscrForClassNumber (n := n) k


def largestEven_lt_largestOdd_negFundDisc : Prop :=
  ∀ {n k k' : ℕ} (_hn : Even n)
    (_hk : IsGreatest {m : ℕ | Odd m ∧
      MetaMathlibExt.IsFundamentalDiscriminant (-m : ℤ) ∧ (-m : ℤ) ≠ 1 ∧
      classNumberOfDiscriminant (-m : ℤ) = n} k)
    (_hk' : IsGreatest {m : ℕ | Even m ∧
      MetaMathlibExt.IsFundamentalDiscriminant (-m : ℤ) ∧ (-m : ℤ) ≠ 1 ∧
      classNumberOfDiscriminant (-m : ℤ) = n} k'), k' < k

end OpenConjectures.NumberTheory.OeisA38552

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
OeisA63880: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.KFull
public import MathlibExt.NumberTheory.UnitaryDivisor

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace OpenConjectures.NumberTheory.OeisA63880








def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * Nat.sigmaStar n


abbrev IsPrimitiveTerm (n : ℕ) : Prop := {n | A n}.IsPrimitiveByDivisibility n


def mod_216_of_a : Prop :=
  ∀ {n : ℕ} (_h : A n), n % 216 = 108


def powerful_of_isPrimitiveTerm : Prop :=
  ∀ {n : ℕ} (_h : IsPrimitiveTerm n), Nat.IsKFull 2 n


def unique_primitive_108 : Prop :=
  ∀ {n : ℕ} (_h : IsPrimitiveTerm n), n = 108


def a_of_primitive_mul_squarefree : Prop :=
  ∀ (m s : ℕ) (_hm : IsPrimitiveTerm m)
    (_hs : Squarefree s) (_hcoprime : m.Coprime s), A (m * s)


def exists_primitive_of_a : Prop :=
  ∀ {n : ℕ} (_h : A n),
    ∃ m s, IsPrimitiveTerm m ∧ Squarefree s ∧ m.Coprime s ∧ n = m * s

end OpenConjectures.NumberTheory.OeisA63880

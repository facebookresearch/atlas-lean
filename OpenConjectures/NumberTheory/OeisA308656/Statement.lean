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
Adapted from epoch-research/LeanOpenProblems, google-deepmind/formal-conjectures.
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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
OeisA308656: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

open Nat Int BigOperators Finset

namespace OpenConjectures.NumberTheory.OeisA308656








def A308656 (n : ℕ) : ℕ :=
  let n' : ℤ := n


  let B : ℕ := n + 1
  let B_Z : ℤ := B
  let full_sum (a b : ℕ) (c d : ℤ) : ℤ :=
    (2^a * 9^b : ℤ)^2 + c * (2 * c + 1) + d * (3 * d + 1)
  (Finset.range B).sum fun a =>
  (Finset.range B).sum fun b =>
  (Finset.Icc (-B_Z) B_Z).sum fun c =>
  (Finset.Icc (-B_Z) B_Z).sum fun d =>
    if full_sum a b c d = n' then 1 else 0











def poly_f1 (x : ℤ) : ℤ := x * (4 * x + 1)

def poly_f2 (x : ℤ) : ℤ := x * (5 * x + 2)

def poly_f3 (x : ℤ) : ℤ := x * (5 * x + 4)




def poly_f4 (x : ℤ) : ℤ := (x * (7 * x + 3)) / 2

def poly_f5 (x : ℤ) : ℤ := (x * (7 * x + 5)) / 2



def set_of_polynomials_F : Set (ℤ → ℤ) :=
  {poly_f1, poly_f2, poly_f3, poly_f4, poly_f5}



def poly_g (d : ℤ) : ℤ := (d * (3 * d + 1)) / 2



def square_term (a b : ℕ) : ℤ := ((2^a * 9^b : ℕ) : ℤ)^2







def oeis_308656_conjecture_2 : Prop := ∀ n : ℕ, 0 < n →
    ∃ f : ℤ → ℤ, f ∈ set_of_polynomials_F ∧
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) = square_term a b + f c + poly_g d

end OpenConjectures.NumberTheory.OeisA308656

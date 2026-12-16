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

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Ring.Parity
public import Batteries.Util.ProofWanted

/-!
# Transversals in odd-order Latin squares

Ryser’s odd-order conjecture asks for n cells sharing no row, column, or symbol
in every Latin square of odd order n. Montgomery, Section 1, restates this claim;
Best–Wanless, “What did Ryser conjecture?”, identifies it in Ryser’s 1967 paper.
Rows and columns are injective self-maps of Fin n, hence bijections. Selecting
one cell per row gives the row condition; the remaining two injections impose
the column and symbol conditions. The retrieved papers state the full odd-order
claim as a conjecture. Wanless’s survey is retained as bibliography.

References and upstream attribution:

* problem_source: Ian M. Wanless, Transversals in Latin Squares: A Survey, Surveys in
  Combinatorics 2011, pp. 403-437
  https://doi.org/10.1017/CBO9781139004114.010
* result_reference: Richard Montgomery, A proof of the Ryser-Brualdi-Stein conjecture for large
  even n, arXiv:2310.19779v1 (2023)
  https://arxiv.org/abs/2310.19779v1
* https://doi.org/10.4171/owr/2019/1
* https://github.com/google-deepmind/formal-conjectures/blob/2c817e975be7a95478b72a8429155ca568e1a3de/FormalConjectures/Paper/LatinSquare.lean
* https://github.com/google-deepmind/formal-conjectures/blob/2c817e975be7a95478b72a8429155ca568e1a3de/FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean
* Darcy Best and Ian M. Wanless, What did Ryser conjecture?, arXiv:1801.02893.
* https://arxiv.org/abs/1801.02893
-/

@[expose] public section

namespace MathlibExt.Combinatorics.OddLatinSquareTransversalWanted

/-- An n-by-n array of n symbols, each appearing exactly once in each row and column. -/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  row_injective : ∀ i, Function.Injective (mat i)
  col_injective : ∀ j, Function.Injective (fun i => mat i j)

/-- A choice of one cell per row with distinct columns and distinct symbols. -/
def IsTransversal {n : ℕ} (L : LatinSquare n) (σ : Fin n → Fin n) : Prop :=
  Function.Injective σ ∧ Function.Injective (fun i => L.mat i (σ i))

/-- Ryser's conjecture: every Latin square of odd order n has a full transversal, that is, n cells
in distinct rows and distinct columns that carry distinct symbols. -/
def conjecture : Prop :=
  ∀ n : ℕ, Odd n → ∀ L : LatinSquare n, ∃ σ : Fin n → Fin n, IsTransversal L σ

/-- Ryser's conjecture: every Latin square of odd order n has a full transversal, that is, n cells
in distinct rows and distinct columns that carry distinct symbols.

Moved from `OpenConjectures/Combinatorics/OddLatinSquareTransversal`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.OddLatinSquareTransversalWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.VariableOrderBOSS

/-!
# Tests for variable-order BOSS de Bruijn graphs of DNA reads

The witness is the BOSS matrix of Figure 1 of Boucher, Bowe, Gagie, Puglisi and Sadakane
(arXiv:1411.2718) over the sentinel-extended DNA alphabet, together with three reads whose
4-mers are among the quadruples of that figure. The tests evaluate `Symbol`, `kmerRow` and
`IsSentinelExclusive` directly, show that the hypotheses of the theorems are satisfiable, and show
that the sentinel hypothesis of the row bound cannot be dropped.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.VariableOrderBOSS.Test

open Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn
open Cslib.Bioinformatics.Assembly.DeBruijn Symbol

/-! ### The alphabet -/

example : toNat G = 3 := by decide
example : toNat sentinel = 0 := by decide
example : toNat A = 1 ∧ toNat C = 2 ∧ toNat T = 4 := by decide
example : sentinel < A := by decide
example : A < C ∧ C < G ∧ G < T := by decide
example : ¬ T < G := by decide
example : ¬ A < A := by decide
example : Fintype.card Symbol = 5 := by decide

/-! ### The matrix of Figure 1 -/

/-- The BOSS matrix of Figure 1 of the source over `$ < A < C < G < T`. -/
def figDNA : List (List Symbol × Symbol) :=
  [([sentinel, sentinel, sentinel], T), ([C, G, A], C), ([sentinel, T, A], C), ([G, A, C], G),
    ([G, A, C], T), ([T, A, C], G), ([G, T, C], G), ([A, C, G], A), ([A, C, G], T),
    ([T, C, G], A), ([sentinel, sentinel, T], A), ([A, C, T], sentinel), ([C, G, T], C)]

example : IsBOSSMatrix 3 figDNA := by decide
example : IsSentinelExclusive figDNA := by decide
-- A node with both a `$`-row and a `G`-row is not sentinel-exclusive.
example : ¬ IsSentinelExclusive [([A, C, T], sentinel), ([A, C, T], G)] := by decide
example : IsBOSSMatrix 3 [([A, C, T], sentinel), ([A, C, T], G)] := by decide

-- The row bound on Figure 1: 13 rows, 11 labels.
example : figDNA.length ≤ 4 * (figDNA.map Prod.fst).toFinset.card :=
  length_le_four_mul (K := 3) (by decide) (by decide)
example : (figDNA.map Prod.fst).toFinset.card = 11 := by decide

/-- Five rows sharing the empty label, one per symbol. -/
def five : List (List Symbol × Symbol) :=
  [([], sentinel), ([], A), ([], C), ([], G), ([], T)]

-- Without `IsSentinelExclusive` the bound `4 n` fails: 5 rows and 1 label.
example : IsBOSSMatrix 0 five ∧ ¬ IsSentinelExclusive five ∧
    4 * (five.map Prod.fst).toFinset.card < five.length := by decide

/-! ### Rows of `(K + 1)`-mers and de Bruijn edges -/

example : kmerRow [C, G, A, C] = ([C, G, A], C) := by decide
example : kmerRow [C, G, A, C] ≠ ([G, A, C], C) := by decide
example : kmerRow [] = ([], sentinel) := by decide
example : kmerRow [T] = ([], T) := by decide

-- `forward(ACG, T) = CGT`, the de Bruijn edge of the 4-mer `ACGT`.
example : forward figDNA (kmerEdge [A, C, G, T]).1 T = some (kmerEdge [A, C, G, T]).2 :=
  forward_kmerEdge (w := [A, C, G, T]) (by decide) (by decide) (by decide)
example : forward figDNA [A, C, G] T = some [C, G, T] := by decide

/-- Three reads whose 4-mers are quadruples of Figure 1. -/
def reads : List (List Symbol) :=
  [[G, A, C, G, T, C, G, A], [T, A, C, G, A], [C, G, A, C, T]]

example : ∀ s ∈ reads, sentinel ∉ s := by decide
example : ∀ s ∈ reads, ∀ w ∈ kmers 4 s, kmerRow w ∈ figDNA := by decide
example : ∀ a : Symbol, a ≠ sentinel → HasTargets figDNA a := by decide
-- A read with a 4-mer that is no row of Figure 1.
example : ¬ ∀ w ∈ kmers 4 [A, A, A, A], kmerRow w ∈ figDNA := by decide

theorem reads_project : ∀ s ∈ reads, ∀ e ∈ deBruijnEdges 4 s, ∀ k ≤ 3,
    ∃ a, forward figDNA (shorter e.1 k) a = some (shorter e.2 k) :=
  forward_shorter_deBruijnEdges (by decide) (by decide) (by decide)

-- The read edge `CGT → GTC` of `GACGTCGA` at order 2: `GT → TC` along `C`.
example : ([C, G, T], [G, T, C]) ∈ deBruijnEdges 4 [G, A, C, G, T, C, G, A] := by decide
example : forward figDNA [G, T] C = some [T, C] := by decide

end Domains.Biology.ComputationalBiology.VariableOrderBOSS.Test

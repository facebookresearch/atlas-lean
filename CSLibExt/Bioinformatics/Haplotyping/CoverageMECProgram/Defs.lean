/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MECWordRAMStructured

/-!
# The coverage-parameterized MEC program

The structured program for the word RAM of `Cslib.Computability.Machines.MECWordRAM` that runs
the coverage dynamic program of Deng, Cui and Wang over bit masks of the sorted coverage lists,
recovers an optimal grouping by backtracking, and writes the cost, the grouping and the two
haplotypes to memory.

Register map: `0` stays `0`; `1` holds `1`; `2` holds `2`; `3` the number `m` of rows; `4` the
number `n` of sites; `5` the coverage `t`; `6` the table stride `T = 2 ^ t`; `7` the base
`B = 1 + m + 2n` of the cost table. Memory: word `0` the cost, words `1 + r` the grouping, words
`1 + m + j` and `1 + m + n + j` the haplotypes, then the cost table (`B + i T + P`), the
back-pointer table, and scratch tables for the marginal minima, their arguments, the slot map
and the shared slots, each of stride `T`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured
open Stmt

-- Sequential composition of a list of statements.
def seqs : List Stmt → Stmt
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqs ps)

-- `dst := a + b`.
abbrev addR (dst a b : ℕ) : Stmt := .arith dst .add a b
-- `dst := a - b`.
abbrev subR (dst a b : ℕ) : Stmt := .arith dst .sub a b
-- `dst := a * b`.
abbrev mulR (dst a b : ℕ) : Stmt := .arith dst .mul a b
-- `dst := a / b`.
abbrev divR (dst a b : ℕ) : Stmt := .arith dst .div a b
-- `dst := a % b`.
abbrev modR (dst a b : ℕ) : Stmt := .arith dst .mod a b
-- `dst := if a ≤ b then 1 else 0`.
abbrev leR (dst a b : ℕ) : Stmt := .arith dst .lessEqual a b
-- `dst := src`.
abbrev movR (dst src : ℕ) : Stmt := .arith dst .add src 0

-- `dst := 2 ^ e`, using counter register `59`.
def pow2 (dst e : ℕ) : Stmt :=
  .seq (seqs [.lit dst 1, movR 59 e]) (.loop 59 (seqs [mulR dst dst 2, subR 59 59 1]))

def countsInit : Stmt :=
  seqs [movR 18 14, .lit 21 0, .lit 22 0, .lit 23 0, .lit 24 0, .lit 16 0, movR 17 10]

def countsBody : Stmt :=
  seqs [.input 20 .allele 8 16, modR 19 18 2, divR 18 18 2,
    leR 53 20 1, leR 54 1 20, mulR 51 53 54, leR 52 2 20,
    .ite 19 (seqs [addR 21 21 51, addR 22 22 52]) (seqs [addR 23 23 51, addR 24 24 52]),
    addR 16 16 1, subR 17 17 1]

-- Counts of the observed alleles at site `I = r8` among the slots `s < D = r10`: for the slots
-- selected by the mask `P = r14`, `F1 = r21` false and `T1 = r22` true alleles; for the others,
-- `F0 = r23` and `T0 = r24`.
def counts : Stmt :=
  .seq countsInit (.loop 17 countsBody)

-- `dst := min a b`, using register `25`.
def minReg (dst a b : ℕ) : Stmt :=
  seqs [leR 25 a b, .ite 25 (movR dst a) (movR dst b)]

def colCostTail : Stmt :=
  seqs [minReg 49 21 22, minReg 50 23 24, addR 26 49 50]

-- The column cost of the mask `P = r14` at site `I = r8` into `COST = r26`.
def colCost : Stmt :=
  .seq counts colCostTail

def maxDepthBody : Stmt :=
  seqs [.input 10 .depth 8 0, leR 25 10 5, .ite 25 .skip (movR 5 10), addR 8 8 1, subR 9 9 1]

-- `t := max depth`, into `r5`, over the `n = r4` sites.
def maxDepth : Stmt :=
  .seq (seqs [.lit 5 0, .lit 8 0, movR 9 4]) (.loop 9 maxDepthBody)

def setupHead : Stmt :=
  seqs [.lit 1 1, .lit 2 2, .input 3 .rowCount 0 0, .input 4 .siteCount 0 0,
    addR 7 1 3, addR 31 4 4, addR 7 7 31]

def setupBases : Stmt :=
  seqs [mulR 31 4 6, addR 41 7 31, addR 37 41 31, addR 38 37 6, addR 39 38 6, addR 40 39 6]

-- Reading the input sizes and laying out memory.
def setup : Stmt :=
  .seq setupHead (.seq maxDepth (.seq (pow2 6 5) setupBases))

def site0Tail : Stmt :=
  seqs [addR 30 7 14, .store 30 26, addR 14 14 1, subR 15 15 1]

-- Site `0`: the cost of every mask `P < 2 ^ d₀` is its column cost.
def site0 : Stmt :=
  .seq (seqs [.lit 8 0, .input 10 .depth 0 0])
    (.seq (pow2 12 10) (.seq (seqs [.lit 14 0, movR 15 12]) (.loop 15 (.seq colCost site0Tail))))

-- Clearing `len` words from base register `base`, with counters `16` and `17`.
def clear (base len : ℕ) : Stmt :=
  .seq (seqs [.lit 16 0, movR 17 len])
    (.loop 17 (seqs [addR 30 base 16, .store 30 0, addR 16 16 1, subR 17 17 1]))

def slotInner : Stmt :=
  seqs [.input 33 .row 8 34, leR 53 32 33, leR 54 33 32, mulR 25 53 54,
    .ite 25 (seqs [addR 30 39 16, .store 30 36, addR 30 40 34, .store 30 1]) .skip,
    mulR 36 36 2, addR 34 34 1, subR 35 35 1]

def slotOuter : Stmt :=
  .seq (seqs [.input 32 .row 44 16, .lit 34 0, .lit 36 1, movR 35 10])
    (.seq (.loop 35 slotInner) (seqs [addR 16 16 1, subR 17 17 1]))

-- The slot map from the coverage list of site `I - 1` to that of site `I`: word `MAPB + s` is
-- `2 ^ s'` when row `s` of site `I - 1` is row `s'` of site `I` (and stays `0` otherwise), and word
-- `SHB + s'` is `1` for the slots `s'` of site `I` shared with site `I - 1`.
def slotMap : Stmt :=
  .seq (seqs [.lit 16 0, movR 17 11]) (.loop 17 slotOuter)

def projBody : Stmt :=
  seqs [modR 19 18 2, divR 18 18 2,
    .ite 19 (seqs [addR 30 39 16, .load 28 30, addR 27 27 28]) .skip,
    addR 16 16 1, subR 17 17 1]

-- The key `r27` of the mask `P = r14` of site `I - 1` among the masks of site `I`: the sum of
-- the slot-map words of the selected slots `s < DP = r11`.
def proj : Stmt :=
  .seq (seqs [movR 18 14, .lit 27 0, .lit 16 0, movR 17 11]) (.loop 17 projBody)

def restrBody : Stmt :=
  seqs [modR 19 18 2, divR 18 18 2, addR 30 40 16, .load 56 30, mulR 25 19 56,
    .ite 25 (addR 27 27 36) .skip,
    mulR 36 36 2, addR 16 16 1, subR 17 17 1]

-- The key `r27` of the mask `P = r14` of site `I` restricted to the slots shared with site
-- `I - 1`: the sum of `2 ^ s` over the selected shared slots `s < D = r10`.
def restr : Stmt :=
  .seq (seqs [movR 18 14, .lit 27 0, .lit 16 0, .lit 36 1, movR 17 10]) (.loop 17 restrBody)

def margPre : Stmt :=
  seqs [addR 30 7 46, addR 30 30 14, .load 28 30, addR 28 28 1,
    addR 30 37 27, .load 29 30,
    leR 25 29 0, leR 53 29 28, subR 54 1 53, addR 55 25 54]

def margUpd : Stmt :=
  seqs [.store 30 28, addR 30 38 27, .store 30 14]

def margPost : Stmt :=
  seqs [addR 14 14 1, subR 15 15 1]

def margTail : Stmt :=
  .seq margPre (.seq (.ite 55 margUpd .skip) margPost)

-- The least cost plus one (`ME`) and a minimizing mask (`ARG`) of the masks of site `I - 1`
-- with each key, over the masks `P < PWP = r13`.
def marginals : Stmt :=
  .seq (seqs [.lit 14 0, movR 15 13]) (.loop 15 (.seq proj margTail))

def extMid : Stmt :=
  seqs [addR 30 37 27, .load 47 30, subR 47 47 1, addR 30 38 27, .load 48 30]

def extTail : Stmt :=
  seqs [addR 28 26 47, addR 30 7 45, addR 30 30 14, .store 30 28,
    addR 30 41 45, addR 30 30 14, .store 30 48, addR 14 14 1, subR 15 15 1]

-- The costs and back pointers of every mask `P` of site `I`.
def extend : Stmt :=
  .seq (seqs [.lit 14 0, movR 15 12]) (.loop 15 (.seq restr (.seq extMid (.seq colCost extTail))))

-- One step of the dynamic program, at site `I = r8 ≥ 1`.
def siteStep : Stmt :=
  .seq (seqs [subR 44 8 1, .input 11 .depth 44 0, .input 10 .depth 8 0])
    (.seq (pow2 13 11) (.seq (pow2 12 10) (.seq (seqs [mulR 45 8 6, subR 46 45 6])
      (.seq (clear 39 11) (.seq (clear 40 10) (.seq slotMap (.seq (clear 37 12)
        (.seq marginals extend))))))))

-- The dynamic program over the sites `1, …, n - 1`.
def sites : Stmt :=
  .seq (seqs [.lit 8 1, subR 9 4 1]) (.loop 9 (.seq siteStep (seqs [addR 8 8 1, subR 9 9 1])))

-- The groups of the rows covering site `I = r8`, from the mask `P = r14`.
def groups : Stmt :=
  .seq (seqs [movR 18 14, .lit 16 0, movR 17 10])
    (.loop 17 (seqs [.input 32 .row 8 16, modR 19 18 2, divR 18 18 2, addR 30 1 32,
      .store 30 19, addR 16 16 1, subR 17 17 1]))

def bestBody : Stmt :=
  seqs [addR 30 7 45, addR 30 30 14, .load 28 30, leR 25 42 28,
    .ite 25 .skip (seqs [movR 42 28, movR 43 14]),
    addR 14 14 1, subR 15 15 1]

def backHap : Stmt :=
  seqs [leR 58 21 22, leR 57 23 24,
    addR 30 1 3, addR 30 30 8, .store 30 57, addR 30 30 4, .store 30 58,
    leR 25 9 1]

def backPtr : Stmt :=
  seqs [mulR 45 8 6, addR 30 41 45, addR 30 30 14, .load 14 30, subR 8 8 1]

def backTail : Stmt :=
  .seq backHap (.seq (.ite 25 .skip backPtr) (subR 9 9 1))

def backBody : Stmt :=
  .seq (.input 10 .depth 8 0) (.seq groups (.seq counts backTail))

-- The best final mask, the cost, and the backtracking over the sites.
def finish : Stmt :=
  .seq (seqs [subR 8 4 1, mulR 45 8 6, .input 10 .depth 8 0])
    (.seq (pow2 12 10)
      (.seq (seqs [addR 30 7 45, .load 42 30, .lit 43 0, .lit 14 0, movR 15 12])
        (.seq (.loop 15 bestBody)
          (.seq (seqs [.store 0 42, movR 14 43, movR 9 4]) (.loop 9 backBody)))))

-- The whole computation.
def main : Stmt :=
  .seq setup (.ite 4 (.seq site0 (.seq sites finish)) .skip)

-- The instruction list of the coverage-parameterized MEC program.
def program : List Instruction :=
  main.compile 0 ++ [.halt]

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

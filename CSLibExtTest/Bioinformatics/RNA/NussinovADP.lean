/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.NussinovADP
public meta import CSLibExt.Bioinformatics.RNA.NussinovADP

/-!
# Tests for the Nussinov recursion as algebraic dynamic programming

The grammar `adpGrammar` with Watson–Crick pairing on `GGCC`: base-pair maximization returns
`[2]` for minimum hairpin size `m = 0` (the nested pairs `G0–C3`, `G1–C2`), `[1]` for `m = 1` (the
inner pair `G1–C2` would enclose no position) and `[0]` for `m = 3` (no pair encloses three
positions). Counting returns `[6]` for `m = 0`, one tree for each of the six secondary structures
of `GGCC`, and `[1]` for `m = 3`, the empty structure. By `solve_nussinov`, the Nussinov values
are `2` for `m = 0` and `1` for `m = 1`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.RNA.Nussinov.ADPTest

open Cslib.Bioinformatics.ADP Cslib.Bioinformatics.RNA.Nussinov

/-- RNA bases. -/
inductive Base
  | A | C | G | U
  deriving DecidableEq, Repr

open Base

/-- Watson–Crick complementarity. -/
def wc : Base → Base → Bool
  | A, U | U, A | G, C | C, G => true
  | _, _ => false

/-- Watson–Crick complementarity as a relation. -/
abbrev wcRel (a b : Base) : Prop := wc a b = true

/-- The word `GGCC`. -/
def w₀ : List Base := [G, G, C, C]

example : (adpGrammar wcRel 0).solve (bpmax Base) 5 () w₀ = [2] := by decide
example : (adpGrammar wcRel 1).solve (bpmax Base) 5 () w₀ = [1] := by decide
example : (adpGrammar wcRel 3).solve (bpmax Base) 5 () w₀ = [0] := by decide
example : (adpGrammar wcRel 0).solve (EvalAlgebra.count (adpSig Base)) 5 () w₀ = [6] := by decide
example : (adpGrammar wcRel 3).solve (EvalAlgebra.count (adpSig Base)) 5 () w₀ = [1] := by decide

-- The Nussinov values, through `solve_nussinov`.
example : nussinov wcRel 0 w₀ = 2 := by
  have h := solve_nussinov wcRel 0 w₀
  have h2 : (adpGrammar wcRel 0).solve (bpmax Base) (w₀.length + 1) () w₀ = [2] := by decide
  rw [h2] at h
  exact (List.singleton_inj.mp h).symm

example : nussinov wcRel 1 w₀ = 1 := by
  have h := solve_nussinov wcRel 1 w₀
  have h1 : (adpGrammar wcRel 1).solve (bpmax Base) (w₀.length + 1) () w₀ = [1] := by decide
  rw [h1] at h
  exact (List.singleton_inj.mp h).symm

-- The Nussinov value solves the instance.
example : (adpGrammar wcRel 0).IsSolution (bpmax Base) w₀ [nussinov wcRel 0 w₀] :=
  isSolution_nussinov wcRel 0 w₀

end Cslib.Bioinformatics.RNA.Nussinov.ADPTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsEmit
public import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# 3SAT to EXACT COVER BY 3-SETS, component 3: polynomial time and NP-hardness

The SAT tokenizer followed by the exact-cover emitter (`EmitX3C.emitter`) computes `reduceX3C`,
so `reduceX3C` is polynomial-time (`TokThen.isPolyTime_out`). With
`exactCoverBy3SetsDec_reduceX3C` it is a polynomial-time many-one reduction from 3SAT to EXACT
COVER BY 3-SETS, and with `sat3Dec_npHard` EXACT COVER BY 3-SETS is NP-hard.

`MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets`,
the reduction from SAT, is the composition of the reduction from SAT to 3SAT
(`satDec_polyManyOneRed_sat3Dec`) with the reduction from 3SAT above.

The construction and its proof are derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open MetaMathlibExt.ComplexityTheory Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- **The 3SAT to EXACT COVER BY 3-SETS reduction is polynomial-time.** The map `reduceX3C` on bit
strings is computable in polynomial time for the canonical encoding of bit strings.

Source: derived here. -/
theorem isPolyTime_reduceX3C : IsPolyTime reduceX3C := by
  have h := TokThen.isPolyTime_out EmitX3C.emitter Finset.univ.toList (Finset.nodup_toList _)
    (by simp) (Polynomial.C 400 * (Polynomial.X + 1) ^ 3 + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 3) (fun n => by simp; omega)
  rwa [show TokThen.out EmitX3C.emitter = reduceX3C from funext EmitX3C.out_emitter] at h

/-- **3SAT reduces to EXACT COVER BY 3-SETS.** The decision problem 3SAT, which accepts exactly the
bit strings that encode a satisfiable CNF formula with at most three literals per clause, has a
polynomial-time many-one reduction to EXACT COVER BY 3-SETS.

Source: derived here. -/
theorem sat3Dec_polyManyOneRed_exactCoverBy3SetsDec : PolyManyOneRed sat3Dec exactCoverBy3SetsDec :=
  ⟨reduceX3C, isPolyTime_reduceX3C, fun x => (exactCoverBy3SetsDec_reduceX3C x).symm⟩

/-- **EXACT COVER BY 3-SETS is NP-hard.** Every decision problem in NP has a polynomial-time
many-one reduction to EXACT COVER BY 3-SETS.

Source: derived here. -/
theorem exactCoverBy3SetsDec_npHard :
    ∀ L : DecisionProblem, L ∈ NP → PolyManyOneRed L exactCoverBy3SetsDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed sat3Dec_npHard
    sat3Dec_polyManyOneRed_exactCoverBy3SetsDec

end Cslib.Complexity.Karp

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- **SAT reduces to EXACT COVER BY 3-SETS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EXACT COVER BY 3-SETS. -/
public theorem satDec_polyManyOneRed_exactCoverBy3Sets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactCoverBy3SetsDec :=
  Cslib.Complexity.PolyManyOneRed.trans Cslib.Complexity.Karp.satDec_polyManyOneRed_sat3Dec
    Cslib.Complexity.Karp.sat3Dec_polyManyOneRed_exactCoverBy3SetsDec

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

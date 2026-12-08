/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Definite
public import WantedExt.Logic.StableModelsMinimalWanted

@[expose] public section

namespace Cslib.LogicProgramming.DefiniteStableModelWanted

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- **A definite program has exactly one stable model.** Let $P$ be a definite finite ground
program. Then $P$ has exactly one stable model, its least model.

**Proof.** A definite program has no negative bodies, so its reduct with respect to any set of atoms
is $P$ itself. Hence $M$ is stable exactly when $M$ is the least model of $P$.

Source: P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, winter
semester 2004/05, <https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf>, Theorem
2.22(iii), with Theorem 2.25(ii) (stable models in the sense of Definition 2.21 are exactly the
fixed points of the Gelfond–Lifschitz operator).

Source: M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming", in *Logic
Programming: Proceedings of the Fifth International Conference and Symposium*, MIT Press, 1988, pp.
1070–1080, <https://www.cs.utexas.edu/~vl/papers/stable.ps>, Section 2 (the definition of stable
models) and Section 3: a program without negation has a unique stable model, its minimal Herbrand
model. -/
theorem_wanted unique_stableModel_eq_leastModel (P : NormalProgram ℕ) (hP : P.IsDefinite) :
    let M := Cslib.Algorithms.SAT.Horn.close (reduct P.toStableModelInstance ∅) ∅
    IsStableModel P.toStableModelInstance M ∧
      (∀ N : Finset ℕ, IsStableModel P.toStableModelInstance N → N = M) ∧
      (M : Set ℕ) = Cslib.LogicProgramming.leastModel P.toDefiniteClauses

end Cslib.LogicProgramming.DefiniteStableModelWanted

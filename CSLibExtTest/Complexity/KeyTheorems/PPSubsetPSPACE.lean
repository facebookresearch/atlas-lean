/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PPSubsetPSPACE
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.NPSubsetPP
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CookReckhowProperties

namespace MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- A language in PP has a multi-tape decider in polynomial space. -/
example {L : DecisionProblem} (hL : L ∈ PP) :
    langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE :=
  pp_subset_pspace hL

/-- NP is contained in PSPACE, through PP. -/
example : NP ⊆ PSPACE :=
  NPSubsetPP.np_subset_pp.trans pp_subset_pspace

/-- P is contained in PSPACE, through NP and PP. -/
example : P ⊆ PSPACE :=
  Cslib.Complexity.P_subset_NP.trans (NPSubsetPP.np_subset_pp.trans pp_subset_pspace)

/-- CNF satisfiability is decided by a multi-tape machine in polynomial space. -/
example : langOf Cslib.CookLevin.satDec ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE :=
  pp_subset_pspace
    (NPSubsetPP.np_subset_pp Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)

/-- The language of all words is in PP: with one random bit, the verifier accepting everything
accepts both random strings, which is more than half of them. -/
private theorem all_mem_PP : (fun _ => true : DecisionProblem) ∈ PP := by
  refine ⟨1, fun _ => true, Cslib.Complexity.isPolyTime_const true, fun _ => ⟨fun _ => ?_,
    fun h => by simp at h⟩⟩
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- The empty language is in PP: the verifier rejecting everything accepts no random string. -/
private theorem none_mem_PP : (fun _ => false : DecisionProblem) ∈ PP := by
  refine ⟨0, fun _ => false, Cslib.Complexity.isPolyTime_const false, fun _ => ⟨fun h => by
    simp at h, fun _ => ?_⟩⟩
  simp

/-- The language of all words is in PSPACE, by its PP witness (the accepting branch of PP). -/
example : (fun _ => true : DecisionProblem) ∈ PSPACE :=
  pp_subset_pspace all_mem_PP

/-- The empty language is in PSPACE, by its PP witness (the rejecting branch of PP). -/
example : (fun _ => false : DecisionProblem) ∈ PSPACE :=
  pp_subset_pspace none_mem_PP

end MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE

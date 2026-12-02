/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.FrameworkTests

open Cslib.Crypto.Framework Cslib.Probability.PMF

private abbrev Signature : PFunctor.{0, 0} := ⟨Bool, fun b => if b then Bool else ℕ⟩

private noncomputable def handler (s : ℕ) : (q : Signature.A) → PMF (Signature.B q × ℕ)
  | false => PMF.pure (s, s + 1)
  | true => PMF.pure (s == 8, s + 1)

private noncomputable def program : (WithSample uniformFinFamily Signature).FreeM (ℕ × Bool × ℕ) :=
  queryThen false fun n =>
    sampleThen (Smp := uniformFinFamily) ⟨1⟩ fun b =>
      queryThen true fun test => pure (n, test, b.down.val)

-- The first reply is 7, the second sees state 8, and the private draw does not consume a state
-- transition. Both sample outcomes have the same two replies and final state 9.
private theorem program_law :
    runProbabilisticOracle handler program 7 =
      (uniformOfFintype (Fin 2)).map (fun b => ((7, true, b.val), 9)) := by
  simp only [program, runProbabilisticOracle_queryThen, handler, PMF.pure_bind,
    runProbabilisticOracle_uniform, runProbabilisticOracle_pure]
  change (uniformOfFintype (ULift.{0} (Fin 2))).bind
    (PMF.pure ∘ fun b => ((7, true, b.down.val), 9)) = _
  rw [PMF.bind_pure_comp]
  rw [← uniformOfFintype_map_equiv (Equiv.ulift : ULift.{0} (Fin 2) ≃ Fin 2), PMF.map_comp]
  rfl

example : runProbabilisticOracle handler program 7 ((7, true, 0), 9) = 1 / 2 := by
  rw [program_law, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [uniformOfFintype_apply]

example : runProbabilisticOracle handler program 7 ((7, true, 1), 9) = 1 / 2 := by
  rw [program_law, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [uniformOfFintype_apply]

example : runProbabilisticOracle (Smp := uniformFinFamily) handler
    (sampleThen ⟨0⟩ fun (b : ULift.{0} (Fin 1)) => pure b.down.val) 7 = PMF.pure (0, 7) := by
  let : Unique (ULift.{0} (Fin 1)) :=
    ⟨⟨⟨0⟩⟩, fun _ => Subsingleton.elim _ _⟩
  rw [runProbabilisticOracle_uniform, uniformOfFintype_unique, PMF.pure_bind,
    runProbabilisticOracle_pure]
  rfl

-- Sequencing must pass the first query's answer and state to the second query.
example : runProbabilisticOracle (Smp := uniformFinFamily) handler
    ((queryThen false fun n => pure n) >>= fun n =>
      queryThen true fun test => pure (n, test)) 7 = PMF.pure (((7 : ℕ), true), 9) := by
  rw [← PFunctor.FreeM.bind_eq_bind, runProbabilisticOracle_bind]
  simp only [runProbabilisticOracle_queryThen, handler, PMF.pure_bind, runProbabilisticOracle_pure]
  rfl

-- Client: a singleton-state handler gives the same law as the stateless interpreter, with the
-- sole state attached to the output.
example (oracle : (q : Signature.A) → PMF (Signature.B q)) :
    runProbabilisticOracle (fun (_ : Unit) q => (oracle q).map fun x => (x, ())) program () =
      (FreeM.evalPMF (withSampleOracle uniformFinFamily oracle) program).map (fun x => (x, ())) :=
  runProbabilisticOracle_stateless oracle program ()

end Cslib.Crypto.FrameworkTests

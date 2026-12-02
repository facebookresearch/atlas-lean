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
    uniformThen 1 fun b =>
      queryThen true fun test => pure (n, test, b.val)

-- The first reply is 7, the second sees state 8, and the private draw does not consume a state
-- transition. Both sample outcomes have the same two replies and final state 9.
private theorem program_law :
    runProbabilisticOracle handler program 7 =
      (uniformOfFintype (Fin 2)).map (fun b => ((7, true, b.val), 9)) := by
  simp only [program, runProbabilisticOracle_queryThen, handler, PMF.pure_bind,
    runProbabilisticOracle_uniform, runProbabilisticOracle_pure]
  change (uniformOfFintype (Fin 2)).bind
    (PMF.pure ∘ fun b => ((7, true, b.val), 9)) = _
  rw [PMF.bind_pure_comp]

example : runProbabilisticOracle handler program 7 ((7, true, 0), 9) = 1 / 2 := by
  rw [program_law, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [uniformOfFintype_apply]

example : runProbabilisticOracle handler program 7 ((7, true, 1), 9) = 1 / 2 := by
  rw [program_law, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [uniformOfFintype_apply]

example : runProbabilisticOracle (Smp := uniformFinFamily) handler
    (uniformThen 0 fun b => pure b.val) 7 = PMF.pure (0, 7) := by
  let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun i => Fin.ext (by have := i.isLt; omega)⟩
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

-- The query with an infinite answer type is not used: only the Bool query and the draw occur.
private noncomputable def finiteProgram : (WithSample uniformFinFamily Signature).FreeM Bool :=
  uniformThen 1 fun i => queryThen true fun b => pure (b && i.val == 0)

example : FiniteTree finiteProgram := by
  unfold finiteProgram
  apply FiniteTree.uniformThen
  intro i
  let : Finite (Signature.B true) := inferInstanceAs (Finite Bool)
  apply FiniteTree.queryThen (Smp := uniformFinFamily) (P := Signature) true
  intro b
  exact FiniteTree.pure (Smp := uniformFinFamily) (P := Signature) (b && i.val == 0)

-- Actually visiting the Nat query creates infinitely many continuations, even when they
-- all return the same value and a handler would answer deterministically.
example : ¬ FiniteTree (queryThen (Smp := uniformFinFamily) (P := Signature) false
    fun _ => pure ()) := by
  intro h
  have hf := FiniteTree.finite_response_of_queryThen
    (Smp := uniformFinFamily) (P := Signature) false h
  exact @Infinite.not_finite ℕ inferInstance hf

end Cslib.Crypto.FrameworkTests

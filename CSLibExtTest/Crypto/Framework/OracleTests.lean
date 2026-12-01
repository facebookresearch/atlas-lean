/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle
public import CSLibExt.Crypto.SymmetricKey.PRF
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for oracle computations and query cost

* A two-query algorithm runs, lists its queries (`[0, 1]`) and records its transcript as expected,
  and is `2`- but not `1`-query bounded.
* `CSLibExt/Crypto/SymmetricKey/PRF.lean` re-exports this API: its `OracleComp`, `run`, `queries`,
  `run_congr` and `run_bind` are the framework's declarations, not copies.
* `evalPMF` against a deterministic oracle is the point mass at the run; a randomized oracle's
  transcripts respect the query bound.
* `evalLog_pure_comp` computes `twice`'s transcript against a deterministic oracle.
* `withLog` records one query's transcript and asks no extra query; eager sampling with
  transcripts (`map_evalLog_eq_runTape`) runs a one-query computation on a one-entry tape, and
  needs its query bound.
* `isQueryBoundedWith_mono`: `twice` leaves one query of a budget of `3` (but not of `2`), and the
  two-phase bound lifts to budget `5`.
* `runStateful` answers the `i`-th query with a counter-indexed oracle and records the transcript
  in query order; `queryAt` reads the `j`-th query.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.Oracle

open Cslib.Crypto.Framework FreeM OracleComp

/-- Query `0`, then query the answer, and output the second answer. -/
def twice : OracleComp (ZMod 5) (ZMod 5) (ZMod 5) :=
  .query 0 fun y => .query y fun z => .done z

example : twice.run (fun x : ZMod 5 => x + 1) = 2 := by decide

example : twice.queries (fun x : ZMod 5 => x + 1) = [0, 1] := by decide

example : (twice.queries fun x : ZMod 5 => x + 1).length ≤ 2 :=
  length_queries_le _ (q := 2) fun _ _ => trivial

example : IsQueryBounded 2 twice := fun _ _ => trivial

example : IsQueryBounded 7 twice := IsQueryBounded.mono (by norm_num) (q := 2) fun _ _ => trivial

/-- The bound `2` is tight: `twice` is not `1`-query bounded. -/
example : ¬ IsQueryBounded 1 twice := fun h => h 0

/-- The PRF development's names resolve to the framework's declarations (`export`ed by
`CSLibExt/Crypto/SymmetricKey/PRF.lean`, not copied). -/
example : @Cslib.Crypto.PRF.OracleComp = @OracleComp := rfl
example : @Cslib.Crypto.PRF.OracleComp.run = @OracleComp.run := rfl
example : @Cslib.Crypto.PRF.OracleComp.queries = @OracleComp.queries := rfl

/-- A PRF-side computation runs with the framework's semantics. -/
example : Cslib.Crypto.PRF.OracleComp.run (fun x : ZMod 5 => x + 1) twice = 2 := by decide

example : evalPMF (fun x : ZMod 5 => PMF.pure (x + 1)) twice = PMF.pure 2 := by
  rw [OracleComp.evalPMF_pure_comp]
  rfl

example : evalLog (fun x : ZMod 5 => PMF.pure (x + 1)) twice = PMF.pure (2, [(0, 1), (1, 2)]) := by
  simp only [twice, evalLog, PMF.pure_bind, PMF.pure_map]
  rfl

/-- Against a uniformly random oracle, every transcript of `twice` has at most two entries. -/
example : ∀ p ∈
    (evalLog (fun _ : ZMod 5 => Cslib.Probability.PMF.uniformOfFintype (ZMod 5)) twice).support,
    p.2.length ≤ 2 :=
  length_le_of_mem_support_evalLog _ (q := 2) fun _ _ => trivial

/-- `evalLog_pure_comp` gives the transcript from the deterministic run and its queries. -/
example : evalLog (fun x : ZMod 5 => PMF.pure (x + 1)) twice = PMF.pure (2, [(0, 1), (1, 2)]) := by
  rw [evalLog_pure_comp]
  rfl

/-- `twice` makes two queries out of a budget of `3`, leaving one for the next phase. -/
theorem twice_withOne : IsQueryBoundedWith (fun _ j => 1 ≤ j) 3 twice := fun _ _ => le_rfl

/-- With a budget of `2`, no query is left for the next phase. -/
example : ¬ IsQueryBoundedWith (fun _ j => 1 ≤ j) 2 twice := fun h =>
  Nat.not_succ_le_zero 0 (h 0 0)

example : IsQueryBoundedWith (fun _ j => 1 ≤ j) 5 twice :=
  isQueryBoundedWith_mono (fun _ _ _ hj h => le_trans h hj) (by norm_num) twice_withOne

/-! ### Stateful oracle runs (`OracleComp.runStateful`) -/

section Stateful

/-- Two queries, `1` then `2`; the output is the sum of the answers. -/
def twoQ : OracleComp ℕ ℕ ℕ := .liftBind 1 fun a => .liftBind 2 fun b => .pure (a + b)

/-- The counter oracle `s i x = 10 i + x`. -/
def s10 (i x : ℕ) : ℕ := 10 * i + x

/-- From counter `0` the answers are `s10 0 1 = 1` and `s10 1 2 = 12`, in query order. -/
example : runStateful s10 0 twoQ = (13, [(1, 1), (2, 12)]) := by decide

/-- From counter `5` the answers are `51` and `62`. -/
example : runStateful s10 5 twoQ = (113, [(1, 51), (2, 62)]) := by decide

example : queryAt s10 0 twoQ 1 = some 2 ∧ queryAt s10 0 twoQ 2 = none := by decide

end Stateful

/-- Recording the transcript of a single query gives the answer and the transcript
`[(x, y)]`. -/
theorem evalPMF_withLog_query {X Y : Type*} (O : X → PMF Y) (x : X) :
    FreeM.evalPMF O (withLog [] (.liftBind x .pure : OracleComp X Y Y)) =
      (O x).map fun y => (y, [(x, y)]) := by
  rw [evalPMF_withLog, evalLog_liftBind]
  simp only [evalLog_pure, List.nil_append, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.pure_bind, PMF.bind_bind]

/-- **The query bound of `withLog` is needed**: recording the transcript of a computation that
asks one query does not give a computation without queries. -/
theorem not_isQueryBounded_withLog_zero :
    ¬ FreeM.IsQueryBounded 0 (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) := by
  intro h
  obtain ⟨x, hx, -⟩ := FreeM.eq_pure_of_isQueryBoundedWith_zero h
  simp only [withLog] at hx
  injection hx

/-- **Eager sampling with transcripts for one query.** A single query answered by `e x r` for a
fresh uniform `r` is a one-entry uniform tape. -/
theorem map_evalLog_eq_runTape_query {X Y Rnd γ : Type*} [Fintype Rnd] [Nonempty Rnd]
    (e : X → Rnd → Y) (g : Y × List (X × Y) → γ) (x : X) :
    PMF.map g (evalLog (fun x => (Cslib.Probability.PMF.uniformOfFintype Rnd).map (e x))
        (.liftBind x .pure : OracleComp X Y Y)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Rnd)).map fun ρ =>
        g (e x (ρ 0), [(x, e x (ρ 0))]) := by
  obtain ⟨r₀⟩ := ‹Nonempty Rnd›
  have hc : FreeM.IsQueryBounded 1 (.liftBind x .pure : OracleComp X Y Y) :=
    FreeM.isQueryBounded_liftBind (q := 0) fun _ => FreeM.isQueryBounded_pure 0 _
  rw [map_evalLog_eq_runTape e g (g (e x r₀, [(x, e x r₀)])) hc]
  congr 1

/-- **The query bound of eager sampling is needed.** With a tape of `0` entries, a computation
making one query runs out of randomness and returns the default `false`, while its answer under
fresh uniform randomness is a uniform bit. -/
theorem map_evalLog_ne_runTape_of_budget_zero :
    PMF.map (fun p => p.1) (evalLog (fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map id)
        (.liftBind () .pure : OracleComp Unit Bool Bool)) ≠
      (Cslib.Probability.PMF.uniformOfFintype (Fin 0 → Bool)).map fun ρ =>
        runTape (fun _ r => r) false (fun a _ _ => a.1)
          (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) 0 ρ := by
  have hL : PMF.map (fun p => p.1)
      (evalLog (fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map id)
        (.liftBind () .pure : OracleComp Unit Bool Bool)) =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map id := by
    simp only [evalLog_liftBind, evalLog_pure, PMF.map_bind, PMF.pure_map, PMF.bind_pure]
  have hR : (Cslib.Probability.PMF.uniformOfFintype (Fin 0 → Bool)).map (fun ρ =>
        runTape (fun _ r => r) false (fun a _ _ => a.1)
          (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) 0 ρ) =
      PMF.pure false := by
    have hr : ∀ ρ : Fin 0 → Bool, runTape (fun _ r => r) false (fun a _ _ => a.1)
        (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) 0 ρ = false :=
      fun ρ => by simp only [withLog, runTape]
    simp only [hr]
    exact PMF.map_const _ _
  have hU : winProb (Cslib.Probability.PMF.uniformOfFintype Bool) = 1 / 2 := winProb_fairCoin
  have hRw : winProb (PMF.pure false) = 0 := by simp
  intro h
  have hw := congrArg winProb h
  rw [hL, hR, PMF.map_id, hU, hRw] at hw
  norm_num at hw

end Cslib.Crypto.FrameworkTests.Oracle

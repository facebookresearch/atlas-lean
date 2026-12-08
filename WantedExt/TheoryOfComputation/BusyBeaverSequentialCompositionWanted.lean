/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.BusyBeaver

@[expose] public section

namespace Cslib.BusyBeaverWanted

open Cslib.BusyBeaver

/-- **Running one Busy Beaver machine after another.** For machines `M` and `M'` with
`a` and `b` working states, there is an `a + b` state machine `N` that retains the states
of `M`, shifts the states of `M'` by `a`, and redirects each halting transition of `M`
to the initial state of `M'`, preserving its written symbol and head movement.

If `M` halts on the blank tape, `N` follows its configurations before the first halting
time `T`. At time `T`, the halting write and movement have already occurred, and `N`
starts `M'` with the resulting head position and tape. Thereafter its configurations
are those of this run of `M'`, with states shifted by `a`. It halts exactly when that
run halts, with the same final head position and tape. Zero-state machines use the
existing convention `initialState 0 = none`, so an empty phase takes no steps.

Source: T. Radó, "On non-computable functions", Bell System Technical Journal
41(3):877–884 (1962), Section V, p. 881, the symbolic diagram in the proof of the
Theorem, whose cards are written out with consecutive indices. -/
theorem_wanted sequentialComposition_wanted (a b : ℕ) (M : Machine a) (M' : Machine b) :
    ∃ N : Machine (a + b),
      (∀ (q : Fin a) (s : Fin 2),
        let transition := M q s
        N (Fin.castAdd b q) s =
          (transition.1, transition.2.1,
            match transition.2.2 with
            | none => (initialState b).map (Fin.natAdd a)
            | some r => some (Fin.castAdd b r))) ∧
      (∀ (q : Fin b) (s : Fin 2),
        let transition := M' q s
        N (Fin.natAdd a q) s =
          (transition.1, transition.2.1, transition.2.2.map (Fin.natAdd a))) ∧
      (∀ hM : Halts M,
        let T := haltTime M hM
        let c : Config b := ⟨initialState b, (run M T).head, (run M T).tape⟩
        (∀ t : ℕ, t < T →
          run N t =
            ⟨(run M t).state.map (Fin.castAdd b), (run M t).head, (run M t).tape⟩) ∧
        (∀ t : ℕ,
          let c' := (step M')^[t] c
          run N (T + t) = ⟨c'.state.map (Fin.natAdd a), c'.head, c'.tape⟩) ∧
        (Halts N ↔ ∃ t : ℕ, ((step M')^[t] c).state = none) ∧
        (∀ (hN : Halts N) (t : ℕ), ((step M')^[t] c).state = none →
          (run N (haltTime N hN)).head = ((step M')^[t] c).head ∧
          (run N (haltTime N hN)).tape = ((step M')^[t] c).tape))

end Cslib.BusyBeaverWanted

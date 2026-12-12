/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AsynchronousHIndexCoreness
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# Tests for asynchronous H-index convergence

A three-vertex path with a cyclic fair schedule starts with a degree-two center and reaches
values one after two updates. The convergence theorem gives permanent stabilization,
fixed-point equations at every vertex, and equality with coreness on this graph.

## References

* L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, "The H-index of a network node and its
  relation to degree and coreness", Nature Communications 7 (2016) 10168, Theorem 2 with
  asynchronous updating Eq. (4) (proof in Methods, "Proof of Theorem 2"),
  https://doi.org/10.1038/ncomms10168, PMCID: PMC4729922.
-/

namespace DomainsTest.Biology.AsynchronousHIndexCoreness

open WantedExt.Biology.AsynchronousHIndexCorenessWanted

private def schedule (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

private theorem schedule_fair : ∀ i, ∃ᶠ n in Filter.atTop, schedule n = i := by
  intro i
  exact (Nat.frequently_mod_eq i.isLt).mono fun n hn => Fin.ext hn

example : asynchronousHIndex (SimpleGraph.pathGraph 3) schedule 0 1 = 2 := by
  simp only [asynchronousHIndex]
  decide

private theorem state_two :
    asynchronousHIndex (SimpleGraph.pathGraph 3) schedule 2 = fun _ => 1 := by
  simp only [asynchronousHIndex, Finset.hIndex_natCast]
  decide

private theorem state_after_two (n : ℕ) :
    asynchronousHIndex (SimpleGraph.pathGraph 3) schedule (n + 2) = fun _ => 1 := by
  induction n with
  | zero => exact state_two
  | succ n ih =>
    change Function.update
      (asynchronousHIndex (SimpleGraph.pathGraph 3) schedule (n + 2)) (schedule (n + 2))
      (((SimpleGraph.pathGraph 3).neighborFinset (schedule (n + 2))).hIndex
        (fun j => (asynchronousHIndex (SimpleGraph.pathGraph 3) schedule (n + 2) j : ℝ))) = _
    rw [ih]
    have hindex : ∀ i : Fin 3,
        ((SimpleGraph.pathGraph 3).neighborFinset i).hIndex (fun _ => ((1 : ℕ) : ℝ)) = 1 := by
      simp only [Finset.hIndex_natCast]
      decide
    rw [hindex]
    funext i
    simp [Function.update_apply]

example : ∃ N,
    (∀ n ≥ N, asynchronousHIndex (SimpleGraph.pathGraph 3) schedule n = fun _ => 1) ∧
    (∀ i : Fin 3, ((SimpleGraph.pathGraph 3).neighborFinset i).hIndex
      (fun _ => (1 : ℝ)) = 1) ∧
    ∀ i, (SimpleGraph.pathGraph 3).coreness i = 1 := by
  obtain ⟨N, hstable, hfix, hcore⟩ :=
    asynchronousHIndex_eventually_eq_coreness (SimpleGraph.pathGraph 3) schedule schedule_fair
  have hN : asynchronousHIndex (SimpleGraph.pathGraph 3) schedule N = fun _ => 1 :=
    (hstable (N + 2) (Nat.le_add_right N 2)).symm.trans (state_after_two N)
  refine ⟨N, fun n hn => (hstable n hn).trans hN, ?_, ?_⟩
  · simpa only [hN, Nat.cast_one] using hfix
  · intro i
    rw [← hcore i, hN]

end DomainsTest.Biology.AsynchronousHIndexCoreness

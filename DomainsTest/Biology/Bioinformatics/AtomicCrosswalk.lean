/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Bioinformatics.AtomicCrosswalk

/-!
# Examples of whole-count crosswalks

In the example from ATLAS, *A crosswalk on atomic categories*, `0, 1, 2` represent `p, q, s`,
and `false, true` represent `u, v`. The old concept `B` contains `q` and `s`, not just `q`.
-/

set_option autoImplicit false

namespace DomainsTest.Biology.Bioinformatics.AtomicCrosswalk

open Domains.Biology.Bioinformatics.AtomicCrosswalk
open scoped BigOperators

private def target (i : Fin 3) : Bool := decide (i = 1)

example : ∃! f : Fin 3 → Bool, ∀ i k, (k = target i) ↔ k = f i := by
  apply (unambiguous_iff_existsUnique_graph _).1
  exact fun i => ⟨target i, rfl, fun _ hk => hk⟩

example : Unambiguous (fun i k => k = target i) := by
  apply (unambiguous_iff_targetCount_eq_one _).2
  decide

example :
    let M : Bool → Bool → Prop := fun i _ => i = true
    targetCount M false = 0 ∧ 1 < targetCount M true := by
  dsimp only
  constructor
  · exact (targetCount_eq_zero_iff _ false).2 (by decide)
  · exact (one_lt_targetCount_iff _ true).2 ⟨false, rfl, true, rfl, by decide⟩

example (n : Fin 3 → ℕ) :
    pushforward target n false = n 0 + n 2 ∧ pushforward target n true = n 1 ∧
    (∑ i ∈ ({1, 2} : Finset (Fin 3)), n i) = n 1 + n 2 := by
  have hu : sourceFiber target false = {0, 2} := by decide
  have hv : sourceFiber target true = {1} := by decide
  simp [pushforward_eq_sum_fiber, hu, hv, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

example :
    let n (i : Fin 3) := i.val + 1
    pushforward target n false = 4 ∧ pushforward target n true = 2 ∧
    (∑ i ∈ ({1, 2} : Finset (Fin 3)), n i) = 5 := by decide

example : ∑ k, pushforward target (fun i => i.val + 1) k = 6 := by
  rw [sum_pushforward]
  decide

example : pushforward (fun _ : Fin 3 => false) (fun _ => (7 : ℤ)) true = 0 := by
  apply pushforward_eq_zero_of_unused
  decide

example : Disjoint (sourceFiber target false) (sourceFiber target true) :=
  (fibers_partition target).2.1 (by decide : false ≠ true)

example : ¬ Unambiguous (fun (_ : Unit) (_ : Bool) => False) := by
  intro h
  have hc := (unambiguous_iff_targetCount_eq_one _).1 h ()
  rw [unmapped_loses_mass.1] at hc
  contradiction

example : ¬ Unambiguous (fun (_ : Unit) (_ : Bool) => True) := by
  intro h
  have hc := (unambiguous_iff_targetCount_eq_one _).1 h ()
  rw [ambiguous_doubles_mass.1] at hc
  contradiction

end DomainsTest.Biology.Bioinformatics.AtomicCrosswalk

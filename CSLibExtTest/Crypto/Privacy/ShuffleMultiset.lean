/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Privacy.ShuffleMultiset
import Mathlib.Tactic.NormNum

/-! Repeated messages, hidden order, retained counts, and the empty transcript. -/

namespace Cslib.Crypto.Privacy.ShuffleTests

open scoped ENNReal

-- With two equal values, two of the six position permutations produce true/false/true;
-- the probability is 2/6 rather than 1/6. An output with the wrong counts is impossible.
private abbrev xs := [true, true, false]
private abbrev middle := [true, false, true]
private abbrev other := [true, false, false]

private def matchingPerms (out : List Bool) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin xs.length) => List.ofFn (fun i => xs.get (σ i)) = out

private theorem mass (out : List Bool) :
    shuffleMessages xs out = ((matchingPerms out).card : ℝ≥0∞) / 6 := by
  rw [shuffleMessages_apply]
  congr 1
  apply congrArg (fun s : Finset (Equiv.Perm (Fin xs.length)) => (s.card : ℝ≥0∞))
  ext σ; simp only [matchingPerms, Finset.mem_filter, Finset.mem_univ, true_and]

example : shuffleMessages xs middle = 2 / 6 ∧ shuffleMessages xs other = 0 := by
  rw [mass, mass, show (matchingPerms middle).card = 2 by decide,
    show (matchingPerms other).card = 0 by decide]
  simp

example : shuffleMessages xs = shuffleMessages middle :=
  shuffleMessages_eq_of_perm ((List.Perm.swap false true []).cons true)

example : shuffleMessages xs ≠ shuffleMessages other := by
  intro h
  have eq := congrArg (fun p : PMF (List Bool) =>
    p.map (fun l : List Bool => (l : Multiset Bool))) h
  rw [shuffleMessages_map_multiset, shuffleMessages_map_multiset] at eq
  have counts : (xs : Multiset Bool) ≠ (other : Multiset Bool) := by decide
  have bad := congrArg (fun q : PMF (Multiset Bool) => q (xs : Multiset Bool)) eq
  simp [PMF.pure_apply, counts] at bad

-- A random mixture of opposite orders is indistinguishable after shuffling from the
-- fixed original order when both branches have the same multiset.
example (coin : PMF Bool) :
    (coin.map (fun b => if b then xs else middle)).bind shuffleMessages = shuffleMessages xs := by
  have swap := shuffleMessages_eq_of_perm ((List.Perm.swap false true []).cons true)
  rw [PMF.bind_map]
  have eq (b : Bool) : (shuffleMessages ∘ (fun b => if b then xs else middle)) b =
      shuffleMessages xs := by cases b <;> simp [swap]
  rw [funext eq]; exact PMF.bind_const _ _

-- No users: the pooled multiset law is concentrated on the empty multiset, regardless
-- of the encoder. This exercises the promoted specification rather than just the orbit.
example [MeasurableSpace (List Bool)] (R : Unit → PMF {l : List Bool // l ≠ []})
    (x : Fin 0 → Unit) :
    ((shuffleModel R 0).val.1 x).map (fun ys : List Bool => (ys : Multiset Bool)) =
      PMF.pure (0 : Multiset Bool) := by
  rw [(shuffleModel R 0).property.1, PMF.map_bind]
  simp only [shuffleMessages_map_multiset]
  simp only [localModel, List.ofFnM_zero]
  change (PMF.pure ([] : List {l : List Bool // l ≠ []})).bind _ = _
  rw [PMF.pure_bind]; rfl

-- Shuffling does not hide message count. On adjacent inputs that emit either zero or one
-- message, a singleton histogram event forces delta to be at least one, for every epsilon.
open MeasureTheory in
example [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]
    [MeasurableSpace (Multiset Bool)] [MeasurableSingletonClass (Multiset Bool)]
    (ε : ℝ) (δ : ℝ≥0∞) (hd : δ < 1) :
    let p : Bool → PMF (List Bool) := fun b => PMF.pure (if b then [true] else [])
    ¬ DifferentiallyPrivate (fun _ _ : Bool => True)
      (fun b => ((p b).bind shuffleMessages).toMeasure) ε δ := by
  intro p dp
  have bad := (differentiallyPrivate_shuffle_iff_multiset p _ ε δ).mp dp
  have test := bad (x := false) (y := true) trivial {0} (measurableSet_singleton _)
  simp [p, PMF.pure_map, PMF.toMeasure_pure_apply] at test
  exact hd.not_ge test

end Cslib.Crypto.Privacy.ShuffleTests

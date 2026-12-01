/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.LuckyCarsIncreasing
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionPeaklessTieless

/-! # Tests for the tie-and-value bijection -/

namespace MetaMathlibExt

private def inputs : List (Fin 3 → Fin 3) :=
  [![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 1, 1], ![0, 1, 2]]

private def outputs : List (Fin 3 → Fin 3) :=
  [![2, 1, 0], ![1, 0, 1], ![1, 0, 2], ![2, 0, 1], ![0, 1, 2]]

set_option quotPrecheck false in
local notation "targetCheck" f:max =>
  (∀ k : Fin 3, k.val + 1 ≤ (Finset.univ.filter fun i => f i ≤ k).card) ∧
    (∀ i j : Fin 3, j.val = i.val + 1 → f i ≠ f j) ∧
    (∀ i j k : Fin 3, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (f i < f j ∧ f k < f j))

-- Enumerate the two domains without the map or its bijectivity theorem.
example : (Finset.univ.filter (fun f : Fin 3 → Fin 3 => Monotone f ∧ ∀ i, f i ≤ i)) =
    inputs.toFinset := by decide

example : (Finset.univ.filter fun f : Fin 3 → Fin 3 => targetCheck f) =
    outputs.toFinset ∧ outputs.Nodup := by decide

-- Manually formed outputs, including the paper's Example 29.
private lemma compute_tieValue : inputs.map (peaklessTielessOfNondecreasing 3) = outputs ∧
    peaklessTielessOfNondecreasing 6 ![0, 0, 1, 2, 3, 3] = ![5, 1, 0, 1, 2, 3] := by
  unfold peaklessTielessOfNondecreasing
  decide

example : inputs.map (peaklessTielessOfNondecreasing 3) = outputs := compute_tieValue.1

example : peaklessTielessOfNondecreasing 6 ![0, 0, 1, 2, 3, 3] = ![5, 1, 0, 1, 2, 3] :=
  compute_tieValue.2

example (f : Fin 0 → Fin 0) : peaklessTielessOfNondecreasing 0 f = f := Subsingleton.elim _ _

-- Client: lift a peakless-tieless word with a repeated positive preference.
example : ∃ f : Fin 3 → Fin 3, Monotone f ∧ (∀ i, f i ≤ i) ∧
    peaklessTielessOfNondecreasing 3 f = ![1, 0, 1] := by
  have hc : targetCheck (![1, 0, 1] : Fin 3 → Fin 3) := by decide
  obtain ⟨f, hf, he⟩ := (peaklessTielessOfNondecreasing_bijOn 3).surjOn
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isParkingFunction_iff_card_filter_le _ _).2 hc.1,
      hc.2⟩)
  obtain ⟨hp, hm⟩ := (Finset.mem_filter.mp hf).2
  exact ⟨f, hm, (isParkingFunction_iff_le_id_of_monotone hm).1 hp, he⟩

end MetaMathlibExt

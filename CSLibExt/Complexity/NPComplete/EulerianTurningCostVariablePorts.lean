/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRing

/-!
# Port positions for clause occurrences at a variable

Give each occurrence four consecutive positions and leave two additional positions at the end
of the variable's cyclic order. A positive literal places its clause half-edges at offsets zero
and one; a negative literal places them at offsets one and two. All other positions go to the
apex. Thus an unsatisfied literal pairs the two clause half-edges with each other and a satisfied
literal pairs them with apex half-edges. The fourth position in each block prevents a move
between clause half-edges of different occurrences.

This is a fixed-width variant of the sign-dependent spacing in Ellis-Monaghan et al., §3.1. The
number of positions is `4 * occurrences + 2`, so the half-degree for the junction ring is odd.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§3.1 and Observation 1)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- The two clause half-edge positions allocated to an occurrence. Positive signs use offsets
`0, 1`, and negative signs use offsets `1, 2`. -/
def occurrencePort {r : ℕ} (occ : Fin r) (positive : Bool) (side : Fin 2) : Fin (4 * r + 2) :=
  ⟨4 * occ.val + (if positive then 0 else 1) + side.val, by
    have ho := occ.isLt
    have hs := side.isLt
    split <;> omega⟩

/-- Every clause port is in the first three positions of its occurrence's block. -/
theorem occurrencePort_bounds {r : ℕ} (occ : Fin r) (positive : Bool) (side : Fin 2) :
    4 * occ.val ≤ (occurrencePort occ positive side).val ∧
      (occurrencePort occ positive side).val ≤ 4 * occ.val + 2 := by
  have hs := side.isLt
  cases positive <;> simp [occurrencePort]
  omega

/-- The alternating pairing around a variable, choosing the parity by its Boolean state. -/
def variableMate {r : ℕ} (state : Bool) (i : Fin (4 * r + 2)) : Fin (4 * r + 2) :=
  if (i.val % 2 == 0) == !state then junctionRingNext i else junctionRingPrev i

/-- In the alternating pairing, an occurrence's two clause half-edges are paired exactly when
its literal is false in the chosen state. -/
theorem variableMate_occurrence_pair_iff {r : ℕ} (occ : Fin r) (state positive : Bool) :
    variableMate state (occurrencePort occ positive 0) = occurrencePort occ positive 1 ↔
      state ≠ positive := by
  have ho := occ.isLt
  have hr : r ≠ 0 := by omega
  have he : (4 * occ.val) % 2 = 0 := by omega
  have hn : (4 * occ.val + 1) % 2 = 1 := by omega
  have hgap : 4 * occ.val ≠ 4 * occ.val + 1 + 1 := by omega
  by_cases h0 : occ.val = 0 <;> cases state <;> cases positive <;>
    simp (disch := omega) [variableMate, occurrencePort, junctionRingNext, junctionRingPrev,
      Fin.ext_iff, *]

/-- Adjacent positions that are both clause ports must belong to the same occurrence. In
particular, a turn on adjacent ports cannot join two different clause occurrences. -/
theorem occurrence_eq_of_adjacent_ports {r : ℕ} {i j : Fin r} (bi bj : Bool) (a b : Fin 2)
    (h : occurrencePort j bj b = junctionRingNext (occurrencePort i bi a) ∨
      occurrencePort j bj b = junctionRingPrev (occurrencePort i bi a)) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have ha := occurrencePort_bounds i bi a
  have hb := occurrencePort_bounds j bj b
  apply Fin.ext
  rcases h with h | h
  · have he := congrArg Fin.val h
    simp only [junctionRingNext] at he
    split at he <;> omega
  · have he := congrArg Fin.val h
    simp only [junctionRingPrev] at he
    split at he <;> omega

/-- Distinct occurrence-side pairs are assigned distinct clause ports for any sign pattern. -/
theorem occurrencePort_injective {r : ℕ} (sign : Fin r → Bool) :
    Function.Injective (fun p : Fin r × Fin 2 => occurrencePort p.1 (sign p.1) p.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have ha := occurrencePort_bounds i (sign i) a
  have hb := occurrencePort_bounds j (sign j) b
  have he := congrArg Fin.val h
  change (occurrencePort i (sign i) a).val = (occurrencePort j (sign j) b).val at he
  have hi : i.val = j.val := by omega
  have hij : i = j := Fin.ext hi
  subst j
  have hs := congrArg Fin.val h
  change 4 * i.val + (if sign i then 0 else 1) + a.val =
    4 * i.val + (if sign i then 0 else 1) + b.val at hs
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hs))

/-- Extra apex positions make the half-degree odd for any number of occurrences. -/
theorem variableRingHalfDegree_odd (r : ℕ) : Odd (2 * r + 1) := ⟨r, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

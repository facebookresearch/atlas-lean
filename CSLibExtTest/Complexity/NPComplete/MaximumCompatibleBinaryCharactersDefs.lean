/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters

open Cslib.Bioinformatics.Phylogenetics.Splits (FourGametes)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumCompatibleBinaryCharactersInstance) :
    maximumCompatibleBinaryCharactersDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumCompatibleBinaryCharactersFeasible i := by
  simp [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode]

/-- Two species and one character, with bound one. -/
private abbrev yes : MaximumCompatibleBinaryCharactersInstance := (2, [[true, false]], 1)

/-- Four species whose two characters show all four gametes, with bound two. -/
private abbrev clash : MaximumCompatibleBinaryCharactersInstance :=
  (4, [[false, false, true, true], [false, true, false, true]], 2)

/-- The one-character instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- A single character is compatible with itself, so the set `{0}` meets the bound one. -/
private theorem yes_feasible : MaximumCompatibleBinaryCharactersFeasible yes := by
  unfold MaximumCompatibleBinaryCharactersFeasible FourGametes
  decide

/-- The one-character instance is accepted. -/
example : maximumCompatibleBinaryCharactersDec (bitEncode yes) = true := by
  simp [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The two characters of `clash` show all four gametes. -/
example : FourGametes (character clash ⟨0, by decide⟩) (character clash ⟨1, by decide⟩) := by
  unfold FourGametes
  decide

/-- The two-character instance is well formed. -/
private theorem clash_wellFormed : WellFormed clash := by unfold WellFormed; decide

/-- No two compatible characters exist when the only two characters clash. -/
private theorem clash_not_feasible : ¬ MaximumCompatibleBinaryCharactersFeasible clash := by
  unfold MaximumCompatibleBinaryCharactersFeasible FourGametes
  decide

/-- The clashing instance is rejected although it is well formed. -/
example : maximumCompatibleBinaryCharactersDec (bitEncode clash) = false := by
  simp [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, clash_not_feasible]

/-- One species: feasible, yet malformed because two species are required. -/
private abbrev oneSpecies : MaximumCompatibleBinaryCharactersInstance := (1, [[true]], 1)

/-- The one-species instance satisfies the feasibility predicate. -/
private theorem oneSpecies_feasible : MaximumCompatibleBinaryCharactersFeasible oneSpecies := by
  unfold MaximumCompatibleBinaryCharactersFeasible FourGametes
  decide

/-- The one-species instance is malformed. -/
private theorem oneSpecies_not_wellFormed : ¬ WellFormed oneSpecies := by
  unfold WellFormed
  decide

/-- Well-formedness matters: the feasible one-species instance is rejected. -/
example : maximumCompatibleBinaryCharactersDec (bitEncode oneSpecies) = false := by
  simp [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, oneSpecies_not_wellFormed]

/-- Malformed: a column with fewer states than species. -/
example : ¬ WellFormed (2, [[true]], 0) := by unfold WellFormed; decide

/-- A missing state of a short column reads as `false`. -/
example : character (2, [[true]], 0) ⟨0, by decide⟩ ⟨1, by decide⟩ = false := rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumCompatibleBinaryCharactersDec [true] = false := by
  have h : bitDecode (α := MaximumCompatibleBinaryCharactersInstance) [true] = none := rfl
  simp [maximumCompatibleBinaryCharactersDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters

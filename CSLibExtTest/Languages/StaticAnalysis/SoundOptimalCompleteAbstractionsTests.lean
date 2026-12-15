/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.SoundOptimalCompleteAbstractions

/-!
# Tests for sound, optimal and complete abstractions

* The identity maps of a complete lattice form a Galois connection, through the unit and counit
  characterization.
* For identity Galois connections, the optimal abstraction of `c` is `c` itself, and `c` is a
  sound and a complete abstraction of itself.
* An analysis whose transformer is the semantic one, with identity Galois connection, is sound
  and complete for every program.
-/

@[expose] public section

namespace Cslib.AbstractInterpretation.Tests

variable (L : Type*) [CompleteLattice L]

/-- The five predicates for the identity Galois connections on `L`. -/
noncomputable abbrev idPredicates :=
  soundOptimalCompleteAbstractions L L L L OrderHom.id OrderHom.id OrderHom.id OrderHom.id

-- The identity maps form a Galois connection, by the unit and counit inequalities.
example : GaloisConnection (OrderHom.id : L →o L) (OrderHom.id : L →o L) :=
  ((idPredicates L).2.1.2 ⟨fun _ => le_rfl, fun _ => le_rfl⟩)

-- For identity Galois connections, `c` is a sound, the optimal, and a complete abstraction of
-- itself.
example (c : L →o L) :
    (idPredicates L).1.sound c c ∧ (idPredicates L).1.optimal c c ∧
      (idPredicates L).1.complete c c := by
  have hgc : GaloisConnection (OrderHom.id : L →o L) (OrderHom.id : L →o L) :=
    GaloisConnection.id
  obtain ⟨hs, ho, hc⟩ := (idPredicates L).2.2.2.1 hgc hgc c c
  exact ⟨hs.2 fun _ => le_rfl, ho.2 rfl, hc.2 fun _ => le_rfl⟩

-- An analysis with the semantic transformer itself is sound and complete for every program.
example (c : L →o L) :
    (idPredicates L).1.programSound c c ∧ (idPredicates L).1.programComplete c c := by
  obtain ⟨hs, hc⟩ := (idPredicates L).2.2.2.2 GaloisConnection.id c c
  exact ⟨hs.2 le_rfl, hc.2 le_rfl⟩

end Cslib.AbstractInterpretation.Tests

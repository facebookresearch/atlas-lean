/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

namespace Chemistry.TetrahedralConfigurationWanted

/-- Proper tetrahedral rotations move labels by inverse reindexing of vertex addresses:
`(r • p) w = p (r⁻¹ w)`. This is a definition, not an instance, so that importing the module
does not add a second action of the alternating group on `Fin 4 ≃ L`. -/
def placementMulAction (L : Type*) :
    MulAction (alternatingGroup (Fin 4)) (Fin 4 ≃ L) where
  smul r p := (r.val⁻¹).trans p
  one_smul p := by
    ext v
    rfl
  mul_smul r s p := by
    ext v
    rfl

/-- The configuration of a bijective labeling is its orbit under proper rotations. -/
def configuration (L : Type*) (p : Fin 4 ≃ L) : Set (Fin 4 ≃ L) :=
  letI := placementMulAction L
  MulAction.orbit (alternatingGroup (Fin 4)) p

/-- **Configurations of a labeled tetrahedral center.** Number the vertices of a fixed regular
tetrahedron by `Fin 4`. In this finite model its proper rotation group is
`alternatingGroup (Fin 4)`: proper rotations induce exactly the even vertex permutations.
A placement `p : Fin 4 ≃ L` supplies four distinct labels, each used once. Its configuration
is the orbit `configuration L p`; a placement `q` belongs to it exactly when a proper rotation
superimposes the placements with each label matched to itself, `q (r v) = p v` at every vertex.
Vertex numbers remain reference addresses, while the action sends the label at `v` to `r v`:
`(r • p) w = p (r⁻¹ w)`. Reflections and renaming labels are excluded.

Sources: J. S. Milne, *Group Theory*, v4.01, chapter 4, “Orbits,” p. 58,
https://www.jmilne.org/math/CourseNotes/GT.pdf#page=58;
John McMurry, *Organic Chemistry*, 10th ed., §5.1, Figs. 5.2–5.3,
https://openstax.org/books/organic-chemistry/pages/5-1-enantiomers-and-the-tetrahedral-carbon;
Dana C. Ernst, *An Inquiry-Based Approach to Abstract Algebra*, §4.4, Remark 4.4.1,
https://math.libretexts.org/Bookshelves/Abstract_and_Geometric_Algebra/An_Inquiry-Based_Approach_to_Abstract_Algebra_%28Ernst%29/04%3A_Families_of_Groups/4.04%3A_Alternating_Groups.
-/
public theorem_wanted tetrahedral_configuration (L : Type*) (p q : Fin 4 ≃ L) :
    q ∈ configuration L p ↔
      ∃ r : alternatingGroup (Fin 4), ∀ v : Fin 4, q (r.val v) = p v

end Chemistry.TetrahedralConfigurationWanted

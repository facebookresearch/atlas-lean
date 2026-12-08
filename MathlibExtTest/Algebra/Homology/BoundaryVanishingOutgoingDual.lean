/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.BoundaryVanishingNonzeroObstruction

/-!
# The outgoing dual obstruction

The native opposite of the old integer identity cone has a nonzero
outgoing crossing differential at degree zero. Its incoming comparison
exists, but the outgoing vanishing condition and canonical inclusion
fail. This separates the two actual boundary conditions using the native
opposite complex and embedding.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace BoundaryVanishingOutgoingDual

abbrev e := BoundaryVanishingNonzeroObstruction.e.op
abbrev K := BoundaryVanishingNonzeroObstruction.K.op
abbrev d := (ComplexShape.up ℤ).symm

theorem outgoing_crossing_nonzero : K.d (0 : ℤ) (-1) ≠ 0 := by
  intro h
  change (BoundaryVanishingNonzeroObstruction.K.d (-1) 0).op = 0 at h
  exact BoundaryVanishingNonzeroObstruction.crossing_d_nonzero
    (Quiver.Hom.op_inj (by simpa only [← op_zero] using h))

theorem outgoing_at_zero_fails :
    ¬ (e.BoundaryLE (0 : ℕ) → K.d (e.f 0) (d.next (e.f 0)) = 0) := by
  intro h
  have hr : d.Rel (e.f 0) (-1) := by change (-1 : ℤ) + 1 = 0; omega
  have hb : e.BoundaryLE (0 : ℕ) := e.boundaryLE hr (by
    intro i hi
    change (i : ℤ) = -1 at hi
    omega)
  have hn := d.next_eq' hr
  have hz := h hb
  exact outgoing_crossing_nonzero (by simpa only [hn] using hz)

def incomingProjection :=
  πStupidTruncOfBoundaryVanishing K e (incomingBoundaryVanishing_of_isTruncLE K e)

theorem no_canonical_inclusion
    (f : K.stupidTrunc e ⟶ K)
    (himage : f.f (0 : ℤ) = (K.stupidTruncXIso e (i := 0) rfl).hom)
    (houtside : f.f (-1) = 0) : False := by
  have hc := f.comm 0 (-1)
  rw [himage, houtside, comp_zero] at hc
  apply outgoing_crossing_nonzero
  apply (cancel_epi (K.stupidTruncXIso e (i := 0) rfl).hom).1
  simpa only [comp_zero] using hc

example : e.IsTruncLE := inferInstance
example : ¬ e.IsTruncGE := by
  intro h
  letI := h
  exact outgoing_at_zero_fails (outgoingBoundaryVanishing_of_isTruncGE K e 0)

end BoundaryVanishingOutgoingDual

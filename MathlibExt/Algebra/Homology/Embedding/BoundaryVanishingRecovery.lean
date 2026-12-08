/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingComparison
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingCycles

/-!
# Recovery of the native geometric comparison APIs

Geometric closure supplies the actual boundary-vanishing conditions and
recovers the original native inclusion and projection maps. At a degree
with represented predecessor and successor, the local cycles, opcycles
and homology isomorphisms are the existing native restriction comparisons.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]

section GlobalComparison

variable [HasZeroObject C]

variable [e.IsTruncGE] in
theorem ιStupidTruncOfBoundaryVanishing_eq_native :
    ιStupidTruncOfBoundaryVanishing K e (outgoingBoundaryVanishing_of_isTruncGE K e) =
      K.ιStupidTrunc e := by
  ext i'
  rfl

variable [e.IsTruncLE] in
theorem πStupidTruncOfBoundaryVanishing_eq_native :
    πStupidTruncOfBoundaryVanishing K e (incomingBoundaryVanishing_of_isTruncLE K e) =
      K.πStupidTrunc e := by
  classical
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    change (πStupidTruncOfBoundaryVanishing K e
      (incomingBoundaryVanishing_of_isTruncLE K e)).f (e.f i) = K.πStupidTruncf e (e.f i)
    rw [πStupidTruncOfBoundaryVanishing_f_image, πStupidTruncf_eq, stupidTruncXIso_rfl]
  · exact (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_tgt _ _

end GlobalComparison

section LocalComparison

variable (j : I) [K.HasHomology (e.f j)] [(K.restriction e).HasHomology j]

theorem restrictionCyclesIsoOfBoundaryVanishing_eq_native
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hnext : d.next (e.f j) = e.f (c.next j)) :
    restrictionCyclesIsoOfBoundaryVanishing K e j hout = K.restrictionCyclesIsoAt e j hnext := by
  classical
  have hb : ¬ e.BoundaryLE j := by
    intro hb
    exact hb.notMem hb.1 (c.next j) hnext.symm
  simp only [restrictionCyclesIsoOfBoundaryVanishing, dif_neg hb]

theorem restrictionOpcyclesIsoOfBoundaryVanishing_eq_native
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (hprev : d.prev (e.f j) = e.f (c.prev j)) :
    restrictionOpcyclesIsoOfBoundaryVanishing K e j hin = K.restrictionOpcyclesIsoAt e j hprev := by
  classical
  have hb : ¬ e.BoundaryGE j := by
    intro hb
    exact hb.notMem hb.1 (c.prev j) hprev.symm
  simp only [restrictionOpcyclesIsoOfBoundaryVanishing, dif_neg hb]

theorem restrictionHomologyIsoOfBoundaryVanishing_eq_native
    (hout : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hin : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (hprev : d.prev (e.f j) = e.f (c.prev j))
    (hnext : d.next (e.f j) = e.f (c.next j)) :
    restrictionHomologyIsoOfBoundaryVanishing K e j hout hin =
      K.restrictionHomologyIsoAt e j hprev hnext := by
  apply Iso.ext
  apply (cancel_epi ((K.restriction e).homologyπ j)).1
  change (K.restriction e).homologyπ j ≫ restrictionHomologyMapOfBoundaryVanishing K e j hout =
    (K.restriction e).homologyπ j ≫ (K.restrictionHomologyIsoAt e j hprev hnext).hom
  rw [homologyπ_restrictionHomologyMapOfBoundaryVanishing,
    K.homologyπ_restrictionHomologyIsoAt_hom e j hprev hnext,
    restrictionCyclesIsoOfBoundaryVanishing_eq_native K e j hout hnext]

end LocalComparison

end HomologicalComplex

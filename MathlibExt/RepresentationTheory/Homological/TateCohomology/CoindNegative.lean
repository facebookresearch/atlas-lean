/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Shapiro's lemma for Tate cohomology in degrees `≤ -2`

Let `k` be a commutative ring, `G` a finite group, `H ≤ G` a subgroup and `B` a `k`-linear
`H`-representation. For `n ≥ 1`, this file gives Shapiro's isomorphism
`Ĥ^{-(n+1)}(G, Coind_H^G B) ≅ Ĥ^{-(n+1)}(H, B)` on Mathlib's Tate cohomology `tateCohomology`.

## Main results

* `TateCohomology.coindIsoNeg`: the isomorphism, the composite of
  - `Coind_H^G B ≅ Ind_H^G B` (`(Rep.indCoindIso B).symm`, as `H` has finite index),
  - the identification `TateCohomology.isoGroupHomology` of `Ĥ^{-(n+1)}` with `H_n` for `G`,
  - Shapiro's isomorphism `groupHomology.indIso H B n : H_n(G, Ind_H^G B) ≅ H_n(H, B)`,
  - and `TateCohomology.isoGroupHomology` for `H`.
* `TateCohomology.coindIsoNeg_hom_comp_isoGroupHomology_hom`: under the identifications
  `TateCohomology.isoGroupHomology`, it is the map on group homology induced by
  `(Rep.indCoindIso B).inv`, followed by `(groupHomology.indIso H B n).hom`.

## Scope

Degrees `n ≥ 1` of `Ĥ^{-(n+1)}`, that is Tate degrees `≤ -2`, only. Not covered: Tate degrees
`-1` and `0`, naturality in `B`, and the compatibility with the connecting homomorphisms
`TateCohomology.δ`. Degrees `≥ 1` are `TateCohomology.coindIso`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition 2.3: Chapter I, §6, the Remark after Proposition (1.6.4), p. 63.
-/

@[expose] public section

universe u

open CategoryTheory Rep

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (H : Subgroup G) [Fintype H]

/-- Shapiro's lemma for Tate cohomology in degrees `≤ -2`: for a finite group `G`, a subgroup `H`,
an `H`-representation `B` and `n ≥ 1`, the isomorphism
`Ĥ^{-(n+1)}(G, Coind_H^G B) ≅ Ĥ^{-(n+1)}(H, B)` obtained from `Coind_H^G B ≅ Ind_H^G B`
(`(Rep.indCoindIso B).symm`), Shapiro's isomorphism `groupHomology.indIso H B n` on group
homology, and the identifications `TateCohomology.isoGroupHomology` of `Ĥ^{-(n+1)}` with `H_n`
for `G` and for `H`. -/
noncomputable def coindIsoNeg (B : Rep.{u} k H) (n : ℕ) [NeZero n] :
    tateCohomology (coind H.subtype B) (-(n + 1 : ℤ)) ≅ tateCohomology B (-(n + 1 : ℤ)) := by
  classical
  exact (tateCohomologyFunctor (-(n + 1 : ℤ))).mapIso (indCoindIso B).symm ≪≫
    (isoGroupHomology (-(n + 1 : ℤ)) n rfl).app (ind H.subtype B) ≪≫
    groupHomology.indIso H B n ≪≫ ((isoGroupHomology (-(n + 1 : ℤ)) n rfl).app B).symm

/-- Under the identifications `TateCohomology.isoGroupHomology`, the isomorphism
`TateCohomology.coindIsoNeg H B n` is the map induced by `Coind_H^G B ≅ Ind_H^G B` followed by
Shapiro's isomorphism `groupHomology.indIso H B n`. -/
theorem coindIsoNeg_hom_comp_isoGroupHomology_hom (B : Rep.{u} k H) (n : ℕ) [NeZero n] :
    (coindIsoNeg H B n).hom ≫ (isoGroupHomology (-(n + 1 : ℤ)) n rfl).hom.app B =
      (isoGroupHomology (-(n + 1 : ℤ)) n rfl).hom.app (coind H.subtype B) ≫
        (groupHomology.functor k G n).map (by classical exact (indCoindIso B).inv) ≫
          (groupHomology.indIso H B n).hom := by
  classical
  simp only [coindIsoNeg, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_app]
  rw [← Category.assoc, (isoGroupHomology (-(n + 1 : ℤ)) n rfl).hom.naturality,
    Category.assoc]
  congr 2

end TateCohomology

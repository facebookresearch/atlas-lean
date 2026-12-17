/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Hyperderived readers through an original injective replacement

Let `G : D ⥤ E` be additive, and let `i : K ⟶ L` be a quasi-isomorphism from a
bounded-below complex to a bounded-below complex of injective objects. The canonical
right-derived unit at `K` is the map induced by `G(i)`, followed by the unit at `L` and
the inverse of the derived image of `i`.

Consequently, the unit at `K` is invertible exactly when `G(i)` is a quasi-isomorphism.
This criterion specifies the comparison needed for a complex of `G`-acyclic objects;
termwise acyclicity is a separate sufficient-condition problem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.Plus

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

/-- **Quasi-isomorphisms and \(Q\).**

The bounded-below localization detects quasi-isomorphisms of the original
cochain complexes.

Source: derived here. -/
theorem isIso_Q_map_iff_quasiIso {K L : CochainComplex.Plus D} (f : K ⟶ L) :
    IsIso ((DerivedCategory.Plus.Q (C := D)).map f) ↔ QuasiIso f.hom := by
  rw [← isIso_iff_of_reflects_iso _ (DerivedCategory.Plus.ι (C := D))]
  change IsIso (DerivedCategory.Q.map f.hom) ↔ QuasiIso f.hom
  exact DerivedCategory.isIso_Q_map_iff_quasiIso f.hom

end CochainComplex.Plus

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive]

/-- **The unit through \(K\to L\).**

Normalization of the canonical right-derived unit using an original
quasi-isomorphism into a bounded-below injective complex.

Source: derived here. -/
theorem rightDerivedFunctorPlusUnit_eq_injective_replacement
    (K : CochainComplex.Plus D) (L : CochainComplex.Plus (InjectiveObject D))
    (i : K ⟶ (InjectiveObject.ι D).mapCochainComplexPlus.obj L) [QuasiIso i.hom] :
    letI : IsIso ((DerivedCategory.Plus.Q (C := D)).map i) :=
      (CochainComplex.Plus.isIso_Q_map_iff_quasiIso i).2 inferInstance
    G.rightDerivedFunctorPlusUnit.app K =
      (DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) ≫
        G.rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι D).mapCochainComplexPlus.obj L) ≫
        inv (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i)) := by
  letI : IsIso ((DerivedCategory.Plus.Q (C := D)).map i) :=
    (CochainComplex.Plus.isIso_Q_map_iff_quasiIso i).2 inferInstance
  change G.rightDerivedFunctorPlusUnit.app K = _
  have h := G.rightDerivedFunctorPlusUnit.naturality i
  change (DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) ≫
      G.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι D).mapCochainComplexPlus.obj L) =
    G.rightDerivedFunctorPlusUnit.app K ≫
      G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i) at h
  rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **Invertibility of \(\eta_K\).**

The canonical unit at the original complex is invertible precisely when the
coefficient functor maps its specified injective replacement to a quasi-isomorphism.

Source: derived here. -/
theorem isIso_rightDerivedFunctorPlusUnit_iff_quasiIso_mapped_replacement
    (K : CochainComplex.Plus D) (L : CochainComplex.Plus (InjectiveObject D))
    (i : K ⟶ (InjectiveObject.ι D).mapCochainComplexPlus.obj L) [QuasiIso i.hom] :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) ↔
      QuasiIso (G.mapCochainComplexPlus.map i).hom := by
  letI : IsIso ((DerivedCategory.Plus.Q (C := D)).map i) :=
    (CochainComplex.Plus.isIso_Q_map_iff_quasiIso i).2 inferInstance
  have h := G.rightDerivedFunctorPlusUnit.naturality i
  change (DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) ≫
      G.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι D).mapCochainComplexPlus.obj L) =
    G.rightDerivedFunctorPlusUnit.app K ≫
      G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i) at h
  constructor
  · intro hK
    letI := hK
    have hm : (DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) =
        G.rightDerivedFunctorPlusUnit.app K ≫
          G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i) ≫
          inv (G.rightDerivedFunctorPlusUnit.app
            ((InjectiveObject.ι D).mapCochainComplexPlus.obj L)) := by
      calc
        _ = ((DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) ≫
            G.rightDerivedFunctorPlusUnit.app
              ((InjectiveObject.ι D).mapCochainComplexPlus.obj L)) ≫
            inv (G.rightDerivedFunctorPlusUnit.app
              ((InjectiveObject.ι D).mapCochainComplexPlus.obj L)) := by simp
        _ = (G.rightDerivedFunctorPlusUnit.app K ≫
            G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i)) ≫
            inv (G.rightDerivedFunctorPlusUnit.app
              ((InjectiveObject.ι D).mapCochainComplexPlus.obj L)) := by rw [h]
        _ = _ := Category.assoc _ _ _
    haveI : IsIso ((DerivedCategory.Plus.Q (C := E)).map
        (G.mapCochainComplexPlus.map i)) := by
      rw [hm]
      infer_instance
    exact (CochainComplex.Plus.isIso_Q_map_iff_quasiIso
      (G.mapCochainComplexPlus.map i)).1 inferInstance
  · intro hi
    letI : IsIso ((DerivedCategory.Plus.Q (C := E)).map
        (G.mapCochainComplexPlus.map i)) :=
      (CochainComplex.Plus.isIso_Q_map_iff_quasiIso
        (G.mapCochainComplexPlus.map i)).2 hi
    have hn := rightDerivedFunctorPlusUnit_eq_injective_replacement G K L i
    change G.rightDerivedFunctorPlusUnit.app K = _ at hn
    rw [hn]
    infer_instance

/-- **The \(H^n\) replacement reader.**

A specified reader into the original mapped complex commutes with replacement
and the canonical right-derived unit.

Source: derived here. -/
theorem rightDerivedFunctorPlusUnit_reader_replacement
    (K : CochainComplex.Plus D) (L : CochainComplex.Plus (InjectiveObject D))
    (i : K ⟶ (InjectiveObject.ι D).mapCochainComplexPlus.obj L)
    {U : DerivedCategory.Plus E}
    (r : U ⟶ (DerivedCategory.Plus.Q (C := E)).obj (G.mapCochainComplexPlus.obj K)) :
    r ≫ G.rightDerivedFunctorPlusUnit.app K ≫
        G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i) =
      r ≫ (DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) ≫
        G.rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι D).mapCochainComplexPlus.obj L) := by
  have h := G.rightDerivedFunctorPlusUnit.naturality i
  change (DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map i) ≫
      G.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι D).mapCochainComplexPlus.obj L) =
    G.rightDerivedFunctorPlusUnit.app K ≫
      G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map i) at h
  rw [← h]

end CategoryTheory.Functor

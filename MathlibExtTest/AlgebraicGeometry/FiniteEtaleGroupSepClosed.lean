/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteEtaleGroupSepClosed

/-!
# Tests for finite étale group schemes over separably closed fields
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.FiniteEtaleGroupSepClosed

open CategoryTheory CartesianMonoidalCategory MonoidalCategory _root_.AlgebraicGeometry

universe u

/-- A finite étale group scheme over a separably closed field is isomorphic, as a group object, to
the constant group scheme on a finite group. -/
example (k : Type u) [Field k] [IsSepClosed k] (F : Over (Spec (.of k))) [GrpObj F]
    [IsFinite F.hom] [Etale F.hom] :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (e : F ≅ Scheme.constant (Spec (.of k)) P),
      IsMonHom e.hom :=
  ⟨_, Scheme.groupOfIsoConstant (Scheme.finiteEtaleIsoConstant F), inferInstance,
    Scheme.finiteEtaleIsoConstant F, Scheme.isMonHom_finiteEtaleIsoConstant F⟩

/-- Its `k`-points are its `K`-points for every field extension `K/k`; for `K = k̄`, the map
`F(k) → F(k̄)` is a bijection. -/
example (k K : Type u) [Field k] [IsSepClosed k] [Field K] [Algebra k K]
    (F : Over (Spec (.of k))) [IsFinite F.hom] [Etale F.hom] :
    Function.Bijective fun f : 𝟙_ (Over (Spec (.of k))) ⟶ F ↦
      toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≫ f := by
  have : ConnectedSpace (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))).left :=
    inferInstanceAs (ConnectedSpace (Spec (.of K)))
  exact Scheme.bijective_toUnit_comp_of_iso_constant (Scheme.finiteEtaleIsoConstant F) _

end MathlibExtTest.AlgebraicGeometry.FiniteEtaleGroupSepClosed

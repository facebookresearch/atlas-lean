/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.IdealSheaf.GenericFibreClosure

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

example {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] : IsSchemeTheoreticallyDominant f.toImage :=
  inferInstance

example {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Mono f] (I : X.IdealSheafData)
    [QuasiCompact (I.subschemeι ≫ f)] :
    (I.subschemeι ≫ f).ker.comap f = I :=
  Scheme.IdealSheafData.comap_ker_subschemeι_comp_of_flat_of_mono f I

example {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {𝒳 : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of R))
    (I : (pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K)))).IdealSheafData)
    [QuasiCompact (I.subschemeι ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))] :
    (I.subschemeι ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))).ker.comap
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = I :=
  Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing p I

-- The fraction field `FractionRing R`, with a closed subscheme given as the kernel of a closed
-- immersion into the generic fibre.
example {R : Type u} [CommRing R] [IsDomain R] {𝒳 F : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of R))
    (i : F ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))
    [QuasiCompact (i.ker.subschemeι ≫
      pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))] :
    (i.ker.subschemeι ≫
        pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))).ker.comap
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))) = i.ker :=
  Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing p i.ker

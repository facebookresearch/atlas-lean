/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierStabilizerGroupSquare
public import MathlibExt.RepresentationTheory.CoinducedGroupSquare
public import MathlibExt.RepresentationTheory.RestrictionGroupSquare
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedStabilizerEvaluation

/-!
# **Stabilizer evaluation commutes with arbitrary subgroup squares**

Let \(f:G\to G'\), \(\alpha:H\to H'\), and \(\beta:K\to K'\) commute
with the subgroup inclusions. A coefficient map \(\psi:\alpha^*B'\to B\)
gives maps between the original and stabilizer-coinduced representations.
The actual evaluation maps \(F\mapsto(k\mapsto F(tk))\) commute with
this square, and so do their maps in every cohomological degree.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G G' : Type u} [CommRing k] [Group G] [Group G']
variable {H K : Subgroup G} {H' K' : Subgroup G'}

/-- **The given group square induces the original coinduction restriction map.**
The map \(\beta^*(\operatorname{Coind}_{H'}^{G'}B'|_{K'})
\to\operatorname{Coind}_H^G B|_K\) has the original reader
\(F\mapsto(x\mapsto\psi(F(fx)))\).

Source: derived here.
-/
def schreierCoinducedGroupSquareUpper (f : G →* G') (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B) :
    res β (res K'.subtype (coind H'.subtype B')) ⟶ res K.subtype (coind H.subtype B) :=
  restrictionGroupSquare.{u, u} K.subtype K'.subtype f β hK.symm
      (𝟙 (res f (coind H'.subtype B'))) ≫
    (resFunctor K.subtype).map
      (coinducedGroupSquare.{u, u} H.subtype H'.subtype α f hH.symm ψ)

/-- **The upper reader uses the actual group map and coefficient.**
For \(x\in G\), the value is \(\psi(F(fx))\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedGroupSquareUpper_apply (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B)
    (F : coind H'.subtype B') (x : G) :
    ((schreierCoinducedGroupSquareUpper f α β hH hK ψ).hom F).1 x = ψ.hom (F.1 (f x)) := by
  change ((coinducedGroupSquare.{u, u} H.subtype H'.subtype α f hH.symm ψ).hom F).1 x = _
  rw [coinducedGroupSquare_apply]

/-- **The actual stabilizer square induces its coinduction map.**
The map uses \(\sigma_t:J_t\to J'_{f(t)}\), the original \(\beta\),
and the coefficient restriction of \(\psi\).

Source: derived here.
-/
def schreierCoinducedGroupSquareLower (f : G →* G') (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B) (t : G) :
    res β (coind (Subgroup.schreierStabilizer H' K' (f t)).subtype
      (res (Subgroup.schreierStabilizerConjHom H' K' (f t)) B')) ⟶
    coind (Subgroup.schreierStabilizer H K t).subtype
      (res (Subgroup.schreierStabilizerConjHom H K t) B) :=
  coinducedGroupSquare.{u, u} (Subgroup.schreierStabilizer H K t).subtype
    (Subgroup.schreierStabilizer H' K' (f t)).subtype
    (Subgroup.schreierStabilizerGroupSquare f α β hH hK t) β
    (Subgroup.schreierStabilizerGroupSquare_subtype f α β hH hK t).symm
    (restrictionGroupSquare.{u, u} (Subgroup.schreierStabilizerConjHom H K t)
      (Subgroup.schreierStabilizerConjHom H' K' (f t)) α
      (Subgroup.schreierStabilizerGroupSquare f α β hH hK t)
      (Subgroup.schreierStabilizerGroupSquare_conjugation f α β hH hK t) ψ)

/-- **The lower reader is the same original coefficient evaluation.**
For \(x\in K\), its value is \(\psi(F(\beta x))\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedGroupSquareLower_apply (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B) (t : G)
    (F : coind (Subgroup.schreierStabilizer H' K' (f t)).subtype
      (res (Subgroup.schreierStabilizerConjHom H' K' (f t)) B')) (x : K) :
    ((schreierCoinducedGroupSquareLower f α β hH hK ψ t).hom F).1 x = ψ.hom (F.1 (β x)) := by
  rw [schreierCoinducedGroupSquareLower, coinducedGroupSquare_apply,
    restrictionGroupSquare_apply]

/-- **The original stabilizer evaluations commute with the actual group square.**
The equality is \(\operatorname{CoindSquare};\tau_t
=\tau'_{f(t)}|_K;\operatorname{StabilizerSquare}\).

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_groupSquare (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B) (t : G) :
    schreierCoinducedGroupSquareUpper f α β hH hK ψ ≫
        schreierCoinducedStabilizerMap B K t =
      (resFunctor β).map (schreierCoinducedStabilizerMap B' K' (f t)) ≫
        schreierCoinducedGroupSquareLower f α β hH hK ψ t := by
  ext F x
  change ((schreierCoinducedStabilizerMap B K t).hom
      ((schreierCoinducedGroupSquareUpper f α β hH hK ψ).hom F)).1 x =
    ((schreierCoinducedGroupSquareLower f α β hH hK ψ t).hom
      ((schreierCoinducedStabilizerMap B' K' (f t)).hom F)).1 x
  rw [schreierCoinducedStabilizerMap_apply, schreierCoinducedGroupSquareUpper_apply,
    schreierCoinducedGroupSquareLower_apply, schreierCoinducedStabilizerMap_apply, map_mul]
  rw [congrArg (fun m : K →* G' => m x) hK]

/-- **The actual group square induces the same cochain-complex square.**
The original maps of \(C^*(K,-)\) commute with both stabilizer evaluations.

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_groupSquare_cochains (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B) (t : G) :
    cochainsMap (MonoidHom.id K) (schreierCoinducedGroupSquareUpper f α β hH hK ψ) ≫
        cochainsMap (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) =
      cochainsMap (MonoidHom.id K)
        ((resFunctor β).map (schreierCoinducedStabilizerMap B' K' (f t))) ≫
        cochainsMap (MonoidHom.id K) (schreierCoinducedGroupSquareLower f α β hH hK ψ t) := by
  rw [← cochainsMap_id_comp, ← cochainsMap_id_comp, schreierCoinducedStabilizerMap_groupSquare]

/-- **Every degree of ordinary cohomology carries the same actual group square.**
Taking \(H^n(K,-)\) of the given maps preserves the commuting square.

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_groupSquare_cohomology (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{u} k H} {B' : Rep.{u} k H'} (ψ : res α B' ⟶ B) (t : G) (n : ℕ) :
    map (MonoidHom.id K) (schreierCoinducedGroupSquareUpper f α β hH hK ψ) n ≫
        map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n =
      map (MonoidHom.id K)
        ((resFunctor β).map (schreierCoinducedStabilizerMap B' K' (f t))) n ≫
        map (MonoidHom.id K) (schreierCoinducedGroupSquareLower f α β hH hK ψ t) n := by
  rw [← map_id_comp, ← map_id_comp, schreierCoinducedStabilizerMap_groupSquare]

end groupCohomology

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoinducedGroupSquare
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedStabilizerEvaluation

/-!
# **Actual stabilizer and coinduction restriction along a subgroup tower**

For \(K\le L\le G\), let \(J_t^K\) and \(J_t^L\) be the original
conjugation stabilizers of \(H\). The first is the preimage of the second
under \(K\to L\). Their subgroup maps and conjugation maps form an actual
commuting square. Coinduction along that square intertwines the original
evaluation maps \(f\mapsto(k\mapsto f(tk))\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H K L : Subgroup G}

/-- **The tower stabilizer is the actual preimage subgroup.** For \(K\le L\),
\(J_t^K=(\iota_K^L)^{-1}(J_t^L)\).

Source: derived here.
-/
theorem schreierStabilizer_tower_comap (h : K ≤ L) (t : G) :
    (Subgroup.schreierStabilizer H L t).comap (Subgroup.inclusion h) =
      Subgroup.schreierStabilizer H K t := rfl

/-- **The stabilizer tower map is the original subgroup-preimage homomorphism.**
The map \(J_t^K\to J_t^L\) sends each stabilizer element to the same
ambient group element through \(K\to L\).

Source: derived here.
-/
def schreierStabilizerTowerHom (h : K ≤ L) (t : G) :
    Subgroup.schreierStabilizer H K t →* Subgroup.schreierStabilizer H L t :=
  (Subgroup.inclusion h).subgroupComap (Subgroup.schreierStabilizer H L t)

/-- **The actual stabilizer inclusions commute with the subgroup tower.**
The equality is \(\iota_{J^L}\sigma_t=\iota_K^L\iota_{J^K}\).

Source: derived here.
-/
theorem schreierStabilizerTowerHom_square (h : K ≤ L) (t : G) :
    (Subgroup.inclusion h).comp (Subgroup.schreierStabilizer H K t).subtype =
      (Subgroup.schreierStabilizer H L t).subtype.comp (schreierStabilizerTowerHom h t) := rfl

/-- **The conjugation maps retain the same original factor.**
The equality is \(c_t^L\sigma_t=c_t^K\).

Source: derived here.
-/
theorem schreierStabilizerTowerHom_conjugation (h : K ≤ L) (t : G) :
    (Subgroup.schreierStabilizerConjHom H L t).comp (schreierStabilizerTowerHom h t) =
      Subgroup.schreierStabilizerConjHom H K t := rfl

/-- **The actual commuting square gives stabilizer-coinduction restriction.**
For \(B\in\operatorname{Rep}_k(H)\), the map
\((\operatorname{Coind}_{J_t^L}^L(c_t^{L*}B))|_K
\to\operatorname{Coind}_{J_t^K}^K(c_t^{K*}B)\) is the existing adjunction
map of the given group square and identity coefficient.

Source: derived here.
-/
def schreierStabilizerCoinducedRestriction (B : Rep.{u} k H) (h : K ≤ L) (t : G) :
    res (Subgroup.inclusion h)
      (coind (Subgroup.schreierStabilizer H L t).subtype
        (res (Subgroup.schreierStabilizerConjHom H L t) B)) ⟶
      coind (Subgroup.schreierStabilizer H K t).subtype
        (res (Subgroup.schreierStabilizerConjHom H K t) B) :=
  coinducedGroupSquare.{u, u} (Subgroup.schreierStabilizer H K t).subtype
    (Subgroup.schreierStabilizer H L t).subtype (schreierStabilizerTowerHom h t)
    (Subgroup.inclusion h) (schreierStabilizerTowerHom_square h t)
    (𝟙 (res (Subgroup.schreierStabilizerConjHom H K t) B))

/-- **The coinduced tower reader is the original subgroup restriction.**
For \(F\) and \(x\in K\), its value is \(F(\iota_K^L x)\).

Source: derived here.
-/
@[simp]
theorem schreierStabilizerCoinducedRestriction_apply (B : Rep.{u} k H)
    (h : K ≤ L) (t : G)
    (F : coind (Subgroup.schreierStabilizer H L t).subtype
      (res (Subgroup.schreierStabilizerConjHom H L t) B)) (x : K) :
    ((schreierStabilizerCoinducedRestriction B h t).hom F).1 x = F.1 (Subgroup.inclusion h x) := by
  rw [schreierStabilizerCoinducedRestriction, coinducedGroupSquare_apply]
  rfl

/-- **The original evaluation maps commute with the actual subgroup tower.**
The equality is \(\tau_t^L|_K;\operatorname{CoindRes}=\tau_t^K\).

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_tower (B : Rep.{u} k H) (h : K ≤ L) (t : G) :
    (resFunctor (Subgroup.inclusion h)).map (schreierCoinducedStabilizerMap B L t) ≫
        schreierStabilizerCoinducedRestriction B h t =
      schreierCoinducedStabilizerMap B K t := by
  ext F x
  rw [schreierStabilizerCoinducedRestriction_apply,
    schreierCoinducedStabilizerMap_apply, schreierCoinducedStabilizerMap_apply]

/-- **Every original cohomological degree carries the same restriction square.**
Taking \(H^n\) of the actual tower map gives
\(H^n(\tau_t^L|_K);H^n(\operatorname{CoindRes})=H^n(\tau_t^K)\).

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_tower_cohomology (B : Rep.{u} k H)
    (h : K ≤ L) (t : G) (n : ℕ) :
    map (MonoidHom.id K)
        ((resFunctor (Subgroup.inclusion h)).map (schreierCoinducedStabilizerMap B L t)) n ≫
      map (MonoidHom.id K) (schreierStabilizerCoinducedRestriction B h t) n =
        map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n := by
  rw [← map_id_comp, schreierCoinducedStabilizerMap_tower]

end groupCohomology

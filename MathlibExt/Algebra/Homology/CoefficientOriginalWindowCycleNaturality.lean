/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalWindowSystemComposition
public import Mathlib.Algebra.Homology.Additive

/-!
# Natural coefficient transformations of original cycle cuts

An actual natural transformation between additive module-category functors
induces native cochain maps on every original total and window complex. Their
projection and bonding squares are its native naturality squares. Restriction
to the original cycle kernels gives coefficient-natural cut and bond diagrams.
This construction requires no lift, exactness, or expected comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    (F G : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [G.Additive]
    (T : CochainComplex (ModuleCat.{u} R) ℤ)
    (W : ℕ → CochainComplex (ModuleCat.{u} R) ℤ)
    (q : ∀ r, T ⟶ W r) (bond : ∀ r, W (r + 1) ⟶ W r)

/-- **Actual coefficient transformation of an original window system.**

For \(η:F\to G\), the total and windows use the native maps \((η_c)_T\)
and \((η_c)_{W_r}\), with both original naturality squares.

Source: derived here.
-/
def coefficientOriginalWindowSystemHom (η : F ⟶ G) :
    OriginalWindowSystemHom
      (fun r => (F.mapHomologicalComplex (.up ℤ)).map (q r))
      (fun r => (G.mapHomologicalComplex (.up ℤ)).map (q r))
      (fun r => (F.mapHomologicalComplex (.up ℤ)).map (bond r))
      (fun r => (G.mapHomologicalComplex (.up ℤ)).map (bond r)) where
  total := (NatTrans.mapHomologicalComplex η (.up ℤ)).app T
  window r := (NatTrans.mapHomologicalComplex η (.up ℤ)).app (W r)
  projection_comm r := (NatTrans.mapHomologicalComplex η (.up ℤ)).naturality (q r)
  bond_comm r := (NatTrans.mapHomologicalComplex η (.up ℤ)).naturality (bond r)

/-- **Actual coefficient-natural original cycle cut.**

The original cycle restrictions satisfy
\(Z^n(η_{W_r})Z^n(F_cq_r)=Z^n(G_cq_r)Z^n(η_T)\), in linear-map order.

Source: derived here.
-/
theorem coefficientOriginalWindowCycleCut_naturality (η : F ⟶ G) (n : ℤ) (r : ℕ) :
    (originalModuleCycleMap n ((NatTrans.mapHomologicalComplex η (.up ℤ)).app (W r))).comp
      (originalWindowCycleCut (fun s => (F.mapHomologicalComplex (.up ℤ)).map (q s)) n r) =
    (originalWindowCycleCut (fun s => (G.mapHomologicalComplex (.up ℤ)).map (q s)) n r).comp
      (originalModuleCycleMap n ((NatTrans.mapHomologicalComplex η (.up ℤ)).app T)) :=
  originalWindowSystemHom_cycleCut_naturality _ _ _ _ n
    (coefficientOriginalWindowSystemHom F G T W q bond η) r

/-- **Actual coefficient-natural original cycle bond.**

The original cycle restrictions satisfy
\(Z^n(η_{W_r})Z^n(F_cb_r)=Z^n(G_cb_r)Z^n(η_{W_{r+1}})\).

Source: derived here.
-/
theorem coefficientOriginalWindowCycleBond_naturality (η : F ⟶ G) (n : ℤ) (r : ℕ) :
    (originalModuleCycleMap n ((NatTrans.mapHomologicalComplex η (.up ℤ)).app (W r))).comp
      (originalWindowCycleBondMap
        (fun s => (F.mapHomologicalComplex (.up ℤ)).map (bond s)) n r) =
    (originalWindowCycleBondMap
      (fun s => (G.mapHomologicalComplex (.up ℤ)).map (bond s)) n r).comp
        (originalModuleCycleMap n
          ((NatTrans.mapHomologicalComplex η (.up ℤ)).app (W (r + 1)))) :=
  originalWindowSystemHom_cycleBond_naturality _ _ _ _ n
    (coefficientOriginalWindowSystemHom F G T W q bond η) r

/-- **An actual original coefficient transformation maps cycle lifts.**

Every supplied original \(F_cT\) cycle lift maps to the native \(G_cT\)
cycle with all actual transformed window coordinates retained.

Source: derived here.
-/
theorem coefficientOriginalWindowSystemHom_maps_cycle_lift (η : F ⟶ G) (n : ℤ)
    (z : originalModuleCycles ((F.mapHomologicalComplex (.up ℤ)).obj T) n)
    (w : ∀ r, originalModuleCycles ((F.mapHomologicalComplex (.up ℤ)).obj (W r)) n)
    (hz : ∀ r,
      originalWindowCycleCut (fun s => (F.mapHomologicalComplex (.up ℤ)).map (q s)) n r z = w r) :
    ∀ r,
      originalWindowCycleCut (fun s => (G.mapHomologicalComplex (.up ℤ)).map (q s)) n r
        (originalModuleCycleMap n ((NatTrans.mapHomologicalComplex η (.up ℤ)).app T) z) =
      originalModuleCycleMap n ((NatTrans.mapHomologicalComplex η (.up ℤ)).app (W r)) (w r) :=
  originalWindowSystemHom_maps_cycle_lift _ _ _ _ n
    (coefficientOriginalWindowSystemHom F G T W q bond η) z w hz

end HomologicalComplex

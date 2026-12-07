/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientTensor
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Complex comparisons with resolved ground coefficients

The native first-variable tensor homotopy maps a homotopy equivalence of
complexes to every resolved coefficient model. Its homology comparison is
natural in arbitrary coefficient maps and in actual commuting complex squares.
No flatness of either complex or coefficient is needed for this comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.ResolvedCoefficientTensor

variable (R : Type u) [CommRing R]
local notation "C" => ModuleCat.{max u w} R
local notation "D" => ModuleCat.{v} R
local notation "c" => ComplexShape.down ℕ
local notation "F" => ModuleCat.tensorBifunctorAt.{u, v, max u w} R

local instance (K : ChainComplex D ℕ) (P : ChainComplex C ℕ) :
    HomologicalComplex.HasMapBifunctor K P F c :=
  HomologicalComplex₂.hasTotalDownNat _

local notation "T" => F.map₂HomologicalComplex c c c

/-- A complex homotopy is mapped with the native first-variable tensor
homotopy and the literal chosen coefficient resolution. -/
def mapComplexHomotopy {K L : ChainComplex D ℕ} {a b : K ⟶ L}
    (h : Homotopy a b) (M : C) :
    Homotopy ((T.map a).app (projectiveResolution M).complex)
      ((T.map b).app (projectiveResolution M).complex) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 (projectiveResolution M).complex) F c

/-- The existing tensor-total bifunctor preserves a supplied complex homotopy
 equivalence; no new resolution or tensor differential is constructed. -/
def complexHomotopyEquiv {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) (M : C) :
    HomotopyEquiv (model R K M) (model R L M) where
  hom := (T.map h.hom).app (projectiveResolution M).complex
  inv := (T.map h.inv).app (projectiveResolution M).complex
  homotopyHomInvId :=
    (Homotopy.ofEq (congrArg (fun τ => τ.app (projectiveResolution M).complex)
      (T.map_comp h.hom h.inv)).symm).trans
        ((mapComplexHomotopy R h.homotopyHomInvId M).trans
          (Homotopy.ofEq (congrArg (fun τ => τ.app (projectiveResolution M).complex)
            (T.map_id K))))
  homotopyInvHomId :=
    (Homotopy.ofEq (congrArg (fun τ => τ.app (projectiveResolution M).complex)
      (T.map_comp h.inv h.hom)).symm).trans
        ((mapComplexHomotopy R h.homotopyInvHomId M).trans
          (Homotopy.ofEq (congrArg (fun τ => τ.app (projectiveResolution M).complex)
            (T.map_id L))))

/-- Actual homology of the resolved tensor models is identified through the
mapped native homotopy equivalence. -/
def complexHomologyIso {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) (M : C) (n : ℕ) :
    (model R K M).homology n ≅ (model R L M).homology n :=
  (complexHomotopyEquiv R h M).toHomologyIso n

/-- The forward comparison is exactly the resolved map of the original
complex homotopy equivalence. -/
theorem complexHomologyIso_hom {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) (M : C) (n : ℕ) :
    (complexHomologyIso R h M n).hom = (complexMap R h.hom n).app M := rfl

/-- The comparison is natural for every coefficient map on its chosen native
projective resolutions. -/
def complexHomologyNatIso {K L : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) (n : ℕ) :
    homologyFunctor R K n ≅ homologyFunctor R L n :=
  NatIso.ofComponents (fun M => complexHomologyIso R h M n)
    (fun f => (complexMap R h.hom n).naturality f)

/-- Actual complex squares commute after simultaneous coefficient change,
strictly at the native tensor-total chain-map level. -/
theorem simultaneousChainMap_complexSquare
    {K L K' L' : ChainComplex D ℕ}
    (h : K ⟶ L) (h' : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (hs : a ≫ h' = h ≫ b) {M N : C} (f : M ⟶ N) :
    simultaneousChainMap R a f ≫ (T.map h').app (projectiveResolution N).complex =
      (T.map h).app (projectiveResolution M).complex ≫ simultaneousChainMap R b f := by
  dsimp only [simultaneousChainMap, coefficientMap, complexFunctor]
  rw [Category.assoc, ← NatTrans.comp_app, ← T.map_comp, hs, T.map_comp,
    NatTrans.comp_app, ← Category.assoc, (T.map h).naturality, Category.assoc]

/-- A commuting complex square induces the corresponding square of the
computed resolved coefficient homology isomorphisms. -/
@[reassoc]
theorem complexHomologyIso_baseChange
    {K L K' L' : ChainComplex D ℕ}
    (h : HomotopyEquiv K L) (h' : HomotopyEquiv K' L')
    (a : K ⟶ K') (b : L ⟶ L') (hs : a ≫ h'.hom = h.hom ≫ b)
    {M N : C} (f : M ⟶ N) (n : ℕ) :
    baseChange R a f n ≫ (complexHomologyIso R h' N n).hom =
      (complexHomologyIso R h M n).hom ≫ baseChange R b f n := by
  have e := congrArg (fun t => HomologicalComplex.homologyMap t n)
    (simultaneousChainMap_complexSquare R h.hom h'.hom a b hs f)
  simpa only [baseChange_eq_homologyMap, complexHomologyIso_hom, complexMap,
    HomologicalComplex.homologyMap_comp] using e

end ModuleCat.ResolvedCoefficientTensor

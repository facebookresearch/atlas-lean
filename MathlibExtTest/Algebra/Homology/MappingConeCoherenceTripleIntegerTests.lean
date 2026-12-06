/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeCoherenceComposition
public import MathlibExtTest.Algebra.Homology.HomotopySquareWitnessBoundaryTests
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel
public meta import Lean.Elab.Tactic.Omega

/-!
# Integer cross terms and triple coherence composition

A preformed four-term integer complex with zero differential supports actual
cochains in degrees minus one, minus two and minus three. The horizontal
coherence operations have nonzero cross terms, and both triple compositions
read as the same integer. A separate identity-disk control uses nonzero
endpoint homotopies for vertical composition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
open HomologicalComplex.HomotopySquare
open HomologicalComplex.HomotopySquare.Coherence

namespace MathlibExtTest.IntegerTripleCoherence

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

/-- The complex is formed before its cochains and higher coherences. -/
private def E : CochainComplex C ℤ where
  X i := if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 then Z else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private lemma E_d_zero (i j : ℤ) : E.d i j = 0 := rfl

private def coord (i : ℤ) (h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) : E.X i ≅ Z :=
  eqToIso (by dsimp [E]; rw [if_pos h])

private abbrev σ₀ := coord 0 (by simp)
private abbrev σ₁ := coord 1 (by simp)
private abbrev σ₂ := coord 2 (by simp)
private abbrev σ₃ := coord 3 (by simp)

private def e21 (r : ℤ) : Cochain E E (-1) :=
  Cochain.single (σ₂.hom ≫ (r • 𝟙 Z) ≫ σ₁.inv) (-1)

private def e10 (r : ℤ) : Cochain E E (-1) :=
  Cochain.single (σ₁.hom ≫ (r • 𝟙 Z) ≫ σ₀.inv) (-1)

private def e32 (r : ℤ) : Cochain E E (-1) :=
  Cochain.single (σ₃.hom ≫ (r • 𝟙 Z) ≫ σ₂.inv) (-1)

private def e20 (r : ℤ) : Cochain E E (-2) :=
  Cochain.single (σ₂.hom ≫ (r • 𝟙 Z) ≫ σ₀.inv) (-2)

private def e31 (r : ℤ) : Cochain E E (-2) :=
  Cochain.single (σ₃.hom ≫ (r • 𝟙 Z) ≫ σ₁.inv) (-2)

private lemma all_cochains_closed {n m : ℤ} (z : Cochain E E n) : δ n m z = 0 := by
  ext i j hij
  simp [δ, E_d_zero]

private def endpointLoop (z : Cochain E E (-1)) : Homotopy (𝟙 E) (𝟙 E) :=
  (Cochain.equivHomotopy (𝟙 E) (𝟙 E)).symm
    ⟨z, by rw [all_cochains_closed]; simp⟩

private abbrev f : E ⟶ E := 0

private def square (z : Cochain E E (-1)) : HomotopySquare f f where
  left := 𝟙 E
  right := 𝟙 E
  witness := (Cochain.equivHomotopy (f ≫ 𝟙 E) ((𝟙 E) ≫ f)).symm
    ⟨z, by rw [all_cochains_closed]; simp [f]⟩

private lemma endpointLoop_cochain (z : Cochain E E (-1)) :
    Cochain.ofHomotopy (endpointLoop z) = z := by
  exact congrArg Subtype.val ((Cochain.equivHomotopy (𝟙 E) (𝟙 E)).apply_symm_apply
    ⟨z, by rw [all_cochains_closed]; simp⟩)

private lemma square_cochain (z : Cochain E E (-1)) :
    Cochain.ofHomotopy (square z).witness = z := by
  exact congrArg Subtype.val ((Cochain.equivHomotopy (f ≫ 𝟙 E) ((𝟙 E) ≫ f)).apply_symm_apply
    ⟨z, by rw [all_cochains_closed]; simp [f]⟩)

/-- All input fillers are preformed native cochains with an earned zero boundary. -/
private def coherence (H U V : Cochain E E (-1)) (Γ : Cochain E E (-2)) :
    Coherence (square H) (square H) where
  left := endpointLoop U
  right := endpointLoop V
  filler := Γ
  boundary := by
    rw [all_cochains_closed, square_cochain, square_cochain]
    simp [f]

private def q := coherence (e21 5) (e21 2) 0 (e20 11)
private def r := coherence (e10 3) (e21 3) (e10 7) (e20 13)
private def t := coherence (e10 17) 0 (e10 19) (e20 23)

private def leftTriple := horizontal (horizontal q r) t
private def rightTriple := horizontal q (horizontal r t)

/-- These readers evaluate actual cochain components after canonical object maps. -/
private def read20 (z : Cochain E E (-2)) : ℤ :=
  (σ₂.inv ≫ z.v 2 0 (by omega) ≫ σ₀.hom).hom 1

private def read31 (z : Cochain E E (-2)) : ℤ :=
  (σ₃.inv ≫ z.v 3 1 (by omega) ≫ σ₁.hom).hom 1

private def read30 (z : Cochain E E (-3)) : ℤ :=
  (σ₃.inv ≫ z.v 3 0 (by omega) ≫ σ₀.hom).hom 1

private lemma horizontal_read : read20 (horizontalFiller q r) = (53 : ℤ) := by
  norm_num [read20, horizontalFiller, q, r, coherence, endpointLoop_cochain,
    square_cochain, square, e21, e10, e20, Cochain.add_v, Cochain.sub_v,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.comp_v, Cochain.single_v, Category.assoc, ModuleCat.hom_zsmul,
    ModuleCat.hom_comp, LinearMap.comp_apply]

private lemma triple_read : read20 leftTriple.filler = (86 : ℤ) := by
  norm_num [read20, leftTriple, horizontal_filler, horizontalFiller, q, r, t,
    horizontal, horizontalLeft, horizontalRight, coherence, endpointLoop,
    square, Cochain.ofHomotopy, Homotopy.trans, Homotopy.compLeft, Homotopy.compRight,
    Cochain.equivHomotopy, comp_witness_hom, e21, e10, e20,
    Cochain.add_v, Cochain.sub_v, Cochain.comp_v, Cochain.single_v,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Category.assoc, ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply]

example : read20 (horizontalFiller q r) = (53 : ℤ) := horizontal_read

example : leftTriple.filler = rightTriple.filler := horizontal_filler_assoc q r t

example : read20 leftTriple.filler = (86 : ℤ) := triple_read

example : read20 rightTriple.filler = (86 : ℤ) := by
  rw [← horizontal_filler_assoc q r t]
  exact triple_read

/-- The degree-minus-three correction has two independently nonzero products. -/
private def qI := coherence 0 (e32 2) (e32 2) (e31 11)
private def rI := coherence 0 (e21 3) (e10 7 + e21 7) (e20 13)

example : read31 (interchangeLeft qI rI) = (6 : ℤ) := by
  norm_num [read31, interchangeLeft, qI, rI, coherence, endpointLoop_cochain,
    e32, e21, Cochain.comp_v, Cochain.single_v, Category.assoc,
    ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply]

example : read31 (interchangeRight qI rI) = (14 : ℤ) := by
  norm_num [read31, interchangeRight, qI, rI, coherence, endpointLoop_cochain,
    e32, e21, e10, Cochain.add_v, Cochain.comp_v, Cochain.single_v,
    Cochain.single_v_eq_zero, Category.assoc,
    ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply]

example : read30 (interchangeThird qI rI) = (51 : ℤ) := by
  norm_num [read30, interchangeThird, qI, rI, coherence, endpointLoop_cochain,
    e32, e31, e21, e10, e20, Cochain.add_v, Cochain.sub_v, Cochain.comp_v,
    Cochain.single_v, Cochain.single_v_eq_zero, Category.assoc,
    ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The existing identity-disk model supplies nonzero endpoint homotopies. -/
example :
    (vertical MathlibExtTest.IntegerSquareWitnessBoundary.endpointCoherence
      MathlibExtTest.IntegerSquareWitnessBoundary.endpointCoherence.symm).filler = 0 := by
  simp [vertical_filler, Coherence.symm]

example :
    Homotopy
      (mappingCone.mapOfHomotopy
        MathlibExtTest.IntegerSquareWitnessBoundary.endpointIdentitySquare.witness)
      (mappingCone.mapOfHomotopy
        MathlibExtTest.IntegerSquareWitnessBoundary.endpointIdentitySquare.witness) :=
  (vertical MathlibExtTest.IntegerSquareWitnessBoundary.endpointCoherence
    MathlibExtTest.IntegerSquareWitnessBoundary.endpointCoherence.symm).coneHomotopy

/-- The same preformed filler is transported by an actual additive coefficient functor. -/
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C (AddCommGrpCat.{0})

example :
    (horizontalFiller q r).map F = horizontalFiller (mapCoefficients F q) (mapCoefficients F r) :=
  horizontalFiller_mapCoefficients F q r

example :
    ((F.map σ₂.inv) ≫ ((horizontalFiller q r).map F).v 2 0 (by omega) ≫
      F.map σ₀.hom).hom 1 = (53 : ℤ) := by
  have h : (σ₂.inv ≫ (horizontalFiller q r).v 2 0 (by omega) ≫ σ₀.hom).hom 1 = 53 :=
    horizontal_read
  simpa only [Cochain.map_v, ← F.map_comp] using h

example :
    Cochain.ofHomotopy (horizontal q r).coneHomotopy =
      Cochain.ofHomotopy (horizontalConeHomotopy q r) := coneHomotopy_horizontal q r

example :
    (vertical q q.symm).filler.map F =
      (vertical (mapCoefficients F q) (mapCoefficients F q.symm)).filler :=
  vertical_filler_mapCoefficients F q q.symm

end MathlibExtTest.IntegerTripleCoherence

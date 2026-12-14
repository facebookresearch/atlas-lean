/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
meta import Mathlib.Tactic.Abel

/-!
# Dependence of a finite cycle correction on its primitive

Two corrections on the same cover give cycles in the left-hand complex of a short exact
sequence. Their difference is read by the native connecting map on the projected difference
of the two primitives. This projected difference is a cycle because both corrections
start from the same middle cycle.

For a fixed finite primitive, every graded section gives the same left-hand homology class.
Changing the primitive by a quotient cycle acts through the original connecting map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace HomologicalComplex.CompatibleFiniteCorrection

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {W : C}

/-- The difference of two corrections is the differential of their primitive difference
after the original left-hand inclusion. -/
theorem correction_difference_vector (S : ShortComplex (HomologicalComplex C c))
    (i j : ι) (z : W ⟶ S.X₂.cycles j) (v₁ v₂ : W ⟶ S.X₂.X i)
    (ζ₁ ζ₂ : W ⟶ S.X₁.cycles j)
    (h₁ : ζ₁ ≫ cyclesMap S.f j = z - v₁ ≫ S.X₂.toCycles i j)
    (h₂ : ζ₂ ≫ cyclesMap S.f j = z - v₂ ≫ S.X₂.toCycles i j) :
    ((ζ₁ - ζ₂) ≫ S.X₁.iCycles j) ≫ S.f.f j = (v₂ - v₁) ≫ S.X₂.d i j := by
  have hdiff : (ζ₁ - ζ₂) ≫ cyclesMap S.f j = (v₂ - v₁) ≫ S.X₂.toCycles i j := by
    simp only [Preadditive.sub_comp, h₁, h₂]
    abel
  calc
    _ = (ζ₁ - ζ₂) ≫ cyclesMap S.f j ≫ S.X₂.iCycles j := by
      simpa only [Category.assoc] using
        congrArg (fun t => (ζ₁ - ζ₂) ≫ t) (cyclesMap_i S.f j).symm
    _ = ((v₂ - v₁) ≫ S.X₂.toCycles i j) ≫ S.X₂.iCycles j := by
      rw [← Category.assoc, hdiff]
    _ = _ := by rw [Category.assoc, toCycles_i]

/-- The projected difference of two actual correction primitives is a quotient cycle. -/
def projectedCorrectionDifferenceCycle (S : ShortComplex (HomologicalComplex C c))
    (i j : ι) (hij : c.Rel i j) (z : W ⟶ S.X₂.cycles j)
    (v₁ v₂ : W ⟶ S.X₂.X i) (ζ₁ ζ₂ : W ⟶ S.X₁.cycles j)
    (h₁ : ζ₁ ≫ cyclesMap S.f j = z - v₁ ≫ S.X₂.toCycles i j)
    (h₂ : ζ₂ ≫ cyclesMap S.f j = z - v₂ ≫ S.X₂.toCycles i j) :
    W ⟶ S.X₃.cycles i := by
  let d := v₂ - v₁
  let l := (ζ₁ - ζ₂) ≫ S.X₁.iCycles j
  have hl : l ≫ S.f.f j = d ≫ S.X₂.d i j :=
    correction_difference_vector S i j z v₁ v₂ ζ₁ ζ₂ h₁ h₂
  have hfg : S.f.f j ≫ S.g.f j = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom S.zero j
  have hd : (d ≫ S.g.f i) ≫ S.X₃.d i j = 0 := by
    calc
      _ = (d ≫ S.X₂.d i j) ≫ S.g.f j := by
        simpa only [Category.assoc] using congrArg (fun t => d ≫ t) (S.g.comm i j)
      _ = (l ≫ S.f.f j) ≫ S.g.f j :=
        congrArg (fun t => t ≫ S.g.f j) hl.symm
      _ = 0 := by simp only [Category.assoc, hfg, comp_zero]
  exact S.X₃.liftCycles (d ≫ S.g.f i) j (c.next_eq' hij) hd

/-- The projected difference cycle retains the original primitive projection. -/
@[reassoc]
theorem projectedCorrectionDifferenceCycle_i (S : ShortComplex (HomologicalComplex C c))
    (i j : ι) (hij : c.Rel i j) (z : W ⟶ S.X₂.cycles j)
    (v₁ v₂ : W ⟶ S.X₂.X i) (ζ₁ ζ₂ : W ⟶ S.X₁.cycles j)
    (h₁ : ζ₁ ≫ cyclesMap S.f j = z - v₁ ≫ S.X₂.toCycles i j)
    (h₂ : ζ₂ ≫ cyclesMap S.f j = z - v₂ ≫ S.X₂.toCycles i j) :
    projectedCorrectionDifferenceCycle S i j hij z v₁ v₂ ζ₁ ζ₂ h₁ h₂ ≫ S.X₃.iCycles i =
      (v₂ - v₁) ≫ S.g.f i := by
  dsimp only [projectedCorrectionDifferenceCycle]
  rw [HomologicalComplex.liftCycles_i]

/-- Changing a finite primitive changes the deeper homology class by the original connecting
map on its earned quotient cycle. The sign uses the difference `v₂ - v₁`. -/
theorem correction_homology_difference (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)
    (z : W ⟶ S.X₂.cycles j) (v₁ v₂ : W ⟶ S.X₂.X i)
    (ζ₁ ζ₂ : W ⟶ S.X₁.cycles j)
    (h₁ : ζ₁ ≫ cyclesMap S.f j = z - v₁ ≫ S.X₂.toCycles i j)
    (h₂ : ζ₂ ≫ cyclesMap S.f j = z - v₂ ≫ S.X₂.toCycles i j) :
    (ζ₁ - ζ₂) ≫ S.X₁.homologyπ j =
      projectedCorrectionDifferenceCycle S i j hij z v₁ v₂ ζ₁ ζ₂ h₁ h₂ ≫
        S.X₃.homologyπ i ≫ hS.δ i j hij := by
  let d := v₂ - v₁
  let l := (ζ₁ - ζ₂) ≫ S.X₁.iCycles j
  let t := projectedCorrectionDifferenceCycle S i j hij z v₁ v₂ ζ₁ ζ₂ h₁ h₂
  have hl : l ≫ S.f.f j = d ≫ S.X₂.d i j :=
    correction_difference_vector S i j z v₁ v₂ ζ₁ ζ₂ h₁ h₂
  have hd : (t ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by
    simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hp : d ≫ S.g.f i = t ≫ S.X₃.iCycles i :=
    (projectedCorrectionDifferenceCycle_i S i j hij z v₁ v₂ ζ₁ ζ₂ h₁ h₂).symm
  have h := hS.δ_eq i j hij (t ≫ S.X₃.iCycles i) hd d hp l hl (c.next j) rfl
  have ht : S.X₃.liftCycles (t ≫ S.X₃.iCycles i) j (c.next_eq' hij) hd = t := by
    apply (cancel_mono (S.X₃.iCycles i)).1
    rw [HomologicalComplex.liftCycles_i]
  have hz (hc : l ≫ S.X₁.d j (c.next j) = 0) :
      S.X₁.liftCycles l (c.next j) rfl hc = ζ₁ - ζ₂ := by
    apply (cancel_mono (S.X₁.iCycles j)).1
    rw [HomologicalComplex.liftCycles_i]
  rw [ht, hz] at h
  exact h.symm

/-- For a fixed finite primitive on one cover, changing the graded section leaves the
deeper homology class unchanged. -/
theorem correction_homology_eq_of_same_projected_primitive
    (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact)
    (i j : ι) (hij : c.Rel i j) (z : W ⟶ S.X₂.cycles j)
    (v₁ v₂ : W ⟶ S.X₂.X i) (ζ₁ ζ₂ : W ⟶ S.X₁.cycles j)
    (h₁ : ζ₁ ≫ cyclesMap S.f j = z - v₁ ≫ S.X₂.toCycles i j)
    (h₂ : ζ₂ ≫ cyclesMap S.f j = z - v₂ ≫ S.X₂.toCycles i j)
    (hv : v₁ ≫ S.g.f i = v₂ ≫ S.g.f i) :
    ζ₁ ≫ S.X₁.homologyπ j = ζ₂ ≫ S.X₁.homologyπ j := by
  have ht : projectedCorrectionDifferenceCycle S i j hij z v₁ v₂ ζ₁ ζ₂ h₁ h₂ = 0 := by
    apply (cancel_mono (S.X₃.iCycles i)).1
    rw [projectedCorrectionDifferenceCycle_i, zero_comp]
    simp only [Preadditive.sub_comp, hv, sub_self]
  have h := correction_homology_difference S hS i j hij z v₁ v₂ ζ₁ ζ₂ h₁ h₂
  apply sub_eq_zero.mp
  simpa only [Preadditive.sub_comp, ht, zero_comp] using h

end HomologicalComplex.CompatibleFiniteCorrection

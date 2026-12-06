/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocalMap
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
On the Sierpiński site the regular integer modules give the complex with differentials
`2` and `0`. Restriction to the proper singleton retains the odd class. Multiplication by
`2` in the middle of the complex sends its representative to an actual boundary.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleHomologyLocalMapTests

open InternalRingSheafTests

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf
private abbrev integers := SheafOfModules.unit coefficients
private abbrev F := (ModuleObj.moduleSheafEquivalence site ringSheaf).inverse
private abbrev twice : integers ⟶ integers := 𝟙 integers + 𝟙 integers
private abbrev K : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk twice (0 : integers ⟶ integers) (by simp)

private abbrev classOf := F.map K.homologyπ
private def φ : K ⟶ K :=
  ShortComplex.nullHomotopic K K 0 (by simp) (𝟙 K.X₂) 0 0 (by simp)

private theorem middle : φ.τ₂ = twice := by simp [φ]

private abbrev zAtTop : integers.val.obj whole :=
  fun (x : (⊤ : Opens space)) ↦ if (x.val : Fin 2).val = 0 then 1 else 3
private abbrev k : singleton ⟶ (⊤ : Opens space) := restriction.unop

private def cycle : K.cycles.val.obj whole :=
  (K.liftCycles (𝟙 integers) (by simp [K])).val.app whole zAtTop

private theorem cycle_read : K.iCycles.val.app whole cycle = zAtTop :=
  congrArg (fun f : integers ⟶ integers ↦ f.val.app whole zAtTop)
    (K.liftCycles_i (𝟙 integers) (by simp [K]))

private abbrev restricted : K.cycles.val.obj onePoint := K.cycles.val.map restriction cycle
private abbrev h₀ : K.homology.val.obj whole := classOf.hom.hom.app whole cycle

private theorem restricted_odd : classOf.hom.hom.app onePoint restricted ≠
    (0 : K.homology.val.obj onePoint) := by
  intro hz
  obtain ⟨D, hD, hrep⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site ringSheaf K singleton restricted).1 hz
  let a : space := (0 : Fin 2)
  obtain ⟨W, i, hi, hW⟩ :=
    (Opens.mem_grothendieckTopology space).mp hD a (show a ∈ singleton from rfl)
  obtain ⟨b, hb⟩ := hrep i hi
  have hmid : K.f.val.app (op W) b = integers.val.map i.op (integers.val.map restriction zAtTop) :=
    (congrArg (fun f : integers ⟶ integers ↦ f.val.app (op W) b) K.toCycles_i).symm.trans
      ((congrArg (fun x : K.cycles.val.obj (op W) ↦ K.iCycles.val.app (op W) x) hb).trans
        ((PresheafOfModules.naturality_apply K.iCycles.val i.op restricted).trans
          (congrArg (integers.val.map i.op)
            ((PresheafOfModules.naturality_apply K.iCycles.val restriction cycle).trans
              (congrArg (integers.val.map restriction) cycle_read)))))
  let p : W := ⟨a, hW⟩
  have hp := congrArg (fun t : integers.val.obj (op W) ↦ t p) hmid
  change b p + b p = (1 : ℤ) at hp
  omega

example : φ ≠ 𝟙 K := by
  intro h
  have hh : twice = (𝟙 integers : integers ⟶ integers) :=
    middle.symm.trans (congrArg ShortComplex.Hom.τ₂ h)
  have hv := congrArg (fun f : integers ⟶ integers ↦ f.val.app whole zAtTop
    ⟨(0 : Fin 2), trivial⟩) hh
  change (1 : ℤ) + 1 = 1 at hv
  omega

/-- The native map on homology is zero by the displayed null homotopy. -/
private theorem image_homology_zero : ShortComplex.homologyMap φ = 0 := by
  simp [φ]

/-- The cycle map itself factors through boundaries, independently of the homology-map proof. -/
private theorem cycleMap_boundary : ShortComplex.cyclesMap φ = K.iCycles ≫ K.toCycles := by
  apply (cancel_mono K.iCycles).mp
  rw [ShortComplex.cyclesMap_i, Category.assoc, K.toCycles_i]
  exact congrArg (K.iCycles ≫ ·) middle

private theorem class_of_mapped_cycle_zero (U : Opens space) (t : K.cycles.val.obj (op U)) :
    classOf.hom.hom.app (op U) ((ShortComplex.cyclesMap φ).val.app (op U) t) =
      (0 : K.homology.val.obj (op U)) := by
  change K.homologyπ.val.app (op U) ((ShortComplex.cyclesMap φ).val.app (op U) t) = 0
  rw [cycleMap_boundary]
  exact congrArg (fun f : integers ⟶ K.homology ↦
    f.val.app (op U) (K.iCycles.val.app (op U) t)) K.toCycles_comp_homologyπ

example : (ShortComplex.homologyMap φ).val.app onePoint
    (classOf.hom.hom.app onePoint restricted) = 0 := by
  rw [image_homology_zero]
  rfl

example : classOf.hom.hom.app onePoint
    ((ShortComplex.cyclesMap φ).val.app onePoint restricted) =
      (0 : K.homology.val.obj onePoint) :=
  class_of_mapped_cycle_zero singleton restricted

/-- A local cycle selected on the pulled-back covering sieve represents the image class. -/
example : ∃ (D : Sieve singleton) (W : Opens space) (i : W ⟶ singleton),
    D ∈ site singleton ∧ D i ∧ ∃ t : K.cycles.val.obj (op W),
      classOf.hom.hom.app (op W) t = K.homology.val.map (i ≫ k).op h₀ ∧
      classOf.hom.hom.app (op W) ((ShortComplex.cyclesMap φ).val.app (op W) t) =
        K.homology.val.map i.op (K.homology.val.map restriction
          ((ShortComplex.homologyMap φ).val.app whole h₀)) := by
  obtain ⟨T, hT, hrep⟩ := ModuleObj.internalHomologyπ_exists_local_cycles site ringSheaf K ⊤ h₀
  obtain ⟨hD, ht⟩ := ModuleObj.internalHomologyπ_map_restrict_local_cycles
    site ringSheaf φ k h₀ T hT hrep
  let a : space := (0 : Fin 2)
  have ha : a ∈ singleton := rfl
  obtain ⟨W, i, hi, _⟩ := (Opens.mem_grothendieckTopology space).mp hD a ha
  exact ⟨T.pullback k, W, i, hD, hi, ht i hi⟩

private abbrev secondCycle := cycle + K.toCycles.val.app whole zAtTop

private theorem same_class :
    classOf.hom.hom.app whole secondCycle = classOf.hom.hom.app whole cycle := by
  change K.homologyπ.val.app whole (cycle + K.toCycles.val.app whole zAtTop) =
    K.homologyπ.val.app whole cycle
  rw [map_add (K.homologyπ.val.app whole).hom]
  have hz : K.homologyπ.val.app whole (K.toCycles.val.app whole zAtTop) = 0 :=
    congrArg (fun f : integers ⟶ K.homology ↦ f.val.app whole zAtTop) K.toCycles_comp_homologyπ
  rw [hz, add_zero]

/-- The two representatives have a shared boundary witness on the restricted cover. -/
example : ∃ D : Sieve singleton, D ∈ site singleton ∧
    ∀ ⦃W : Opens space⦄ (i : W ⟶ singleton), D i → ∃ b : integers.val.obj (op W),
      K.toCycles.val.app (op W) b = K.cycles.val.map (i ≫ k).op (secondCycle - cycle) ∧
      K.toCycles.val.app (op W) (φ.τ₁.val.app (op W) b) =
        K.cycles.val.map (i ≫ k).op ((ShortComplex.cyclesMap φ).val.app whole secondCycle -
          (ShortComplex.cyclesMap φ).val.app whole cycle) := by
  obtain ⟨D, _, hD⟩ := ModuleObj.internalHomologyπ_map_restrict_local_boundary_difference
    site ringSheaf φ secondCycle cycle same_class
  exact ⟨D.pullback k, hD k⟩

-- At the retained point, an actual returned boundary witness has value `1`. Applying the
-- degree-one map and then the target boundary gives the respective values `2` and `4`.
example : ∃ (D : Sieve singleton) (W : Opens space) (i : W ⟶ singleton),
    D ∈ site singleton ∧ D i ∧
    ∃ (hp : (0 : Fin 2) ∈ (W : Set space)) (b : integers.val.obj (op W)),
      K.toCycles.val.app (op W) b = K.cycles.val.map (i ≫ k).op (secondCycle - cycle) ∧
      b ⟨(0 : Fin 2), hp⟩ = 1 ∧
      (φ.τ₁.val.app (op W) b) ⟨(0 : Fin 2), hp⟩ = 2 ∧
      (K.iCycles.val.app (op W) (K.toCycles.val.app (op W) (φ.τ₁.val.app (op W) b)))
        ⟨(0 : Fin 2), hp⟩ = 4 := by
  obtain ⟨D, _, hD⟩ := ModuleObj.internalHomologyπ_map_restrict_local_boundary_difference
    site ringSheaf φ secondCycle cycle same_class
  obtain ⟨hcover, hrep⟩ := hD k
  let a : space := (0 : Fin 2)
  obtain ⟨W, i, hi, hW⟩ :=
    (Opens.mem_grothendieckTopology space).mp hcover a (show a ∈ singleton from rfl)
  obtain ⟨b, hb, _⟩ := hrep i hi
  let p : W := ⟨a, hW⟩
  have hdiff : secondCycle - cycle = K.toCycles.val.app whole zAtTop := by
    exact add_sub_cancel_left _ _
  have hboundary (U : (Opens space)ᵒᵖ) (w : integers.val.obj U) :
      K.iCycles.val.app U (K.toCycles.val.app U w) = K.f.val.app U w :=
    congrArg (fun f : integers ⟶ integers ↦ f.val.app U w) K.toCycles_i
  have hrestriction : K.iCycles.val.app (op W)
      (K.cycles.val.map (i ≫ k).op (secondCycle - cycle)) =
      integers.val.map (i ≫ k).op
        (K.iCycles.val.app whole (K.toCycles.val.app whole zAtTop)) := by
    rw [hdiff, PresheafOfModules.naturality_apply]
  have hsource : K.f.val.app (op W) b =
      integers.val.map (i ≫ k).op (K.f.val.app whole zAtTop) :=
    (hboundary (op W) b).symm.trans
      ((congrArg (fun s : K.cycles.val.obj (op W) ↦ K.iCycles.val.app (op W) s) hb).trans
        (hrestriction.trans
          (congrArg (fun w : integers.val.obj whole ↦ integers.val.map (i ≫ k).op w)
            (hboundary whole zAtTop))))
  have hv := congrArg (fun t : integers.val.obj (op W) ↦ t p) hsource
  change b p + b p = (1 : ℤ) + 1 at hv
  have h₁ : b p = 1 := by omega
  have hfirst : φ.τ₁ = twice := by simp [φ]
  have h₂ : (φ.τ₁.val.app (op W) b) p = 2 := by
    rw [hfirst]
    change b p + b p = 2
    omega
  have h₄ : (K.iCycles.val.app (op W) (K.toCycles.val.app (op W) (φ.τ₁.val.app (op W) b))) p =
      4 := by
    rw [hboundary (op W) (φ.τ₁.val.app (op W) b)]
    change (φ.τ₁.val.app (op W) b) p + (φ.τ₁.val.app (op W) b) p = 4
    omega
  exact ⟨D.pullback k, W, i, hcover, hi, hW, b, hb, h₁, h₂, h₄⟩

#print axioms ModuleObj.internalHomologyπ_map_restrict_local_cycles
#print axioms ModuleObj.internalHomologyπ_map_restrict_local_boundary_difference

end InternalModuleHomologyLocalMapTests

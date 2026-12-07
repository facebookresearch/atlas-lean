/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.HomologyStalkCycleGerms
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
Over the Sierpiński space, the homology of multiplication by two detects odd
values. The odd class at the open point survives in the stalk; the class with
values `2` and `1` restricts to a nonzero boundary at that point.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace HomologyStalkCycleGermsTests

open InternalRingSheafTests

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf
private abbrev Z := SheafOfModules.unit coefficients
private abbrev twice : Z ⟶ Z := 𝟙 Z + 𝟙 Z
private abbrev K : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk twice (0 : Z ⟶ Z) (by simp)
private abbrev H : space.Presheaf AddCommGrpCat := K.homology.val.presheaf
private abbrev p₀ : space := (0 : Fin 2)
private abbrev p₁ : space := (1 : Fin 2)
private theorem p₀_mem : p₀ ∈ InternalRingSheafTests.singleton := rfl

private instance : IsIso K.iCycles := K.isIso_iCycles rfl

private def cycle (U : Opens space) (s : Z.val.obj (op U)) : K.cycles.val.obj (op U) :=
  (inv K.iCycles).val.app (op U) s

private theorem cycle_read (U : Opens space) (s : Z.val.obj (op U)) :
    K.iCycles.val.app (op U) (cycle U s) = s :=
  congrArg (fun f : Z ⟶ Z ↦ f.val.app (op U) s) (IsIso.inv_hom_id K.iCycles)

private theorem cycle_injective (U : Opens space) :
    Function.Injective (K.iCycles.val.app (op U)) := by
  intro s t h
  have hleft (z : K.cycles.val.obj (op U)) :
      (inv K.iCycles).val.app (op U) (K.iCycles.val.app (op U) z) = z :=
    congrArg (fun f : K.cycles ⟶ K.cycles ↦ f.val.app (op U) z) (IsIso.hom_inv_id K.iCycles)
  exact (hleft s).symm.trans ((congrArg (fun z ↦ (inv K.iCycles).val.app (op U) z) h).trans
    (hleft t))

private theorem read_restrict {U W : Opens space} (k : W ⟶ U)
    (s : K.cycles.val.obj (op U)) (q : W) :
    K.iCycles.val.app (op W) (K.cycles.val.map k.op s) q =
      K.iCycles.val.app (op U) s ⟨q.val, k.le q.property⟩ :=
  congrFun (PresheafOfModules.naturality_apply K.iCycles.val k.op s) q

private theorem read_boundary {W : Opens space} (b : K.X₁.val.obj (op W)) (q : W) :
    K.iCycles.val.app (op W) (K.toCycles.val.app (op W) b) q = b q + b q :=
  congrArg (fun f : Z ⟶ Z ↦ f.val.app (op W) b q) K.toCycles_i

private theorem singleton_proper : singleton ≠ (⊤ : Opens space) := by
  intro h
  have hm : p₁ ∈ (InternalRingSheafTests.singleton : Set space) := by
    rw [h]
    exact Set.mem_univ _
  exact (by decide : (1 : Fin 2) ≠ 0) hm

private def oddSection : Z.val.obj whole := fun _ ↦ 1
private def evenAtOpenPoint : Z.val.obj whole :=
  fun (q : (⊤ : Opens space)) ↦ if (q.val : Fin 2).val = 0 then 2 else 1
private abbrev survives := cycle ⊤ oddSection
private abbrev dies := cycle ⊤ evenAtOpenPoint
private abbrev germ₁ := H.germ ⊤ p₀ (Set.mem_univ p₀) (K.homologyπ.val.app whole survives)
private abbrev germ₂ := H.germ ⊤ p₀ (Set.mem_univ p₀) (K.homologyπ.val.app whole dies)

/-- The stalk of the odd class is nonzero: a boundary on any neighborhood has even value. -/
private theorem germ₁_ne_zero : germ₁ ≠ 0 := by
  intro hz
  obtain ⟨W, hx, i, b, hb⟩ := (ModuleObj.homology_germ_eq_zero_iff_boundary ringSheaf K
    (x := p₀) (Set.mem_univ p₀) survives).mp hz
  let q : W := ⟨p₀, hx⟩
  have h := (read_boundary b q).symm.trans
    ((congrArg (fun s : K.cycles.val.obj (op W) ↦ K.iCycles.val.app (op W) s q) hb).trans
      (read_restrict i survives q))
  change b q + b q = K.iCycles.val.app whole (cycle ⊤ oddSection) _ at h
  rw [cycle_read] at h
  change b q + b q = (1 : ℤ) at h
  omega

/-- On the returned proper neighborhood, the cycle has odd value at the point. -/
example : ∃ (W : Opens space) (hx : p₀ ∈ W) (t : K.cycles.val.obj (op W)),
    W ≤ singleton ∧ W ≠ ⊤ ∧ H.germ W p₀ hx (K.homologyπ.val.app (op W) t) = germ₁ ∧
    ∃ n : ℤ, K.iCycles.val.app (op W) t ⟨p₀, hx⟩ = n + n + 1 := by
  obtain ⟨W, hle, hx, t, ht⟩ := ModuleObj.exists_cycle_of_homology_germ ringSheaf K p₀_mem germ₁
  refine ⟨W, hx, t, hle, fun h ↦ singleton_proper (top_unique (h ▸ hle)), ht, ?_⟩
  obtain ⟨L, hxL, i, j, hclasses⟩ :=
    H.germ_eq p₀ hx (Set.mem_univ p₀) _ _ ht
  change K.homology.val.map i.op (K.homologyπ.val.app (op W) t) =
    K.homology.val.map j.op (K.homologyπ.val.app whole survives) at hclasses
  rw [← PresheafOfModules.naturality_apply K.homologyπ.val i.op t,
    ← PresheafOfModules.naturality_apply K.homologyπ.val j.op survives] at hclasses
  let diff : K.cycles.val.obj (op L) :=
    K.cycles.val.presheaf.map i.op t - K.cycles.val.presheaf.map j.op survives
  have hdiff : K.homologyπ.val.app (op L) diff = 0 := by
    dsimp only [diff]
    erw [map_sub (K.homologyπ.val.app (op L)).hom, sub_eq_zero]
    exact hclasses
  obtain ⟨T, hT, reps⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site ringSheaf K L diff).mp hdiff
  obtain ⟨N, k, hk, hxN⟩ := (Opens.mem_grothendieckTopology space).mp hT p₀ hxL
  obtain ⟨b, hb⟩ := reps k hk
  let q : N := ⟨p₀, hxN⟩
  have hv := (read_boundary b q).symm.trans
    ((congrArg (fun s : K.cycles.val.obj (op N) ↦ K.iCycles.val.app (op N) s q) hb).trans
      (read_restrict k diff q))
  dsimp only [diff] at hv
  erw [map_sub (K.iCycles.val.app (op L)).hom] at hv
  change b q + b q =
    K.iCycles.val.app (op L) (K.cycles.val.map i.op t) ⟨p₀, hxL⟩ -
    K.iCycles.val.app (op L) (K.cycles.val.map j.op survives) ⟨p₀, hxL⟩ at hv
  rw [read_restrict, read_restrict, cycle_read] at hv
  change b q + b q = K.iCycles.val.app (op W) t ⟨p₀, hx⟩ - (1 : ℤ) at hv
  exact ⟨b q, by omega⟩

/-- The dying section still represents a nonzero class on the whole open. -/
example : K.homologyπ.val.app whole dies ≠ 0 := by
  intro hz
  obtain ⟨T, hT, rep⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site ringSheaf K ⊤ dies).mp hz
  obtain ⟨W, k, hk, hx⟩ := (Opens.mem_grothendieckTopology space).mp hT p₁ (Set.mem_univ p₁)
  obtain ⟨b, hb⟩ := rep k hk
  let q : W := ⟨p₁, hx⟩
  have h := (read_boundary b q).symm.trans
    ((congrArg (fun s : K.cycles.val.obj (op W) ↦ K.iCycles.val.app (op W) s q) hb).trans
      (read_restrict k dies q))
  change b q + b q = K.iCycles.val.app whole (cycle ⊤ evenAtOpenPoint) _ at h
  rw [cycle_read] at h
  change b q + b q = (1 : ℤ) at h
  omega

private theorem dies_on_singleton :
    K.toCycles.val.app onePoint (fun _ ↦ (1 : ℤ)) = K.cycles.val.map restriction dies := by
  apply cycle_injective
  funext q
  have hq : q.val = p₀ := q.property
  erw [read_boundary, read_restrict, cycle_read]
  change (1 : ℤ) + 1 = evenAtOpenPoint ⟨q.val, restriction.unop.le q.property⟩
  simp [evenAtOpenPoint, hq, p₀]

private theorem germ₂_zero : germ₂ = 0 := by
  have h := congrArg (fun f : K.X₁ ⟶ K.homology ↦ f.val.app onePoint (fun _ ↦ (1 : ℤ)))
    K.toCycles_comp_homologyπ
  change K.homologyπ.val.app onePoint (K.toCycles.val.app onePoint (fun _ ↦ (1 : ℤ))) = 0 at h
  rw [dies_on_singleton, PresheafOfModules.naturality_apply] at h
  have hg := congrArg (fun s : K.homology.val.obj onePoint ↦ H.germ singleton p₀ p₀_mem s) h
  change H.germ singleton p₀ p₀_mem (H.map restriction (K.homologyπ.val.app whole dies)) =
    H.germ singleton p₀ p₀_mem 0 at hg
  erw [TopCat.Presheaf.germ_res_apply' H restriction p₀ p₀_mem] at hg
  exact hg.trans (map_zero (H.germ singleton p₀ p₀_mem).hom)

/-- Equality with the zero cycle on the singleton produces an actual boundary whose
coefficient at the point is `1`; the source class on the whole open has not been discarded. -/
example : ∃ (W : Opens space) (hx : p₀ ∈ W) (i : W ⟶ (⊤ : Opens space))
    (_j : W ⟶ singleton) (b : Z.val.obj (op W)),
    W ≠ ⊤ ∧ K.toCycles.val.app (op W) b = K.cycles.val.map i.op dies ∧ b ⟨p₀, hx⟩ = (1 : ℤ) := by
  have h : germ₂ = H.germ singleton p₀ p₀_mem (K.homologyπ.val.app onePoint 0) := by
    erw [map_zero (K.homologyπ.val.app onePoint).hom, map_zero (H.germ singleton p₀ p₀_mem).hom]
    exact germ₂_zero
  obtain ⟨W, hx, i, j, b, hb⟩ := (ModuleObj.homology_germ_eq_iff_boundary ringSheaf K
    (Set.mem_univ p₀) p₀_mem dies 0).mp h
  erw [map_zero (K.cycles.val.presheaf.map j.op).hom, sub_zero] at hb
  refine ⟨W, hx, i, j, b, fun e ↦ singleton_proper (top_unique (e ▸ j.le)), hb, ?_⟩
  let q : W := ⟨p₀, hx⟩
  have hval := (read_boundary b q).symm.trans
    ((congrArg (fun s : K.cycles.val.obj (op W) ↦ K.iCycles.val.app (op W) s q) hb).trans
      (read_restrict i dies q))
  change b q + b q = K.iCycles.val.app whole (cycle ⊤ evenAtOpenPoint) _ at hval
  rw [cycle_read] at hval
  change b q + b q = (2 : ℤ) at hval
  change b q = (1 : ℤ)
  omega

example : germ₁ ≠ germ₂ := by
  rw [germ₂_zero]
  exact germ₁_ne_zero

private def shiftedSection : Z.val.obj whole :=
  fun (q : (⊤ : Opens space)) ↦ if (q.val : Fin 2).val = 0 then 3 else 2

private abbrev shifted := cycle ⊤ shiftedSection
private def commonBoundary : K.X₁.val.obj onePoint := fun _ ↦ 1

private theorem commonBoundary_ne_zero : commonBoundary ≠ 0 := by
  intro h
  have hval := congrFun h (⟨p₀, p₀_mem⟩ : singleton)
  change (1 : ℤ) = 0 at hval
  omega

private theorem commonBoundary_difference :
    K.toCycles.val.app onePoint commonBoundary =
      K.cycles.val.presheaf.map restriction shifted -
        K.cycles.val.presheaf.map restriction survives := by
  apply cycle_injective
  funext q
  have hq : q.val = p₀ := q.property
  erw [read_boundary, map_sub (K.iCycles.val.app onePoint).hom]
  change (1 : ℤ) + 1 =
    K.iCycles.val.app onePoint (K.cycles.val.map restriction shifted) q -
    K.iCycles.val.app onePoint (K.cycles.val.map restriction survives) q
  erw [read_restrict restriction.unop, read_restrict restriction.unop, cycle_read, cycle_read]
  simp [shiftedSection, oddSection, hq, p₀]

/-- The cycles have distinct classes on the whole open: their difference is odd at `p₁`. -/
private theorem shifted_class_ne :
    K.homologyπ.val.app whole shifted ≠ K.homologyπ.val.app whole survives := by
  intro h
  let d : K.cycles.val.obj whole := shifted - survives
  have hd : K.homologyπ.val.app whole d = 0 := by
    dsimp only [d]
    rw [map_sub (K.homologyπ.val.app whole).hom, h, sub_self]
  obtain ⟨T, hT, reps⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site ringSheaf K ⊤ d).mp hd
  obtain ⟨W, k, hk, hx⟩ := (Opens.mem_grothendieckTopology space).mp hT p₁ (Set.mem_univ p₁)
  obtain ⟨b, hb⟩ := reps k hk
  let q : W := ⟨p₁, hx⟩
  have hval := (read_boundary b q).symm.trans
    ((congrArg (fun s : K.cycles.val.obj (op W) ↦ K.iCycles.val.app (op W) s q) hb).trans
      (read_restrict k d q))
  dsimp only [d] at hval
  rw [map_sub (K.iCycles.val.app whole).hom] at hval
  change b q + b q = K.iCycles.val.app whole shifted ⟨p₁, Set.mem_univ p₁⟩ -
    K.iCycles.val.app whole survives ⟨p₁, Set.mem_univ p₁⟩ at hval
  rw [cycle_read, cycle_read] at hval
  change b q + b q = (2 : ℤ) - 1 at hval
  omega

/-- The same germs arise from distinct global classes and a nonzero boundary on the singleton. -/
example : singleton ≠ (⊤ : Opens space) ∧ commonBoundary ≠ 0 ∧
    K.homologyπ.val.app whole shifted ≠ K.homologyπ.val.app whole survives ∧
    H.germ ⊤ p₀ (Set.mem_univ p₀) (K.homologyπ.val.app whole shifted) = germ₁ := by
  refine ⟨singleton_proper, commonBoundary_ne_zero, shifted_class_ne, ?_⟩
  exact (ModuleObj.homology_germ_eq_iff_boundary ringSheaf K
    (Set.mem_univ p₀) (Set.mem_univ p₀) shifted survives).mpr
      ⟨singleton, p₀_mem, restriction.unop, restriction.unop,
        commonBoundary, commonBoundary_difference⟩

#print axioms ModuleObj.exists_cycle_of_homology_germ
#print axioms ModuleObj.homology_germ_eq_iff_boundary
#print axioms ModuleObj.homology_germ_eq_zero_iff_boundary

end HomologyStalkCycleGermsTests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.CategoryCohomology.RoosStrictCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic

/-!
# Integer values in normalized Roos coordinates

On the two-element ordered set with constant integer coefficients, give the two vertices
values two and five. The normalized differential on the strict descending edge is two minus
five. Repeated-vertex edges have zero coordinate under the normalized inclusion. The actual
normalization isomorphisms provide the coordinate maps; no homology comparison is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.CategoryCohomology
open CategoryTheory.CategoryHomology
open scoped BigOperators

namespace MathlibExtTest.RoosNormalizationInteger

private abbrev P := Fin 2
private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev M : P ⥤ C := (Functor.const P).obj V
private abbrev Chain (n : ℕ) :=
  {F : ComposableArrows Pᵒᵖ n // StrictAnti (fun i => (F.obj i).unop)}

private def vertex (k : P) : Chain 0 :=
  ⟨ComposableArrows.mk₀ (op k), by
    letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    intro a b hab
    exact False.elim ((ne_of_lt hab) (Subsingleton.elim a b))⟩

private def edgeArrow : op (1 : P) ⟶ op (0 : P) :=
  (homOfLE (show (0 : P) ≤ 1 by decide)).op

private def edge : Chain 1 :=
  ⟨ComposableArrows.mk₁ edgeArrow, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact False.elim ((lt_irrefl _) hab)
    · change (0 : P) < 1
      decide
    · exact False.elim ((by decide : ¬ (1 : Fin 2) < 0) hab)
    · exact False.elim ((lt_irrefl _) hab)⟩

private def weight (F : Chain 0) : ℤ := if F.val.left.unop = 0 then 2 else 5
private def value (F : Chain 0) : V ⟶ V := ModuleCat.ofHom (weight F • LinearMap.id)
private def vector : V ⟶ ∏ᶜ (strictRoosFamily M 0) := Pi.lift value
private def e₀ := normalizedRoosStrictProductIso M 0
private def e₁ := normalizedRoosStrictProductIso M 1
private def cochain : V ⟶ normalizedRoosDegree M 0 := vector ≫ e₀.inv
private def coordinate (F : Chain 0) : V ⟶ V :=
  cochain ≫ e₀.hom ≫ Pi.π (strictRoosFamily M 0) F

private theorem coordinate_value (F : Chain 0) : coordinate F = value F := by
  let π : (∏ᶜ (strictRoosFamily M 0)) ⟶ V := Pi.π (strictRoosFamily M 0) F
  change vector ≫ e₀.inv ≫ e₀.hom ≫ π = value F
  calc
    _ = vector ≫ (e₀.inv ≫ e₀.hom) ≫ π := by simp only [Category.assoc]
    _ = vector ≫ (𝟙 _) ≫ π :=
      congrArg (fun f => vector ≫ f ≫ π) e₀.inv_hom_id
    _ = vector ≫ π := congrArg (fun f => vector ≫ f) (Category.id_comp π)
    _ = value F := Pi.lift_comp_π _ F

example : (coordinate (vertex 0)).hom 1 = 2 := by
  rw [coordinate_value]
  rfl

example : (coordinate (vertex 1)).hom 1 = 5 := by
  rw [coordinate_value]
  rfl

private def differentialCoordinate : V ⟶ V :=
  cochain ≫ ((normalizedRoosComplexFunctor (I := P) (A := C)).obj M).d 0 1 ≫
    e₁.hom ≫ Pi.π (strictRoosFamily M 1) edge

private theorem differential_value :
    differentialCoordinate = value (vertex 0) - value (vertex 1) := by
  let D : normalizedRoosDegree M 0 ⟶ normalizedRoosDegree M 1 :=
    ((normalizedRoosComplexFunctor (I := P) (A := C)).obj M).d 0 1
  let π : (∏ᶜ (strictRoosFamily M 1)) ⟶ V := Pi.π (strictRoosFamily M 1) edge
  let πface (i : Fin 2) : (∏ᶜ (strictRoosFamily M 0)) ⟶ V :=
    Pi.π (strictRoosFamily M 0) (strictRoosFace i edge)
  let η (i : Fin 2) : V ⟶ V := M.map ((faceLeftHom i edge.val).unop)
  have hd : D ≫ e₁.hom ≫ π =
      ∑ i : Fin 2, (-1 : ℤ) ^ i.val • (e₀.hom ≫ πface i ≫ η i) :=
    normalizedRoosStrictProductIso_d_π M 0 edge
  have hv (i : Fin 2) : cochain ≫ e₀.hom ≫ πface i ≫ η i =
      value (strictRoosFace i edge) := by
    have h : cochain ≫ e₀.hom ≫ πface i = value (strictRoosFace i edge) :=
      coordinate_value (strictRoosFace i edge)
    have hη : η i = 𝟙 V := rfl
    calc
      _ = (cochain ≫ e₀.hom ≫ πface i) ≫ η i := by simp only [Category.assoc]
      _ = value (strictRoosFace i edge) ≫ η i := congrArg (fun f => f ≫ η i) h
      _ = value (strictRoosFace i edge) ≫ (𝟙 V) :=
        congrArg (fun f => value (strictRoosFace i edge) ≫ f) hη
      _ = _ := Category.comp_id _
  change cochain ≫ D ≫ e₁.hom ≫ π = _
  calc
    _ = cochain ≫ (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
        (e₀.hom ≫ πface i ≫ η i)) :=
      congrArg (fun f : normalizedRoosDegree M 0 ⟶ V => cochain ≫ f) hd
    _ = ∑ i : Fin 2, (-1 : ℤ) ^ i.val • value (strictRoosFace i edge) := by
      simp only [Preadditive.comp_sum, Preadditive.comp_zsmul]
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun f => (-1 : ℤ) ^ i.val • f) (hv i))
    _ = value (vertex 0) - value (vertex 1) := by
      rw [Fin.sum_univ_two]
      change (1 : ℤ) • value (vertex 0) + (-1 : ℤ) • value (vertex 1) = _
      simp only [one_smul, neg_one_zsmul, sub_eq_add_neg]

example : differentialCoordinate.hom 1 = -3 := by
  rw [differential_value]
  change (2 : ℤ) - 5 = -3
  norm_num

example : differentialCoordinate ≠ 0 := by
  intro h
  have hz : differentialCoordinate.hom 1 = (0 : ℤ) :=
    congrArg (fun f : V ⟶ V => f.hom 1) h
  have hv : differentialCoordinate.hom 1 = (-3 : ℤ) := by
    rw [differential_value]
    change (2 : ℤ) - 5 = -3
    norm_num
  have : (-3 : ℤ) = 0 := hv.symm.trans hz
  norm_num at this

private def repeated : ComposableArrows Pᵒᵖ 1 := ComposableArrows.mk₁ (𝟙 (op (1 : P)))

private theorem repeated_degenerate : repeated ∈ (nerve Pᵒᵖ).degenerate 1 := by
  have hn : roosNerveSimplex 1 repeated ∉ (nerve Pᵒᵖ).nonDegenerate 1 := by
    intro h
    have hs : StrictAnti (fun i => (repeated.obj i).unop) :=
      (PartialOrder.nerve_op_nonDegenerate_iff_strictAnti repeated).mp h
    have hlt : (1 : P) < 1 := hs (show (0 : Fin 2) < 1 by decide)
    exact (lt_irrefl _) hlt
  exact (SSet.mem_degenerate_iff_notMem_nonDegenerate (nerve Pᵒᵖ)
    (roosNerveSimplex 1 repeated)).mpr hn

example : roosInclusionAt M 1 ≫ roosChainProjection M repeated = 0 :=
  inclusionOfNormalizedRoosComplex_f_π_degenerate M 1
    (roosNerveSimplex 1 repeated) repeated_degenerate

example : (normalizedRoosProductIso M 0).inv ≫ roosInclusionAt M 0 =
    roosNondegenerateExtension M 0 :=
  normalizedRoosProductIso_inv_comp_inclusion M 0

end MathlibExtTest.RoosNormalizationInteger

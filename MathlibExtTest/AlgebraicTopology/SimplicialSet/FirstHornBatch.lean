/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Two occurrences of the degree-one horn at a vertex

The old vertex and the two new endpoints of the chosen pushout are separated
by retaining one edge and collapsing the other.
-/

public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open scoped Simplicial

namespace FirstHornBatch

/-- The literal degree-one horn used by both cells. -/
abbrev Horn : SSet.{0} := SSet.horn 1 (0 : Fin 2)

/-- The common generator of the two occurrences. -/
abbrev hornInclusion : Horn ⟶ Δ[1] := (SSet.horn 1 (0 : Fin 2)).ι

/-- The vertex of the interval included in the horn. -/
abbrev q₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)

/-- The other vertex of the interval. -/
abbrev q₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
private abbrev hornVertex : Δ[0] ⟶ Horn := SSet.horn.ι (0 : Fin 2) 1 (by decide)

private def collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private def attachOne : Horn ⟶ Δ[0] := hornInclusion ≫ collapse
private def flat : (Δ[1] : SSet.{0}) ⟶ Δ[1] := collapse ≫ q₀

private theorem hornVertex_inclusion : hornVertex ≫ hornInclusion = q₀ :=
  SSet.horn.ι_ι (0 : Fin 2) 1 (by decide)

private theorem collapseVertex (vertex : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :
    vertex ≫ collapse = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.obj₀Equiv.injective
  have finOneEq (left right : Fin 1) : left = right := by
    fin_cases left
    fin_cases right
    rfl
  exact finOneEq _ _

private theorem hornVertex_attach : hornVertex ≫ attachOne = 𝟙 _ := by
  rw [attachOne, ← Category.assoc, hornVertex_inclusion, collapseVertex]

private theorem attachOne_q₀ : attachOne ≫ q₀ = hornInclusion := by
  have onFace : hornVertex ≫ (attachOne ≫ q₀) = hornVertex ≫ hornInclusion := by
    rw [← Category.assoc, hornVertex_attach, Category.id_comp, hornVertex_inclusion]
  refine SSet.horn.hom_ext (n := 0) (i := (0 : Fin 2)) _ _ ?_
  intro face different
  have face_eq : face = (1 : Fin 2) := by
    fin_cases face
    · exact (different rfl).elim
    · rfl
  subst face
  simpa only [hornVertex, SSet.horn.ι, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] using
    congrArg (fun map : (Δ[0] : SSet.{0}) ⟶ Δ[1] => SSet.yonedaEquiv map) onFace

private theorem endpoints_ne : q₀ ≠ q₁ := by
  intro equal
  have vertex_eq := congrArg
    (fun map : (Δ[0] : SSet.{0}) ⟶ Δ[1] =>
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv map)) equal
  have zero_eq_one : (0 : Fin 2) = 1 := by
    simpa only [q₀, q₁, SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using vertex_eq
  exact (show (0 : Fin 2) ≠ 1 by decide) zero_eq_one

/-- The source family of the two-cell batch. -/
abbrev domains : Fin 2 → SSet.{0} := fun _ => Horn

/-- The target family of the two-cell batch. -/
abbrev edges : Fin 2 → SSet.{0} := fun _ => Δ[1]

/-- The common attaching vertex on both horn summands. -/
def attach : (∐ domains) ⟶ Δ[0] := Sigma.desc (fun _ => attachOne)

/-- The two copies of the same literal horn inclusion. -/
def generators : (∐ domains) ⟶ ∐ edges :=
  Sigma.desc (fun index => hornInclusion ≫ Sigma.ι edges index)

private theorem attach_component (index : Fin 2) :
    Sigma.ι domains index ≫ attach = attachOne :=
  Sigma.ι_comp_desc _ _

private theorem generator_component (index : Fin 2) :
    Sigma.ι domains index ≫ generators = hornInclusion ≫ Sigma.ι edges index :=
  Sigma.ι_comp_desc _ _

/-- The chosen pushout for the first batch. -/
abbrev X₁ := pushout attach generators

/-- The image of the old vertex. -/
def x : Δ[0] ⟶ X₁ := pushout.inl attach generators

/-- The characteristic edge of the specified occurrence. -/
def cell (index : Fin 2) : Δ[1] ⟶ X₁ :=
  Sigma.ι edges index ≫ pushout.inr attach generators

/-- The new endpoint of occurrence zero. -/
def y : Δ[0] ⟶ X₁ := q₁ ≫ cell 0

/-- The new endpoint of occurrence one. -/
def z : Δ[0] ⟶ X₁ := q₁ ≫ cell 1

/-- Both included endpoints are glued to the actual old vertex. -/
theorem includedEndpoint (index : Fin 2) : q₀ ≫ cell index = x := by
  have leg : hornInclusion ≫ cell index = attachOne ≫ x := by
    calc
      hornInclusion ≫ cell index =
          (Sigma.ι domains index ≫ generators) ≫ pushout.inr attach generators := by
        rw [generator_component, Category.assoc, cell]
      _ = Sigma.ι domains index ≫ (attach ≫ x) := by
        rw [Category.assoc, x, ← pushout.condition (f := attach) (g := generators)]
      _ = attachOne ≫ x := by rw [← Category.assoc, attach_component]
  calc
    q₀ ≫ cell index = hornVertex ≫ (hornInclusion ≫ cell index) := by
      rw [← Category.assoc, hornVertex_inclusion]
    _ = x := by rw [leg, ← Category.assoc, hornVertex_attach, Category.id_comp]

private def edgeValue (probe index : Fin 2) : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  if index = probe then 𝟙 _ else flat

private theorem agrees (probe : Fin 2) :
    attach ≫ q₀ = generators ≫ Sigma.desc (edgeValue probe) := by
  refine (colimit.isColimit (Discrete.functor domains)).hom_ext ?_
  rintro ⟨index⟩
  change Sigma.ι domains index ≫ (attach ≫ q₀) =
    Sigma.ι domains index ≫ (generators ≫ Sigma.desc (edgeValue probe))
  calc
    _ = attachOne ≫ q₀ := by rw [← Category.assoc, attach_component]
    _ = hornInclusion ≫ edgeValue probe index := by
      by_cases same : index = probe
      · simpa only [edgeValue, ite_eq_left same, Category.comp_id] using attachOne_q₀
      · simp only [edgeValue, ite_eq_right same, attachOne, flat, Category.assoc]
    _ = _ := by rw [← Category.assoc, generator_component, Category.assoc, Sigma.ι_comp_desc]

private def E (probe : Fin 2) : X₁ ⟶ Δ[1] :=
  pushout.desc q₀ (Sigma.desc (edgeValue probe)) (agrees probe)

private abbrev E₀ := E 0
private abbrev E₁ := E 1

private theorem x_E (probe : Fin 2) : x ≫ E probe = q₀ :=
  pushout.inl_desc _ _ _

private theorem cell_E (probe index : Fin 2) : cell index ≫ E probe = edgeValue probe index := by
  simp only [cell, E, Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]

private theorem newEndpoint_ownProbe (index : Fin 2) :
    (q₁ ≫ cell index) ≫ E index = q₁ := by
  rw [Category.assoc, cell_E, edgeValue, ite_eq_left rfl, Category.comp_id]

private theorem newEndpoint_otherProbe (probe index : Fin 2) (different : index ≠ probe) :
    (q₁ ≫ cell index) ≫ E probe = q₀ := by
  rw [Category.assoc, cell_E, edgeValue, ite_eq_right different, flat, ← Category.assoc,
    collapseVertex, Category.id_comp]

private theorem separates (probe : Fin 2) {left right : Δ[0] ⟶ X₁}
    (left_value : left ≫ E probe = q₀) (right_value : right ≫ E probe = q₁) : left ≠ right := by
  intro equal
  exact endpoints_ne (left_value.symm.trans
    ((congrArg (fun vertex : Δ[0] ⟶ X₁ => vertex ≫ E probe) equal).trans right_value))

/-- The old vertex and the two new endpoints in the chosen pushout are pairwise distinct. -/
theorem vertices_distinct : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  have y_E₀ : y ≫ E₀ = q₁ := newEndpoint_ownProbe 0
  have z_E₀ : z ≫ E₀ = q₀ := newEndpoint_otherProbe 0 1 (by decide)
  have z_E₁ : z ≫ E₁ = q₁ := newEndpoint_ownProbe 1
  exact ⟨separates 0 (x_E 0) y_E₀, (separates 0 z_E₀ y_E₀).symm, separates 1 (x_E 1) z_E₁⟩

/-- The existing probe retaining occurrence zero and collapsing occurrence one. -/
def probe₀ : X₁ ⟶ Δ[1] := E₀

/-- The existing probe singles out the new endpoint of occurrence zero. -/
theorem probe₀_vertices :
    x ≫ probe₀ = q₀ ∧ y ≫ probe₀ = q₁ ∧ z ≫ probe₀ = q₀ :=
  ⟨x_E 0, newEndpoint_ownProbe 0, newEndpoint_otherProbe 0 1 (by decide)⟩

/-- The terminal vertex of occurrence zero is the named endpoint `y`. -/
theorem cell_zero_endpoint : q₁ ≫ cell 0 = y := by
  unfold y
  rfl

end FirstHornBatch

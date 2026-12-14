/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The module Roos difference for epimorphic transitions

Successive element lifts construct a preimage under identity-minus-shift.
The component maps need only be epimorphic; no linear sections of those maps
are assumed. The construction works over an arbitrary ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]

private def elementHom {X : ModuleCat.{u} R} (x : X) : ModuleCat.of R R ⟶ X :=
  ModuleCat.ofHom
    { toFun := fun r => r • x
      map_add' := fun r s => add_smul r s x
      map_smul' := fun r s => mul_smul r s x }

private theorem product_element_ext (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    {x y : sequentialProduct A}
    (h : ∀ m, (Pi.π (fun m => A.obj (op m)) m).hom x =
      (Pi.π (fun m => A.obj (op m)) m).hom y) : x = y := by
  have hm : elementHom x = elementHom y := by
    apply Pi.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (Pi.π (fun m => A.obj (op m)) m).hom (r • x) =
      (Pi.π (fun m => A.obj (op m)) m).hom (r • y)
    simp only [map_smul, h m]
  simpa only [elementHom, one_smul] using
    congrArg (fun f : ModuleCat.of R R ⟶ sequentialProduct A => f.hom (1 : R)) hm

/-- Epimorphic successor maps earn an epimorphic Roos difference in modules. -/
theorem module_sequentialDifference_epi (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    (hA : ∀ m : ℕ, Epi (A.map (homOfLE (Nat.le_succ m)).op)) :
    Epi (sequentialDifference A) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro b
  let t (m : ℕ) := A.map (homOfLE (Nat.le_succ m)).op
  have ht (m : ℕ) : Function.Surjective (t m).hom :=
    (ModuleCat.epi_iff_surjective _).mp (hA m)
  let bn (m : ℕ) := (Pi.π (fun m => A.obj (op m)) m).hom b
  let an : ∀ m : ℕ, A.obj (op m) := fun m =>
    Nat.rec (motive := fun m => A.obj (op m)) 0
      (fun m a => Classical.choose (ht m (a - bn m))) m
  have ha (m : ℕ) : (t m).hom (an (m + 1)) = an m - bn m :=
    Classical.choose_spec (ht m (an m - bn m))
  let g := Pi.lift (fun m => elementHom (an m))
  let a := g.hom (1 : R)
  have hπ (m : ℕ) : (Pi.π (fun m => A.obj (op m)) m).hom a = an m := by
    have h := congrArg
      (fun f : ModuleCat.of R R ⟶ A.obj (op m) => f.hom (1 : R))
      (Pi.lift_comp_π (fun m => elementHom (an m)) m)
    simpa only [g, a, ModuleCat.hom_comp, LinearMap.comp_apply, elementHom, one_smul] using h
  refine ⟨a, ?_⟩
  apply product_element_ext A
  intro m
  have h := congrArg
    (fun f : sequentialProduct A ⟶ A.obj (op m) => f.hom a)
    (sequentialDifference_π A m)
  have hd : (Pi.π (fun m => A.obj (op m)) m).hom ((sequentialDifference A).hom a) =
      an m - (t m).hom (an (m + 1)) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
      LinearMap.sub_apply, hπ, t] using h
  rw [hd, ha, sub_sub_cancel]

end CategoryTheory.Limits

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Literal compatible elements of native module inverse limits

A compatible family of module elements gives its original scalar-element
cone from the regular module. The actual native limit lift, evaluated at
one, supplies an element of the chosen limit with exactly those original
projections. Conversely the actual native projections determine each
limit element. These formulas provide the importing finite-support
coefficient clients with literal limit elements, rather than an assumed
limit or section-space isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialElementLimits

universe u

variable {R : Type u} [CommRing R]

def elementMap {M : ModuleCat.{u} R} (x : M) : ModuleCat.of R R ⟶ M := ModuleCat.ofHom
  { toFun := fun r => r • x
    map_add' r s := add_smul r s x
    map_smul' r s := by
      change (r * s) • x = r • (s • x)
      exact mul_smul r s x }

@[simp]
theorem elementMap_one {M : ModuleCat.{u} R} (x : M) : (elementMap x).hom (1 : R) = x :=
  one_smul R x

variable (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)

def cone (x : ∀ n : ℕᵒᵖ, A.obj n)
    (hx : ∀ {n m : ℕᵒᵖ} (f : n ⟶ m), (A.map f).hom (x n) = x m) : Cone A where
  pt := ModuleCat.of R R
  π :=
    { app n := elementMap (x n)
      naturality n m f := by
        ext r
        change r • x m = (A.map f).hom (r • x n)
        rw [map_smul, hx f] }

/-- This is the actual chosen native lift of the original element cone. -/
def lift (x : ∀ n : ℕᵒᵖ, A.obj n)
    (hx : ∀ {n m : ℕᵒᵖ} (f : n ⟶ m), (A.map f).hom (x n) = x m) : limit A :=
  (limit.lift A (cone A x hx)).hom (1 : R)

@[simp]
theorem lift_projection (x : ∀ n : ℕᵒᵖ, A.obj n)
    (hx : ∀ {n m : ℕᵒᵖ} (f : n ⟶ m), (A.map f).hom (x n) = x m) (n : ℕᵒᵖ) :
    (limit.π A n).hom (lift A x hx) = x n := by
  change (limit.lift A (cone A x hx) ≫ limit.π A n).hom (1 : R) = _
  rw [limit.lift_π]
  exact elementMap_one _

theorem projection_compatible (x : limit A) {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (A.map f).hom ((limit.π A n).hom x) = (limit.π A m).hom x :=
  congrArg (fun g => g.hom x) (limit.w A f)

/-- The original chosen limit projections determine its actual elements. -/
theorem ext {x y : limit A} (h : ∀ n : ℕᵒᵖ, (limit.π A n).hom x = (limit.π A n).hom y) : x = y := by
  have hm : elementMap x = elementMap y := by
    apply limit.hom_ext
    intro n
    ext r
    change (limit.π A n).hom (r • x) = (limit.π A n).hom (r • y)
    rw [map_smul, map_smul, h n]
  simpa only [elementMap_one] using congrArg (fun f => f.hom (1 : R)) hm

end ModuleCat.SequentialElementLimits

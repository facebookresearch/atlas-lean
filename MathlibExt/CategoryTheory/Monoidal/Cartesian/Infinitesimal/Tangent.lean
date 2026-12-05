/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import MathlibExt.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# The tangent bundle of a pointed closed object

In a Cartesian monoidal category, a global point `zero : 𝟙_ C ⟶ D` of a closed object `D`
determines the functor `T = ihom D`. Evaluating at `zero` gives its bundle projection; constant
paths give a natural section. No algebraic structure on the parameter object `D` is needed.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., Cambridge University Press, 2006, §I.7.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The insertion `s ↦ (zero, s)` into `D ⊗ S` for a global point `zero : 𝟙_ C ⟶ D`. -/
def zeroAt {D : C} (zero : 𝟙_ C ⟶ D) (S : C) : S ⟶ D ⊗ S :=
  lift (toUnit S ≫ zero) (𝟙 S)

/-- Inserting the point commutes with changing parameters along `k`. -/
@[reassoc]
theorem zeroAt_natural {D S S' : C} (zero : 𝟙_ C ⟶ D) (k : S' ⟶ S) :
    zeroAt zero S' ≫ D ◁ k = k ≫ zeroAt zero S := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [zeroAt]

variable {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)

/-- The natural bundle projection `ihom D ⟶ 𝟭 C` for a pointed closed object `D` in a Cartesian
monoidal category. Its component at `M` sends `γ : D ⟶ M` to `γ(zero)`. -/
def projection : ihom D ⟶ 𝟭 C where
  app := evalAt zero
  naturality _ _ f := map_comp_evalAt zero f

/-- For a closed `D` in a Cartesian monoidal category, the natural zero section
`𝟭 C ⟶ ihom D` sends `m` to the constant path `d ↦ m`, by currying the second projection. -/
def zeroSection : 𝟭 C ⟶ ihom D where
  app := const D
  naturality X Y f := by
    change f ≫ const D Y = const D X ≫ (ihom D).map f
    apply uncurry_injective
    rw [uncurry_comp_const, uncurry_natural_right, const, uncurry_curry]

/-- Evaluating a constant path at the point returns its starting value. -/
@[reassoc (attr := simp)]
theorem zeroSection_projection (M : C) :
    (zeroSection (D := D)).app M ≫ (projection zero).app M = 𝟙 M := by
  change const D M ≫ evalAt zero M = _
  rw [comp_evalAt, const, uncurry_curry, lift_snd]

/-- Evaluating a family of tangent paths at zero is precomposition of its uncurried map with
`s ↦ (zero, s)`. -/
theorem comp_projection {S M : C} (p : S ⟶ (ihom D).obj M) :
    p ≫ (projection zero).app M = zeroAt zero S ≫ uncurry p :=
  comp_evalAt zero p

/-- The tangent bundle of `M` for a pointed closed object is `M^D` over `M`, with structure map
`γ ↦ γ(zero)`. -/
def bundle (M : C) : Over M := Over.mk ((projection zero).app M)

/-- The tangent map over `f : M ⟶ N` sends a path `γ` to `γ ≫ f`. -/
@[simps! left]
def bundleMap {M N : C} (f : M ⟶ N) : (Over.map f).obj (bundle zero M) ⟶ bundle zero N :=
  Over.homMk ((ihom D).map f) ((projection zero).naturality f)

/-- If `e : D ⟶ E` carries `zero` to `zeroE`, restricting an `E`-path along `e` preserves its
base point. Both `D` and `E` are closed. -/
@[reassoc]
theorem pre_projection {E : C} [Closed E] (e : D ⟶ E) (zeroE : 𝟙_ C ⟶ E)
    (he : zero ≫ e = zeroE) (M : C) :
    (pre e).app M ≫ (projection zero).app M = (projection zeroE).app M := by
  have h := comp_projection zeroE (𝟙 ((ihom E).obj M))
  rw [Category.id_comp] at h
  rw [comp_projection, h, uncurry_pre, uncurry_id_eq_ev]
  rw [← Category.assoc]
  congr 1
  simp only [zeroAt, lift_whiskerRight, Category.assoc, he]

/-- Currying identifies maps `D ⊗ S ⟶ M` restricting to `x : S ⟶ M` at `zero` with maps
`S ⟶ M^D` lying over `x`. The forward map is uncurrying and the inverse is currying. -/
@[simps! apply_coe symm_apply_coe]
def pathEquiv {S M : C} (x : S ⟶ M) :
    {p : S ⟶ (ihom D).obj M // p ≫ (projection zero).app M = x} ≃
      {q : D ⊗ S ⟶ M // zeroAt zero S ≫ q = x} :=
  ((ihom.adjunction D).homEquiv S M).symm.subtypeEquiv (fun p ↦ by
    change (p ≫ (projection zero).app M = x) ↔ (zeroAt zero S ≫ uncurry p = x)
    rw [comp_projection])

end CategoryTheory.PointedTangent

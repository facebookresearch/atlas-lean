/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalProductCoefficientWindowCuts
public import MathlibExt.LinearAlgebra.OriginalBoundaryNextDecompositionNaturality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Original Mod8 product coefficients and boundary-next representatives

The original product is the actual pair of ring-eight coordinates, with native
coordinate cuts. Scalar three gives a nonzero nonidentity product coefficient
map; all coordinate cuts commute with it. The actual leading map is the first
coordinate, and the next-step submodule is its kernel. Every zero-leading
original pair decomposes as zero boundary plus itself in the original next step.
The quotient naturality square uses the actual scalar-three linear maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalProductBoundaryModEight

/-- **Original ring-eight product term.**

Use the actual dependent product \(Z=\prod_{i\in\mathrm{Fin}(2)}\mathbb Z/8\).

Source: derived here.
-/
abbrev Z := Fin 2 → ZMod 8

/-- **Actual coordinate module family.**

Each original factor is \(X_i=\mathbb Z/8\) with native integer coefficients.

Source: derived here.
-/
abbrev X (_ : Fin 2) := ZMod 8

/-- **Actual original coordinate-window index family.**

Each supplied window has the same native \(\mathrm{Fin}(2)\) coordinate set.

Source: derived here.
-/
abbrev A (_ : ℕ) := Fin 2

/-- **Original absolute coordinate map.**

Each actual window index map is \(a_r(i)=i\).

Source: derived here.
-/
def index (_ : ℕ) : A 0 → Fin 2 := id

/-- **Actual scalar-three coordinate map.**

Each original coefficient factor has \(f_i(x)=3x\).

Source: derived here.
-/
def three (i : Fin 2) : X i →ₗ[ℤ] X i := 3 • LinearMap.id

/-- **Actual scalar-three product map.**

Use the native coordinatewise map \(F:Z\to Z\), \(F(x)_i=3x_i\).

Source: derived here.
-/
def productThree : Z →ₗ[ℤ] Z := LinearMap.originalProductCoefficientMap X X three

/-- **Actual original coordinate cuts commute with scalar three.**

For every original window, the product coefficient and cut paths agree.

Source: derived here.
-/
theorem productThree_cut (r : ℕ) :
    (LinearMap.originalIndexedWindowCut X A index r).comp productThree =
      (LinearMap.piMap (fun i : A r => three (index r i))).comp
        (LinearMap.originalIndexedWindowCut X A index r) :=
  LinearMap.originalProductCoefficientMap_windowCut X X A index three r

/-- **Original product scalar-three value is nonzero.**

At the original constant unit tuple, coordinate zero has value three.

Source: derived here.
-/
theorem productThree_unit_zero : productThree (fun _ => (1 : ZMod 8)) 0 = 3 := by
  change (3 : ℤ) • (1 : ZMod 8) = 3
  norm_num [zsmul_eq_mul]

/-- **Actual original product scalar-three map is not identity.**

The actual map \(F\) differs from identity on the original unit tuple.

Source: derived here.
-/
theorem productThree_ne_id : productThree ≠ LinearMap.id := by
  intro h
  have hh := congrArg (fun f : Z →ₗ[ℤ] Z => f (fun _ => 1) 0) h
  rw [productThree_unit_zero] at hh
  norm_num at hh

/-- **Original coordinate windows jointly detect zero.**

The actual identity-index cuts see every original product coordinate.

Source: derived here.
-/
theorem originalCuts_detectZero (z : Z)
    (hz : ∀ r, LinearMap.originalIndexedWindowCut X A index r z = 0) : z = 0 :=
  LinearMap.originalIndexedWindowCuts_jointly_zero X A index
    (fun i => ⟨0, i, rfl⟩) z hz

/-- **Actual original leading map.**

Use the original first coordinate \(p(z)=z_0\).

Source: derived here.
-/
def leading : Z →ₗ[ℤ] ZMod 8 := LinearMap.proj 0

/-- **Actual original boundary submodule.**

Use \(D=0\), retaining the original zero boundary value.

Source: derived here.
-/
abbrev D : Submodule ℤ Z := ⊥

/-- **Actual original next-step submodule.**

Use \(T=\ker p\), the original pairs with zero leading coordinate.

Source: derived here.
-/
abbrev T : Submodule ℤ Z := LinearMap.ker leading

/-- **Actual original leading-boundary submodule.**

Use \(B=0\subseteq\mathbb Z/8\) with its native module structure.

Source: derived here.
-/
abbrev B : Submodule ℤ (ZMod 8) := ⊥

/-- **Original boundary-next decomposition is concrete.**

If the original leading coordinate is zero, then \(z=0+z\) with
\(0\in D\) and \(z\in T\); no quotient outcome is assumed.

Source: derived here.
-/
theorem originalDecomposition : Submodule.HasOriginalBoundaryNextDecomposition leading D T B := by
  intro z hz
  refine ⟨0, Submodule.zero_mem _, z, ?_, (zero_add z).symm⟩
  change leading z = 0
  exact hz

/-- **Actual scalar-three leading map square.**

The original maps satisfy \(3p(z)=p(F(z))\).

Source: derived here.
-/
theorem productThree_leading (z : Z) : (3 • LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8)
    (leading z) = leading (productThree z) := rfl

/-- **Actual scalar-three preserves the original next-step submodule.**

The original zero-leading condition remains zero-leading under \(F\).

Source: derived here.
-/
theorem productThree_next : T ≤ T.comap productThree := by
  intro z hz
  change leading (productThree z) = 0
  rw [← productThree_leading, hz, map_zero]

end OriginalProductBoundaryModEight

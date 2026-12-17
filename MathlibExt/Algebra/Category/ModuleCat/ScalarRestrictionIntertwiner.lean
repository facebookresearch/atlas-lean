/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import MathlibExt.Algebra.Homology.HomotopyCoefficientCoherence

/-!
# Noninvertible intertwiners between actual scalar restrictions

For arbitrary rings \(R,S\), maps \(\sigma,\tau:R\to S\), and \(\theta\in S\)
satisfying \(\theta\sigma(r)=\tau(r)\theta\), multiplication by \(\theta\)
defines a natural transformation between native scalar-restriction functors.
The compatibility equation supplies actual \(R\)-linearity. Composition retains
the order \(\phi\theta\); invertibility and flatness are unnecessary. Native
restriction exactness and native homotopy mapping remain the canonical functors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]

/-- **An intertwiner gives the actual scalar-restriction transformation.**

For \(\sigma,\tau:R\to S\) and \(\theta\sigma(r)=\tau(r)\theta\), the component
on an \(S\)-module \(M\) is \(m\mapsto\theta m\), from restriction along \(\sigma\)
to restriction along \(\tau\). Ring and module universes are independent.

Source: derived here.
-/
def restrictScalarsIntertwiner (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) :
    restrictScalars.{v} σ ⟶ restrictScalars.{v} τ where
  app M := ModuleCat.ofHom
    (X := (restrictScalars σ).obj M) (Y := (restrictScalars τ).obj M)
    { toFun := fun m => (show M from θ • (show M from m))
      map_add' := by intro x y; exact smul_add θ x y
      map_smul' := by
        intro r m
        change θ • (σ r • (show M from m)) = τ r • (θ • (show M from m))
        rw [← mul_smul, ← mul_smul, hθ r] }
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    ext m
    change θ • f.hom m = f.hom (θ • m)
    exact (f.hom.map_smul θ m).symm

/-- **The component retains the original \(S\)-scalar value.**

The actual component on \(M\) sends \(m\) to \(\theta m\), with only the two
native restricted \(R\)-module structures changing.

Source: derived here.
-/
@[simp]
theorem restrictScalarsIntertwiner_app_apply (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (M : ModuleCat.{v} S) (m : M) :
    ((restrictScalarsIntertwiner σ τ θ hθ).app M).hom
        (show (restrictScalars σ).obj M from m) =
      (show (restrictScalars τ).obj M from θ • m) := rfl

/-- **Intertwiner products retain their noncommutative order.**

If \(\theta\sigma=\tau\theta\) and \(\phi\tau=\upsilon\phi\), then
\((\phi\theta)\sigma=\upsilon(\phi\theta)\).

Source: derived here.
-/
theorem intertwiner_mul (σ τ υ : R →+* S) (θ φ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ)
    (hφ : ∀ r : R, φ * τ r = υ r * φ) (r : R) :
    (φ * θ) * σ r = υ r * (φ * θ) := by
  calc
    (φ * θ) * σ r = φ * (θ * σ r) := mul_assoc _ _ _
    _ = φ * (τ r * θ) := congrArg (fun a => φ * a) (hθ r)
    _ = (φ * τ r) * θ := (mul_assoc _ _ _).symm
    _ = (υ r * φ) * θ := congrArg (fun a => a * θ) (hφ r)
    _ = υ r * (φ * θ) := mul_assoc _ _ _

/-- **Actual scalar-restriction components compose by \(\phi\theta\).**

The composite acts by \(m\mapsto\phi(\theta m)\), so the coefficient is
\(\phi\theta\), without a commutativity assumption.

Source: derived here.
-/
theorem restrictScalarsIntertwiner_comp (σ τ υ : R →+* S) (θ φ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ)
    (hφ : ∀ r : R, φ * τ r = υ r * φ) :
    restrictScalarsIntertwiner σ τ θ hθ ≫ restrictScalarsIntertwiner τ υ φ hφ =
      restrictScalarsIntertwiner σ υ (φ * θ) (intertwiner_mul σ τ υ θ φ hθ hφ) := by
  ext M m
  change φ • (θ • (show M from m)) = (φ * θ) • (show M from m)
  exact (mul_smul φ θ (show M from m)).symm

/-- **The unit intertwiner is the identity transformation.**

Multiplication by \(1_S\) acts identically on every module restricted along
\(\sigma\).

Source: derived here.
-/
theorem restrictScalarsIntertwiner_one (σ : R →+* S) :
    restrictScalarsIntertwiner σ σ 1 (by intro r; simp) = 𝟙 (restrictScalars.{v} σ) := by
  ext M m
  change (1 : S) • (show M from m) = (show M from m)
  exact one_smul S (show M from m)

/-- **The zero intertwiner is the zero transformation.**

The actual component is zero between either of the restricted module structures.

Source: derived here.
-/
theorem restrictScalarsIntertwiner_zero (σ τ : R →+* S) :
    restrictScalarsIntertwiner σ τ 0 (by intro r; simp) = 0 := by
  ext M m
  change (0 : S) • (show M from m) = 0
  exact zero_smul S (show M from m)

end ModuleCat


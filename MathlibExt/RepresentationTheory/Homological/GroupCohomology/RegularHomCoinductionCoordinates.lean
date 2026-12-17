/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Coinduced
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0Iso

/-!
# **Original regular-Hom and trivial-subgroup coinduction coordinates**

For arbitrary \(G\), a linear map \(\ell:k[G]\to A\) is determined by the original
basis values \(g\mapsto\ell([g])\). The involution
\((Tf)(x)=x f(x^{-1})\) turns these values into the right-translation coordinates
of the existing coinduction from the trivial subgroup. Thus the actual linear
comparison reads \(\ell\mapsto(x\mapsto x\ell([x^{-1}]))\), with inverse obtained
from the same involution and the existing free-basis linear equivalence.
No group finiteness, term support bound or expected comparison is supplied.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **Original regular basis values form a linear equivalence.**
The existing coefficient and free-module charts identify
\(\operatorname{Hom}_k(k[G],A)\cong\mathrm{Fun}(G,A)\) by \(\ell\mapsto(g\mapsto\ell([g]))\).

Source: derived here. -/
def regularHomBasisEquiv (A : Rep.{u} k G) :
    (Rep.leftRegular k G →ₗ[k] A) ≃ₗ[k] (G → A) :=
  (LinearEquiv.arrowCongr (MonoidAlgebra.coeffLinearEquiv k) (LinearEquiv.refl k A)).trans
    (Finsupp.llift A k k G).symm

/-- **The original regular basis chart reads each actual generator.**
For \(\ell:k[G]\to A\), its coordinate at \(g\) is \(\ell([g])\).

Source: derived here. -/
theorem regularHomBasisEquiv_apply (A : Rep.{u} k G)
    (ℓ : Rep.leftRegular k G →ₗ[k] A) (g : G) :
    regularHomBasisEquiv A ℓ g = ℓ (MonoidAlgebra.single g (1 : k)) := by
  simp [regularHomBasisEquiv, LinearEquiv.arrowCongr]

/-- **The inverse original regular basis chart is linear extension.**
For \(f:G\to A\), it sends \(a[g]\) to \(a f(g)\).

Source: derived here. -/
theorem regularHomBasisEquiv_symm_single (A : Rep.{u} k G) (f : G → A) (g : G) (a : k) :
    (regularHomBasisEquiv A).symm f (MonoidAlgebra.single g a) = a • f g := by
  simp [regularHomBasisEquiv, LinearEquiv.arrowCongr]

/-- **The original action and inversion give an involutive function chart.**
For \(f:G\to A\), \((Tf)(x)=x f(x^{-1})\); applying \(T\) twice gives the original \(f\).

Source: derived here. -/
def regularHomFunctionTwist (A : Rep.{u} k G) : (G → A) ≃ₗ[k] (G → A) where
  toFun f x := A.ρ x (f x⁻¹)
  invFun f x := A.ρ x (f x⁻¹)
  left_inv f := by
    funext x
    have h : A.ρ x ∘ₗ A.ρ x⁻¹ = LinearMap.id := by
      change A.ρ x * A.ρ x⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    simpa only [inv_inv, LinearMap.comp_apply, LinearMap.id_apply] using
      congrArg (fun m : A →ₗ[k] A => m (f x)) h
  right_inv f := by
    funext x
    have h : A.ρ x ∘ₗ A.ρ x⁻¹ = LinearMap.id := by
      change A.ρ x * A.ρ x⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    simpa only [inv_inv, LinearMap.comp_apply, LinearMap.id_apply] using
      congrArg (fun m : A →ₗ[k] A => m (f x)) h
  map_add' f g := by funext x; exact (A.ρ x).map_add _ _
  map_smul' a f := by funext x; exact (A.ρ x).map_smul _ _

/-- **Existing trivial-subgroup coinduction consists of all original functions.**
The original coinduced coefficient object identifies with \(\mathrm{Fun}(G,A)\),
because the trivial-subgroup equivariance equations are identities.

Source: derived here. -/
def botCoindFunctionsEquiv (A : Rep.{u} k G) :
    Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) ≃ₗ[k] (G → A) where
  toFun f := f.val
  invFun f := ⟨f, by
    intro g x
    have hg : (g : G) = 1 := (Subgroup.mem_bot).1 g.property
    change f ((g : G) * x) = A.ρ (g : G) (f x)
    simpa only [hg, one_mul, map_one]⟩
  left_inv f := Subtype.ext rfl
  right_inv f := rfl
  map_add' f g := rfl
  map_smul' a f := rfl

/-- **The original coinduced action is right translation in these coordinates.**
For \(f\) in the existing coinduced object, \((g f)(x)=f(xg)\).

Source: derived here. -/
theorem botCoindFunctionsEquiv_action (A : Rep.{u} k G) (g x : G)
    (f : Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)) :
    botCoindFunctionsEquiv A
      ((Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)).ρ g f) x =
      botCoindFunctionsEquiv A f (x * g) := rfl

/-- **The actual regular-Hom/coinduction linear comparison uses the original charts.**
It is basis evaluation, the original action-inversion involution, and inverse coinduction
coordinates; all objects are the existing internal Hom and trivial-subgroup coinduction.

Source: derived here. -/
def regularHomCoindLinearEquiv (A : Rep.{u} k G) :
    ((Rep.ihom (Rep.leftRegular k G)).obj A) ≃ₗ[k]
      Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) :=
  (regularHomBasisEquiv A).trans
    ((regularHomFunctionTwist A).trans (botCoindFunctionsEquiv A).symm)

/-- **The actual regular-Hom/coinduction chart has its original coefficient reader.**
For \(\ell:k[G]\to A\), the coinduced value at \(x\) is \(x\ell([x^{-1}])\).

Source: derived here. -/
theorem regularHomCoindLinearEquiv_apply (A : Rep.{u} k G)
    (ℓ : (Rep.ihom (Rep.leftRegular k G)).obj A) (x : G) :
    (regularHomCoindLinearEquiv A ℓ).val x =
      A.ρ x (ℓ (MonoidAlgebra.single x⁻¹ (1 : k))) := by
  simp [regularHomCoindLinearEquiv, regularHomFunctionTwist, botCoindFunctionsEquiv,
    regularHomBasisEquiv_apply]

/-- **The inverse actual regular-Hom/coinduction chart reads original generators.**
For a coinduced \(f\), the inverse regular linear map sends \([g]\) to \(g f(g^{-1})\).

Source: derived here. -/
theorem regularHomCoindLinearEquiv_symm_single (A : Rep.{u} k G)
    (f : Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)) (g : G) :
    (regularHomCoindLinearEquiv A).symm f (MonoidAlgebra.single g (1 : k)) =
      A.ρ g (f.val g⁻¹) := by
  simp [regularHomCoindLinearEquiv, regularHomFunctionTwist, botCoindFunctionsEquiv,
    regularHomBasisEquiv_symm_single]

end groupCohomology

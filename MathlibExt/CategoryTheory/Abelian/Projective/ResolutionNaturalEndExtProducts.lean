/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.OriginalResolutionNaturalEnd
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Natural endomorphisms and Yoneda products

In an abelian category, a natural endomorphism $\rho$ of the identity functor has equal source
and target actions on Ext: $(\rho_X)^*\alpha=(\rho_Y)_*\alpha$ for
$\alpha\in\operatorname{Ext}^n(X,Y)$. Consequently, its action can move between the factors of a
higher Yoneda product. On a projective resolution, the chain powers $\Theta_P(\rho)^k$ act by
the evaluated powers $\rho_X^k$ on the source and $\rho_Y^k$ on the target.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- For $\rho:\mathrm{Id}_{\mathcal C}\Rightarrow\mathrm{Id}_{\mathcal C}$ and
$\alpha\in\operatorname{Ext}^n(X,Y)$, source and target actions agree:
$(\rho_X)^*\alpha=(\rho_Y)_*\alpha$.

Source: derived here.
-/
theorem naturalEnd_ext_comm (τ : 𝟭 C ⟶ 𝟭 C) (n : ℕ) (α : Ext.{w} X Y n) :
    (Ext.mk₀ (τ.app X)).comp α (zero_add n) =
      α.comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  simpa only [Ext.id_mapExactFunctor] using
    (Ext.mapExactFunctor_comp_mk₀_natTransApp α τ).symm

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For every $Y$ and $n$, its action on $\operatorname{Ext}^n(X,Y)$ is
source precomposition $(\rho_X)^*$.

Source: derived here.
-/
theorem originalEndHom_chainExtAction (τ : 𝟭 C ⟶ 𝟭 C) (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction P P (originalEndHom P τ).hom Y n α =
      (Ext.mk₀ (τ.app X)).comp α (zero_add n) :=
  chainExtAction_of_hom P P (originalEndHom P τ) n α

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For every $Y$ and $n$, its action on $\operatorname{Ext}^n(X,Y)$ is
target postcomposition $(\rho_Y)_*$.

Source: derived here.
-/
theorem originalEndHom_chainExtAction_coefficient (τ : 𝟭 C ⟶ 𝟭 C)
    (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction P P (originalEndHom P τ).hom Y n α =
      α.comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  rw [originalEndHom_chainExtAction]
  exact naturalEnd_ext_comm τ n α

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For $\alpha\in\operatorname{Ext}^p(X,Y)$ and
$\beta\in\operatorname{Ext}^q(Y,Z)$, the action of $\Theta_P(\rho)$ on $\beta\circ\alpha$ equals
$((\rho_Y)^*\beta)\circ\alpha$.

Source: derived here.
-/
theorem originalEndHom_chainExtAction_product (τ : 𝟭 C ⟶ 𝟭 C)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    chainExtAction P P (originalEndHom P τ).hom Z t (α.comp β h) =
      α.comp (chainExtAction Q Q (originalEndHom Q τ).hom Z q β) h := by
  rw [chainExtAction_product, originalEndHom_chainExtAction_coefficient,
    originalEndHom_chainExtAction]
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ h

/-- Let $\rho:\mathrm{Id}_{\mathcal C}\Rightarrow\mathrm{Id}_{\mathcal C}$ be a natural endomorphism
in an abelian category. For $\alpha\in\operatorname{Ext}^p(X,Y)$ and
$\beta\in\operatorname{Ext}^q(Y,Z)$, the Yoneda product is balanced:
$(\rho_X)^*(\beta\circ\alpha)=((\rho_Y)^*\beta)\circ\alpha$.

Source: derived here.
-/
theorem naturalEnd_ext_product (τ : 𝟭 C ⟶ 𝟭 C)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    (Ext.mk₀ (τ.app X)).comp (α.comp β h) (zero_add t) =
      α.comp ((Ext.mk₀ (τ.app Y)).comp β (zero_add q)) h := by
  calc
    (Ext.mk₀ (τ.app X)).comp (α.comp β h) (zero_add t) =
        ((Ext.mk₀ (τ.app X)).comp α (zero_add p)).comp β h :=
      (Ext.comp_assoc _ _ _ (zero_add p) h (by omega)).symm
    _ = (α.comp (Ext.mk₀ (τ.app Y)) (add_zero p)).comp β h := by
      rw [naturalEnd_ext_comm]
    _ = α.comp ((Ext.mk₀ (τ.app Y)).comp β (zero_add q)) h :=
      Ext.comp_assoc_of_second_deg_zero _ _ _ h

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For every natural $k,n$ and object $Y$, the chain-map power
$\Theta_P(\rho)^k$ acts on $\operatorname{Ext}^n(X,Y)$ by $(\rho_X^k)^*$.

Source: derived here.
-/
theorem originalEndMap_pow_chainExtAction (τ : End (𝟭 C)) (k n : ℕ)
    (α : Ext.{w} X Y n) :
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
      (Ext.mk₀ (((((evaluation C C).obj X).mapEnd (X := 𝟭 C) τ) ^ k).asHom)).comp
        α (zero_add n) := by
  calc
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
        chainExtAction P P (originalEndHom P (τ ^ k).asHom).hom Y n α := by
      rw [← originalEndMap_pow, originalEndMap_asHom]
    _ = (Ext.mk₀ ((τ ^ k).asHom.app X)).comp α (zero_add n) :=
      originalEndHom_chainExtAction P (τ ^ k).asHom n α
    _ = (Ext.mk₀ (((((evaluation C C).obj X).mapEnd (X := 𝟭 C) τ) ^ k).asHom)).comp
        α (zero_add n) :=
      congrArg (fun e : End X => (Ext.mk₀ e.asHom).comp α (zero_add n))
        ((((evaluation C C).obj X).mapEnd (X := 𝟭 C)).map_pow τ k)

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For every natural $k,n$ and object $Y$, the chain-map power
$\Theta_P(\rho)^k$ acts on $\operatorname{Ext}^n(X,Y)$ by $(\rho_Y^k)_*$.

Source: derived here.
-/
theorem originalEndMap_pow_chainExtAction_coefficient (τ : End (𝟭 C)) (k n : ℕ)
    (α : Ext.{w} X Y n) :
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
      α.comp (Ext.mk₀ (((((evaluation C C).obj Y).mapEnd (X := 𝟭 C) τ) ^ k).asHom))
        (add_zero n) := by
  calc
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
        chainExtAction P P (originalEndHom P (τ ^ k).asHom).hom Y n α := by
      rw [← originalEndMap_pow, originalEndMap_asHom]
    _ = α.comp (Ext.mk₀ ((τ ^ k).asHom.app Y)) (add_zero n) :=
      originalEndHom_chainExtAction_coefficient P (τ ^ k).asHom n α
    _ = α.comp (Ext.mk₀ (((((evaluation C C).obj Y).mapEnd (X := 𝟭 C) τ) ^ k).asHom))
        (add_zero n) :=
      congrArg (fun e : End Y => α.comp (Ext.mk₀ e.asHom) (add_zero n))
        ((((evaluation C C).obj Y).mapEnd (X := 𝟭 C)).map_pow τ k)

end CategoryTheory.ProjectiveResolution

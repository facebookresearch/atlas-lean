/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NaturalCoefficientRecovery

/-!
# Actual coefficient squares compare native Ext recoveries

Two natural source and target coefficient squares compare recoveries on arbitrary
mixed Ext classes. Their composite retains the original order of the coefficient
maps. Fixing either endpoint square also makes its recovered value independent of
the chosen coefficient path. These laws concern actual native Ext precomposition
and postcomposition, without an isomorphism or functor-exactness premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {F G : C ⥤ C} (ιF : 𝟭 C ⟶ F) (πF : F ⟶ 𝟭 C)
  (ιG : 𝟭 C ⟶ G) (πG : G ⟶ 𝟭 C)

/-- **Actual source and target coefficient squares compare mixed Ext recoveries.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For functors $F,G:C\to C$, natural source maps $\iota_F,\iota_G$ and target maps
$\pi_F,\pi_G$, let $\tau:F\to G$ satisfy
$\iota_F;\tau=\iota_G$ and $\tau;\pi_G=\pi_F$.
For arbitrary $a\in\operatorname{Ext}^n(GX,FY)$, the actual recoveries satisfy
$q_F([\tau_X];a)=q_G(a;[\tau_Y])$ in $\operatorname{Ext}^n(X,Y)$.
No invertibility or exactness of $F,G$ is needed for this coefficient identity.

Source: derived here. -/
lemma naturalCoefficientRecovery_comparison_square (τ : F ⟶ G)
    (hι : ιF ≫ τ = ιG) (hπ : τ ≫ πG = πF)
    {X Y : C} {n : ℕ} (a : Ext.{w} (G.obj X) (F.obj Y) n) :
    naturalCoefficientRecovery F ιF πF X Y n
        ((Ext.mk₀ (τ.app X)).comp a (zero_add n)) =
      naturalCoefficientRecovery G ιG πG X Y n
        (a.comp (Ext.mk₀ (τ.app Y)) (add_zero n)) := by
  have hX : ιF.app X ≫ τ.app X = ιG.app X := congrArg (fun q => q.app X) hι
  have hY : τ.app Y ≫ πG.app Y = πF.app Y := congrArg (fun q => q.app Y) hπ
  simp only [naturalCoefficientRecovery_apply]
  rw [Ext.mk₀_comp_mk₀_assoc, hX, ← hY, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

/-- **The mixed coefficient comparison is an equality of actual additive maps.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let $F,G:C\to C$, natural $\iota_F,\pi_F,\iota_G,\pi_G$ and $\tau:F\to G$
satisfy $\iota_F;\tau=\iota_G$ and $\tau;\pi_G=\pi_F$.
For $X,Y:C$ and $n\in\mathbb N$, one has the actual square
$q_F\circ[\tau_X]^*=q_G\circ[\tau_Y]_*$ from
$\operatorname{Ext}^n(GX,FY)$ to $\operatorname{Ext}^n(X,Y)$.

Source: derived here. -/
lemma naturalCoefficientRecovery_comparison_addHom (τ : F ⟶ G)
    (hι : ιF ≫ τ = ιG) (hπ : τ ≫ πG = πF) (X Y : C) (n : ℕ) :
    (naturalCoefficientRecovery F ιF πF X Y n).comp
        ((Ext.mk₀ (τ.app X)).precomp (F.obj Y) (zero_add n)) =
      (naturalCoefficientRecovery G ιG πG X Y n).comp
        ((Ext.mk₀ (τ.app Y)).postcomp (G.obj X) (add_zero n)) := by
  ext a
  exact naturalCoefficientRecovery_comparison_square ιF πF ιG πG τ hι hπ a

/-- **Composable coefficient squares retain their original order.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let $F,G,H:C\to C$ have natural source maps $\iota_F,\iota_G,\iota_H$ and target
maps $\pi_F,\pi_G,\pi_H$. For $\tau:F\to G$, $\sigma:G\to H$, assume the two
source and two target squares commute. Then for
$a\in\operatorname{Ext}^n(HX,FY)$,
$q_F([\tau_X;\sigma_X];a)=q_H(a;[\tau_Y;\sigma_Y])$.

Source: derived here. -/
lemma naturalCoefficientRecovery_comparison_comp {H : C ⥤ C}
    (ιH : 𝟭 C ⟶ H) (πH : H ⟶ 𝟭 C) (τ : F ⟶ G) (σ : G ⟶ H)
    (hι₁ : ιF ≫ τ = ιG) (hι₂ : ιG ≫ σ = ιH)
    (hπ₁ : τ ≫ πG = πF) (hπ₂ : σ ≫ πH = πG)
    {X Y : C} {n : ℕ} (a : Ext.{w} (H.obj X) (F.obj Y) n) :
    naturalCoefficientRecovery F ιF πF X Y n
        ((Ext.mk₀ (τ.app X ≫ σ.app X)).comp a (zero_add n)) =
      naturalCoefficientRecovery H ιH πH X Y n
        (a.comp (Ext.mk₀ (τ.app Y ≫ σ.app Y)) (add_zero n)) := by
  have hi : ιF ≫ (τ ≫ σ) = ιH := by
    rw [← Category.assoc, hι₁, hι₂]
  have hp : (τ ≫ σ) ≫ πH = πF := by
    rw [Category.assoc, hπ₂, hπ₁]
  exact naturalCoefficientRecovery_comparison_square ιF πF ιH πH (τ ≫ σ) hi hp a

/-- **Fixing the source coefficient square makes its recovery independent of the path.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For $F,G:C\to C$, natural $\iota_F,\pi_F,\iota_G$ and paths $\tau,\tau':F\to G$
with $\iota_F;\tau=\iota_G=\iota_F;\tau'$, every
$a\in\operatorname{Ext}^n(GX,FY)$ satisfies
$q_F([\tau_X];a)=q_F([\tau'_X];a)$.
Only the original source square is needed; there is no target-path hypothesis.

Source: derived here. -/
lemma naturalCoefficientRecovery_precomp_path_independent (τ τ' : F ⟶ G)
    (hτ : ιF ≫ τ = ιG) (hτ' : ιF ≫ τ' = ιG)
    {X Y : C} {n : ℕ} (a : Ext.{w} (G.obj X) (F.obj Y) n) :
    naturalCoefficientRecovery F ιF πF X Y n
        ((Ext.mk₀ (τ.app X)).comp a (zero_add n)) =
      naturalCoefficientRecovery F ιF πF X Y n
        ((Ext.mk₀ (τ'.app X)).comp a (zero_add n)) := by
  have hX : ιF.app X ≫ τ.app X = ιG.app X := congrArg (fun q => q.app X) hτ
  have hX' : ιF.app X ≫ τ'.app X = ιG.app X := congrArg (fun q => q.app X) hτ'
  simp only [naturalCoefficientRecovery_apply, Ext.mk₀_comp_mk₀_assoc, hX, hX']

/-- **Fixing the target coefficient square makes its recovery independent of the path.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For $F,G:C\to C$, natural $\pi_F,\iota_G,\pi_G$ and paths $\tau,\tau':F\to G$
with $\tau;\pi_G=\pi_F=\tau';\pi_G$, every
$a\in\operatorname{Ext}^n(GX,FY)$ satisfies
$q_G(a;[\tau_Y])=q_G(a;[\tau'_Y])$.
Only the actual target square is needed.

Source: derived here. -/
lemma naturalCoefficientRecovery_postcomp_path_independent (τ τ' : F ⟶ G)
    (hτ : τ ≫ πG = πF) (hτ' : τ' ≫ πG = πF)
    {X Y : C} {n : ℕ} (a : Ext.{w} (G.obj X) (F.obj Y) n) :
    naturalCoefficientRecovery G ιG πG X Y n
        (a.comp (Ext.mk₀ (τ.app Y)) (add_zero n)) =
      naturalCoefficientRecovery G ιG πG X Y n
        (a.comp (Ext.mk₀ (τ'.app Y)) (add_zero n)) := by
  have hY : τ.app Y ≫ πG.app Y = πF.app Y := congrArg (fun q => q.app Y) hτ
  have hY' : τ'.app Y ≫ πG.app Y = πF.app Y := congrArg (fun q => q.app Y) hτ'
  simp only [naturalCoefficientRecovery_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, hY, hY']

end CategoryTheory.Abelian.Ext

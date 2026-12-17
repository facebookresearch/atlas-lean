/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Connecting rectangles for two exact functors and a map of short exact sequences

An actual map of short exact sequences and an actual natural transformation
between exact functors produce a map between their image sequences. Native
extension-class naturality then gives covariant and signed contravariant
connecting rectangles on arbitrary target Ext classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  (φ : S ⟶ T)

/-- **An actual coefficient rectangle intertwines the two image extension classes.**
Fix abelian $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with Hom universes
$v_C,v_D$ and $\mathrm{HasExt}^{w_D}D$. Let additive $F,G:C\to D$ preserve finite
limits and colimits. For natural $\tau:F\to G$ and an actual map $\phi:S\to T$
of short exact sequences, put $a_i=F(\phi_i);\tau_{T_i}:F(S_i)\to G(T_i)$.
The native classes satisfy $[F(S)];[a_1]=[a_3];[G(T)]$ in
$\operatorname{Ext}^1_D(F(S_3),G(T_1))$.

Source: derived here. -/
lemma mixedFunctor_extensionClass_rectangle :
    (hS.map_of_exact F).extClass.comp
        (Ext.mk₀ (F.map φ.τ₁ ≫ τ.app T.X₁)) (add_zero 1) =
      (Ext.mk₀ (F.map φ.τ₃ ≫ τ.app T.X₃)).comp
        (hT.map_of_exact G).extClass (zero_add 1) := by
  exact ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F)
    (hT.map_of_exact G) ((F.mapShortComplex.map φ) ≫ T.mapNatTrans τ)

/-- **The mixed image-sequence rectangle transports the covariant connecting map.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and $\mathrm{HasExt}^{w_D}D$.
Let additive exact $F,G:C\to D$, natural $\tau:F\to G$, and $\phi:S\to T$ be a map
of short exact sequences; exact means preservation of finite limits and colimits. For $X:D$,
$n+1=m$, $e\in\operatorname{Ext}^n_D(X,F(S_3))$ and
$a_i=F(\phi_i);\tau_{T_i}$, one has
$(e;[F(S)]);[a_1]=(e;[a_3]);[G(T)]$ in $\operatorname{Ext}^m_D(X,G(T_1))$.

Source: derived here. -/
lemma mixedFunctor_covariantConnecting_rectangle {X : D} {n m : ℕ}
    (h : n + 1 = m) (e : Ext.{wD} X (F.obj S.X₃) n) :
    (e.comp (hS.map_of_exact F).extClass h).comp
        (Ext.mk₀ (F.map φ.τ₁ ≫ τ.app T.X₁)) (add_zero m) =
      (e.comp (Ext.mk₀ (F.map φ.τ₃ ≫ τ.app T.X₃)) (add_zero n)).comp
        (hT.map_of_exact G).extClass h := by
  rw [Ext.comp_assoc_of_third_deg_zero,
    mixedFunctor_extensionClass_rectangle F G τ hS hT φ,
    ← Ext.comp_assoc_of_second_deg_zero]

/-- **The covariant connecting rectangle is an equality of additive maps.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and $\mathrm{HasExt}^{w_D}D$.
For additive exact $F,G:C\to D$, natural $\tau:F\to G$, short exact $S,T$,
$\phi:S\to T$, $X:D$ and $n+1=m$, set $a_i=F(\phi_i);\tau_{T_i}$.
Native postcomposition gives the actual square
$([a_1])_*\circ([F(S)])_*=([G(T)])_*\circ([a_3])_*$ from
$\operatorname{Ext}^n_D(X,F(S_3))$ to $\operatorname{Ext}^m_D(X,G(T_1))$.

Source: derived here. -/
lemma mixedFunctor_covariantConnecting_addHom (X : D) (n m : ℕ) (h : n + 1 = m) :
    ((Ext.mk₀ (F.map φ.τ₁ ≫ τ.app T.X₁)).postcomp X (add_zero m)).comp
        ((hS.map_of_exact F).extClass.postcomp X h) =
      ((hT.map_of_exact G).extClass.postcomp X h).comp
        ((Ext.mk₀ (F.map φ.τ₃ ≫ τ.app T.X₃)).postcomp X (add_zero n)) := by
  ext e
  exact mixedFunctor_covariantConnecting_rectangle F G τ hS hT φ h e

/-- **The mixed rectangle retains the native sign in contravariant connecting maps.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and $\mathrm{HasExt}^{w_D}D$.
For additive exact $F,G:C\to D$, natural $\tau:F\to G$, short exact $S,T$ and
$\phi:S\to T$, write $a_i=F(\phi_i);\tau_{T_i}$. For $Y:D$, $n+1=m$ and
$e\in\operatorname{Ext}^n_D(G(T_1),Y)$, the native signed maps satisfy
$\delta_{F(S)}([a_1];e)=[a_3];\delta_{G(T)}(e)$, both with sign $(-1)^m$.

Source: derived here. -/
lemma mixedFunctor_signedConnecting_rectangle {Y : D} {n m : ℕ}
    (h : n + 1 = m) (e : Ext.{wD} (G.obj T.X₁) Y n) :
    Ext.δ (hS.map_of_exact F) n m h
        ((Ext.mk₀ (F.map φ.τ₁ ≫ τ.app T.X₁)).comp e (zero_add n)) =
      (Ext.mk₀ (F.map φ.τ₃ ≫ τ.app T.X₃)).comp
        (Ext.δ (hT.map_of_exact G) n m h e) (zero_add m) := by
  simp only [Ext.δ_apply, Units.smul_def, Ext.comp_smul]
  congr 1
  calc
    _ = ((hS.map_of_exact F).extClass.comp
        (Ext.mk₀ (F.map φ.τ₁ ≫ τ.app T.X₁)) (add_zero 1)).comp e
          ((Nat.add_comm 1 n).trans h) := by
      rw [Ext.comp_assoc_of_second_deg_zero]
    _ = ((Ext.mk₀ (F.map φ.τ₃ ≫ τ.app T.X₃)).comp
        (hT.map_of_exact G).extClass (zero_add 1)).comp e
          ((Nat.add_comm 1 n).trans h) := by
      rw [mixedFunctor_extensionClass_rectangle F G τ hS hT φ]
    _ = _ := Ext.comp_assoc _ _ _ (zero_add 1) ((Nat.add_comm 1 n).trans h)
      (by simpa only [zero_add] using (Nat.add_comm 1 n).trans h)

/-- **The signed connecting rectangle is an equality of additive maps.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and $\mathrm{HasExt}^{w_D}D$.
For additive exact $F,G:C\to D$, natural $\tau:F\to G$, short exact $S,T$,
$\phi:S\to T$, $Y:D$ and $n+1=m$, put $a_i=F(\phi_i);\tau_{T_i}$.
The original signed maps obey
$\delta_{F(S)}\circ[a_1]^*=[a_3]^*\circ\delta_{G(T)}$ from
$\operatorname{Ext}^n_D(G(T_1),Y)$ to $\operatorname{Ext}^m_D(F(S_3),Y)$.

Source: derived here. -/
lemma mixedFunctor_signedConnecting_addHom (Y : D) (n m : ℕ) (h : n + 1 = m) :
    (Ext.δ (hS.map_of_exact F) n m h).comp
        ((Ext.mk₀ (F.map φ.τ₁ ≫ τ.app T.X₁)).precomp Y (zero_add n)) =
      ((Ext.mk₀ (F.map φ.τ₃ ≫ τ.app T.X₃)).precomp Y (zero_add m)).comp
        (Ext.δ (hT.map_of_exact G) n m h) := by
  ext e
  exact mixedFunctor_signedConnecting_rectangle F G τ hS hT φ h e

end CategoryTheory.Abelian.Ext

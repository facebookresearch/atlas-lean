/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Actual mixed-resolution representatives and source coefficients

Let $C$ be abelian with independent object, morphism, and Ext universes. For an actual
projective resolution of $T$ and an actual injective resolution of $X$, every native
$\operatorname{Ext}^n_C(T,X)$ class has representatives in both resolutions. The results
below keep the original resolution terms, cocycle conditions and Ext constructors.

Precomposition in $T$ and postcomposition in $X$ can be realized in any chosen resolution.
The existence proofs use the native surjectivity of ExtMk; no equivalence, comparison
factory or acyclicity outcome is supplied as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v w

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Every projective-resolution cocycle has an injective-resolution representative.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $T,X:C$, $n:\mathbb N$, $P:\mathrm{ProjectiveResolution}\ T$,
$I:\mathrm{InjectiveResolution}\ X$ and $a:P_n\to X$ with $d_P;a=0$,
there is $b:T\to I^n$ with $b;d_I=0$ and $\operatorname{ExtMk}_P(a)=\operatorname{ExtMk}_I(b)$.

Source: derived here. -/
lemma projective_extMk_has_injective_representative {T X : C}
    (P : ProjectiveResolution T) (I : InjectiveResolution X) (n : ℕ)
    (a : P.complex.X n ⟶ X) (ha : P.complex.d (n + 1) n ≫ a = 0) :
    ∃ (b : T ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0),
      P.extMk a (n + 1) rfl ha = I.extMk b (n + 1) rfl hb := by
  obtain ⟨b, hb, h⟩ := I.extMk_surjective (P.extMk a (n + 1) rfl ha) (n + 1) rfl
  exact ⟨b, hb, h.symm⟩

/-- **Every injective-resolution cocycle has a projective-resolution representative.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $T,X:C$, $n:\mathbb N$, $P:\mathrm{ProjectiveResolution}\ T$,
$I:\mathrm{InjectiveResolution}\ X$ and $b:T\to I^n$ with $b;d_I=0$,
there is $a:P_n\to X$ with $d_P;a=0$ and $\operatorname{ExtMk}_I(b)=\operatorname{ExtMk}_P(a)$.

Source: derived here. -/
lemma injective_extMk_has_projective_representative {T X : C}
    (P : ProjectiveResolution T) (I : InjectiveResolution X) (n : ℕ)
    (b : T ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0) :
    ∃ (a : P.complex.X n ⟶ X) (ha : P.complex.d (n + 1) n ≫ a = 0),
      I.extMk b (n + 1) rfl hb = P.extMk a (n + 1) rfl ha := by
  obtain ⟨a, ha, h⟩ := P.extMk_surjective (I.extMk b (n + 1) rfl hb) (n + 1) rfl
  exact ⟨a, ha, h.symm⟩

/-- **A source coefficient of a projective cocycle is represented in any injective model.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $f:T_1\to T_2$, $X:C$, $n:\mathbb N$, $P:\mathrm{ProjectiveResolution}\ T_2$,
$I:\mathrm{InjectiveResolution}\ X$ and cocycle $a:P_n\to X$, there is a cocycle
$b:T_1\to I^n$ representing $\operatorname{Ext.mk}_0(f);\operatorname{ExtMk}_P(a)$.

Source: derived here. -/
lemma projective_extMk_source_has_injective_representative {T₁ T₂ X : C}
    (f : T₁ ⟶ T₂) (P : ProjectiveResolution T₂) (I : InjectiveResolution X) (n : ℕ)
    (a : P.complex.X n ⟶ X) (ha : P.complex.d (n + 1) n ≫ a = 0) :
    ∃ (b : T₁ ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0),
      (Ext.mk₀ f).comp (P.extMk a (n + 1) rfl ha) (zero_add n) =
        I.extMk b (n + 1) rfl hb := by
  obtain ⟨b, hb, h⟩ := I.extMk_surjective
    ((Ext.mk₀ f).comp (P.extMk a (n + 1) rfl ha) (zero_add n)) (n + 1) rfl
  exact ⟨b, hb, h.symm⟩

/-- **A target coefficient of an injective cocycle is represented in any projective model.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $T:C$, $g:X\to Y$, $n:\mathbb N$, $P:\mathrm{ProjectiveResolution}\ T$,
$I:\mathrm{InjectiveResolution}\ X$ and cocycle $b:T\to I^n$, there is a cocycle
$a:P_n\to Y$ representing $\operatorname{ExtMk}_I(b);\operatorname{Ext.mk}_0(g)$.

Source: derived here. -/
lemma injective_extMk_target_has_projective_representative {T X Y : C}
    (g : X ⟶ Y) (P : ProjectiveResolution T) (I : InjectiveResolution X) (n : ℕ)
    (b : T ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0) :
    ∃ (a : P.complex.X n ⟶ Y) (ha : P.complex.d (n + 1) n ≫ a = 0),
      (I.extMk b (n + 1) rfl hb).comp (Ext.mk₀ g) (add_zero n) =
        P.extMk a (n + 1) rfl ha := by
  obtain ⟨a, ha, h⟩ := P.extMk_surjective
    ((I.extMk b (n + 1) rfl hb).comp (Ext.mk₀ g) (add_zero n)) (n + 1) rfl
  exact ⟨a, ha, h.symm⟩


/-- **Actual projective lifts realize both source and target coefficients.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $f:T_1\to T_2$, $g:X\to Y$, $n:\mathbb N$, projective resolutions $P_1,P_2$
of $T_1,T_2$, a lift $\phi:P_1\to P_2$ of $f$ and a cocycle $a:P_{2,n}\to X$,
the doubly transported Ext class is represented by $\phi_n;a;g$ in $P_1$.

Source: derived here. -/
lemma projective_extMk_bivariable {T₁ T₂ X Y : C}
    (f : T₁ ⟶ T₂) (g : X ⟶ Y)
    (P₁ : ProjectiveResolution T₁) (P₂ : ProjectiveResolution T₂) (n : ℕ)
    (φ : ProjectiveResolution.Hom P₁ P₂ f)
    (a : P₂.complex.X n ⟶ X) (ha : P₂.complex.d (n + 1) n ≫ a = 0) :
    ((Ext.mk₀ f).comp (P₂.extMk a (n + 1) rfl ha) (zero_add n)).comp
        (Ext.mk₀ g) (add_zero n) =
      P₁.extMk ((φ.hom.f n ≫ a) ≫ g) (n + 1) rfl (by
        calc
          _ = ((P₁.complex.d (n + 1) n ≫ φ.hom.f n) ≫ a) ≫ g := by
            simp only [Category.assoc]
          _ = ((φ.hom.f (n + 1) ≫ P₂.complex.d (n + 1) n) ≫ a) ≫ g := by
            rw [← φ.hom.comm (n + 1) n]
          _ = 0 := by
            simp only [Category.assoc, ha, comp_zero, zero_comp]) := by
  rw [P₂.mk₀_comp_extMk a (n + 1) rfl ha φ,
    P₁.extMk_comp_mk₀]

/-- **Actual injective lifts realize both source and target coefficients.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $f:T_1\to T_2$, $g:X\to Y$, $n:\mathbb N$, injective resolutions $I,J$ of $X,Y$,
a lift $\psi:I\to J$ of $g$ and a cocycle $b:T_2\to I^n$, the doubly transported
Ext class is represented by $(f;b);\psi^n$ in $J$.

Source: derived here. -/
lemma injective_extMk_bivariable {T₁ T₂ X Y : C}
    (f : T₁ ⟶ T₂) (g : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)
    (ψ : InjectiveResolution.Hom I J g)
    (b : T₂ ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0) :
    ((Ext.mk₀ f).comp (I.extMk b (n + 1) rfl hb) (zero_add n)).comp
        (Ext.mk₀ g) (add_zero n) =
      J.extMk ((f ≫ b) ≫ ψ.hom.f n) (n + 1) rfl (by
        calc
          _ = (f ≫ b) ≫ (ψ.hom.f n ≫ J.cocomplex.d n (n + 1)) := by
            rw [Category.assoc]
          _ = (f ≫ b) ≫ (I.cocomplex.d n (n + 1) ≫ ψ.hom.f (n + 1)) := by
            rw [ψ.hom.comm n (n + 1)]
          _ = 0 := by
            calc
              _ = ((f ≫ b) ≫ I.cocomplex.d n (n + 1)) ≫ ψ.hom.f (n + 1) :=
                (Category.assoc _ _ _).symm
              _ = (f ≫ (b ≫ I.cocomplex.d n (n + 1))) ≫ ψ.hom.f (n + 1) := by
                rw [Category.assoc f b]
              _ = 0 := by rw [hb, comp_zero, zero_comp]) := by
  rw [I.mk₀_comp_extMk b (n + 1) rfl hb f, I.extMk_comp_mk₀]


/-- **Epic source coefficients lift actual projective representatives to an injective model.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $f:T_1\to T_2$, $X:C$, $n:\mathbb N$, $P:\mathrm{ProjectiveResolution}\ T_1$
and $I:\mathrm{InjectiveResolution}\ X$, assume the actual map
$\operatorname{Ext}^n(f,X):\operatorname{Ext}^n(T_2,X)\to\operatorname{Ext}^n(T_1,X)$ is epic.
For each cocycle $a:P_n\to X$, a cocycle $b:T_2\to I^n$ satisfies
$\operatorname{Ext.mk}_0(f);\operatorname{ExtMk}_I(b)=\operatorname{ExtMk}_P(a)$.

Source: derived here. -/
lemma epic_ext_source_lifts_projective_representative {T₁ T₂ X : C}
    (f : T₁ ⟶ T₂) (P : ProjectiveResolution T₁) (I : InjectiveResolution X) (n : ℕ)
    [Epi (((extFunctor n).map f.op).app X)]
    (a : P.complex.X n ⟶ X) (ha : P.complex.d (n + 1) n ≫ a = 0) :
    ∃ (b : T₂ ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0),
      (Ext.mk₀ f).comp (I.extMk b (n + 1) rfl hb) (zero_add n) =
        P.extMk a (n + 1) rfl ha := by
  have hsurj := (AddCommGrpCat.epi_iff_surjective
    (((extFunctor n).map f.op).app X)).1 inferInstance
  obtain ⟨e, he⟩ := hsurj (P.extMk a (n + 1) rfl ha)
  obtain ⟨b, hb, h⟩ := I.extMk_surjective e (n + 1) rfl
  refine ⟨b, hb, ?_⟩
  change (((extFunctor n).map f.op).app X) (I.extMk b (n + 1) rfl hb) = _
  rw [h]
  exact he


/-- **Mixed-resolution realization can be chosen independently on both sides.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $T,X:C$, $n:\mathbb N$, actual projective resolutions $P,Q$ of $T$, an injective
resolution $I$ of $X$ and $e\in\operatorname{Ext}^n_C(T,X)$, there are actual cocycles
$a:P_n\to X$, $a':Q_n\to X$ and $b:T\to I^n$ with
$\operatorname{ExtMk}_P(a)=\operatorname{ExtMk}_Q(a')=\operatorname{ExtMk}_I(b)=e$.
Neither a map between $P,Q$ nor a model comparison is supplied as an assumption.

Source: derived here. -/
lemma ext_has_independent_mixed_representatives {T X : C}
    (P Q : ProjectiveResolution T) (I : InjectiveResolution X) (n : ℕ) (e : Ext T X n) :
    ∃ (a : P.complex.X n ⟶ X) (ha : P.complex.d (n + 1) n ≫ a = 0)
      (a' : Q.complex.X n ⟶ X) (ha' : Q.complex.d (n + 1) n ≫ a' = 0)
      (b : T ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0),
      P.extMk a (n + 1) rfl ha = e ∧ Q.extMk a' (n + 1) rfl ha' = e ∧
        I.extMk b (n + 1) rfl hb = e := by
  obtain ⟨a, ha, he⟩ := P.extMk_surjective e (n + 1) rfl
  obtain ⟨a', ha', he'⟩ := Q.extMk_surjective e (n + 1) rfl
  obtain ⟨b, hb, hbe⟩ := I.extMk_surjective e (n + 1) rfl
  exact ⟨a, ha, a', ha', b, hb, he, he', hbe⟩

/-- **Source and target coefficients preserve one chosen mixed class.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $f:T_1\to T_2$, $g:X\to Y$, $n:\mathbb N$, a projective cocycle $a$ for $(T_2,X)$
and an injective cocycle $b$ for $(T_2,X)$, assume only that their native Ext classes
are the same. Their original source and target coefficient images in
$\operatorname{Ext}^n_C(T_1,Y)$ are equal; no relation between the resolution terms is needed.

Source: derived here. -/
lemma mixed_representatives_bivariable_eq {T₁ T₂ X Y : C}
    (f : T₁ ⟶ T₂) (g : X ⟶ Y)
    (P : ProjectiveResolution T₂) (I : InjectiveResolution X) (n : ℕ)
    (a : P.complex.X n ⟶ X) (ha : P.complex.d (n + 1) n ≫ a = 0)
    (b : T₂ ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0)
    (h : P.extMk a (n + 1) rfl ha = I.extMk b (n + 1) rfl hb) :
    ((Ext.mk₀ f).comp (P.extMk a (n + 1) rfl ha) (zero_add n)).comp
        (Ext.mk₀ g) (add_zero n) =
      ((Ext.mk₀ f).comp (I.extMk b (n + 1) rfl hb) (zero_add n)).comp
        (Ext.mk₀ g) (add_zero n) := by
  exact congrArg (fun e => ((Ext.mk₀ f).comp e (zero_add n)).comp
    (Ext.mk₀ g) (add_zero n)) h

end CategoryTheory.Abelian

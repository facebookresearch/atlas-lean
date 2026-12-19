/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact

/-!
# Exact right-derived computations for complex diagrams

Whiskering the original exact-functor unit gives the computation on any
category-indexed diagram of bounded-below complexes. The lower bounds may
vary with the objects of the diagram. Original diagram transformations,
reindexing functors, and arbitrary additive coefficient transformations
retain their actual component maps. No uniform lower bound is chosen.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD uS vS uT vT

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {S : Type uS} [Category.{vS} S]

/-- **Exact derived unit for a diagram.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\eta_F(A):Q_D\circ F_*\circ A\simeq RF\circ Q_C\circ A.
\]

Source: derived here.
-/
def rightDerivedFunctorPlusExactFamilyIso (A : S ⥤ CochainComplex.Plus C) :
    A ⋙ F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      A ⋙ DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus :=
  Functor.isoWhiskerLeft A (rightDerivedFunctorPlusExactIso F)

/-- **Forward component of the family unit.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\eta_F(A)_s=\eta_F(A_s).
\]

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactFamilyIso_hom_app
    (A : S ⥤ CochainComplex.Plus C) (s : S) :
    (rightDerivedFunctorPlusExactFamilyIso F A).hom.app s =
      F.rightDerivedFunctorPlusUnit.app (A.obj s) := rfl

/-- **Inverse component of the family unit.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\eta_F(A)^{-1}_s=\mu_F(A_s).
\]

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactFamilyIso_inv_app
    (A : S ⥤ CochainComplex.Plus C) (s : S) :
    (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s =
      (rightDerivedFunctorPlusExactIso F).inv.app (A.obj s) := rfl

/-- **Family inverse followed by its unit.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\eta_F(A_s)\circ\mu_F(A_s)=1_{RF(Q_CA_s)}.
\]

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorPlusExactFamilyIso_inv_unit
    (A : S ⥤ CochainComplex.Plus C) (s : S) :
    (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s ≫
        F.rightDerivedFunctorPlusUnit.app (A.obj s) = 𝟙 _ :=
  rightDerivedFunctorPlusExactIso_inv_app_unit F (A.obj s)

/-- **Diagram arrows under the inverse unit.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\mu_F(A_t)\circ RF(Q_CA(f))=Q_D(F_*A(f))\circ\mu_F(A_s)\quad(f:s\to t).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyIso_naturality
    (A : S ⥤ CochainComplex.Plus C) {s t : S} (f : s ⟶ t) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (A.map f)) ≫
        (rightDerivedFunctorPlusExactFamilyIso F A).inv.app t =
      (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (A.map f)) :=
  (rightDerivedFunctorPlusExactFamilyIso F A).inv.naturality f

/-- **Maps of diagrams under the inverse unit.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\mu_F(B_s)\circ RF(Q_C\theta_s)=Q_D(F_*\theta_s)\circ\mu_F(A_s)\quad(\theta:A\to B).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyIso_map
    {A B : S ⥤ CochainComplex.Plus C} (η : A ⟶ B) (s : S) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (η.app s)) ≫
        (rightDerivedFunctorPlusExactFamilyIso F B).inv.app s =
      (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (η.app s)) :=
  rightDerivedFunctorPlusExactIso_naturality F (A.obj s) (B.obj s) (η.app s)

/-- **Reindexed family comparison.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\eta_F(A\circ u)_t=\eta_F(A)_{u(t)}\quad(u:T\to S).
\]

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactFamilyIso_reindex_app
    {T : Type uT} [Category.{vT} T] (u : T ⥤ S)
    (A : S ⥤ CochainComplex.Plus C) (t : T) :
    (rightDerivedFunctorPlusExactFamilyIso F (u ⋙ A)).app t =
      (rightDerivedFunctorPlusExactFamilyIso F A).app (u.obj t) := rfl

/-- **Maps between reindexing functors.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\mu_F(A_{v(t)})\circ RF(Q_CA(\theta_t))=Q_D(F_*A(\theta_t))\circ\mu_F(A_{u(t)})\quad(\theta:u\to
v).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyIso_reindex_map
    {T : Type uT} [Category.{vT} T] {u v : T ⥤ S} (θ : u ⟶ v)
    (A : S ⥤ CochainComplex.Plus C) (t : T) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (A.map (θ.app t))) ≫
        (rightDerivedFunctorPlusExactFamilyIso F (v ⋙ A)).inv.app t =
      (rightDerivedFunctorPlusExactFamilyIso F (u ⋙ A)).inv.app t ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (A.map (θ.app t))) :=
  rightDerivedFunctorPlusExactFamilyIso_naturality F A (θ.app t)

/-- **Coefficient maps of a complex family.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\mu_G(A_s)\circ R^+\tau(Q_CA_s)=Q_D(\tau_{A_s})\circ\mu_F(A_s)\quad(\tau:F\to G).
\]

Here \(\tau_{A_s}:F_*A_s\to G_*A_s\) is the original termwise coefficient map.

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyIso_coefficient
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : S ⥤ CochainComplex.Plus C) (s : S) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (A.obj s)) ≫
        (rightDerivedFunctorPlusExactFamilyIso G A).inv.app s =
      (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (A.obj s)) :=
  rightDerivedFunctorPlusExactIso_coefficient_naturality F τ (A.obj s)

/-- **Simultaneous family and coefficient maps.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\mu_G(B_s)\circ RG(Q_C\theta_s)\circ
R^+\tau(Q_CA_s)=Q_D(G_*\theta_s\circ\tau_{A_s})\circ\mu_F(A_s).
\]

Here \(\theta:A\to B\) and \(\tau:F\to G\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyIso_mixed_map
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    {A B : S ⥤ CochainComplex.Plus C} (η : A ⟶ B) (s : S) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (A.obj s)) ≫
        G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (η.app s)) ≫
        (rightDerivedFunctorPlusExactFamilyIso G B).inv.app s =
      (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (A.obj s) ≫
          G.mapCochainComplexPlus.map (η.app s)) := by
  rw [rightDerivedFunctorPlusExactFamilyIso_map]
  rw [← Category.assoc, rightDerivedFunctorPlusExactFamilyIso_coefficient]
  simp only [Functor.map_comp, Category.assoc]

/-- **Composition of family coefficient maps.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\mu_H(A_s)\circ R^+\sigma(Q_CA_s)\circ
R^+\tau(Q_CA_s)=Q_D(\sigma_{A_s}\circ\tau_{A_s})\circ\mu_F(A_s).
\]

Here \(\tau:F\to G\) and \(\sigma:G\to H\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyIso_coefficient_comp
    {G H : C ⥤ D} [G.Additive] [H.Additive]
    [G.PreservesHomology] [H.PreservesHomology] (τ : F ⟶ G) (σ : G ⟶ H)
    (A : S ⥤ CochainComplex.Plus C) (s : S) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (A.obj s)) ≫
        σ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (A.obj s)) ≫
        (rightDerivedFunctorPlusExactFamilyIso H A).inv.app s =
      (rightDerivedFunctorPlusExactFamilyIso F A).inv.app s ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (A.obj s) ≫
          σ.mapCochainComplexPlus.app (A.obj s)) := by
  simpa only [NatTrans.rightDerivedFunctorPlus_comp,
    NatTrans.mapCochainComplexPlus_comp, NatTrans.comp_app, Category.assoc] using
    rightDerivedFunctorPlusExactFamilyIso_coefficient F (τ ≫ σ) A s

/-- **Faithful reflection with varying degrees.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
Let
\(A:S\to\mathrm{Ch}^+(C)\) be a diagram of complexes, with a separate lower bound for each object.
Write \(RF=R^+F\), \(Q_C,Q_D\) for localization, and \(\eta_F(A_s):Q_D(F_*A_s)\simeq RF(Q_CA_s)\),
with inverse \(\mu_F(A_s)\). All displayed coefficient functors are additive and preserve
homology.

\[
\bigl(\forall s,\ H_D^{n(s)}(RF(Q_CA_s))=0\bigr)\ \Longleftrightarrow\ \bigl(\forall s,\
H_C^{n(s)}A_s=0\bigr).
\]

This equivalence requires \(F\) faithful; the function \(n:S\to\mathbb Z\) may vary with \(s\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactFamily_homology_isZero_iff
    [F.Faithful] (A : S ⥤ CochainComplex.Plus C) (n : S → ℤ) :
    (∀ s : S, IsZero ((DerivedCategory.Plus.homologyFunctor D (n s)).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (A.obj s))))) ↔
    ∀ s : S, IsZero ((A.obj s).obj.homology (n s)) := by
  exact forall_congr (fun s =>
    isZero_rightDerivedFunctorPlus_homology_iff_of_faithful F (A.obj s) (n s))

end CategoryTheory.Functor

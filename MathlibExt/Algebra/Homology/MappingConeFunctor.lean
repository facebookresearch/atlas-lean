/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# Functorial original cochain mapping cones

The functor uses the native homotopy-cofiber map of arrows. Its original
upper and lower coordinate maps retain the two components of every arrow
morphism. The bounded-below lift uses the actual source and target lower
bounds and keeps the same mapping-cone complex and arrow map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- **Integer predecessor for cochain cones.**

Let \(\mathrm{up}(\mathbb Z)\) be the native integer cochain shape, whose relation is \(i+1=j\).

\[
\forall j\in\mathbb Z,\ \exists i\in\mathbb Z,\ i+1=j.
\]

Source: derived here.
-/
theorem mappingConePredecessorWitness :
    ∀ j : ℤ, ∃ i : ℤ, (ComplexShape.up ℤ).Rel i j := by
  intro j
  exact ⟨j - 1, by change j - 1 + 1 = j; omega⟩

/-- **Functorial integer cochain cone.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T:\operatorname{Arr}(\mathrm{Ch}(C))\to\mathrm{Ch}(C),\qquad T(a)=\operatorname{Cone}(a),\quad
T(\alpha)=\operatorname{Cone}(\alpha).
\]

Source: derived here.
-/
def mappingConeArrowFunctor :
    Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj A := mappingCone A.hom
  map {A B} α := homotopyCofiber.mapArrowHom A.hom B.hom
    mappingConePredecessorWitness α
  map_id A := homotopyCofiber.mapArrowHom_id A.hom mappingConePredecessorWitness
  map_comp {A B D} α β := homotopyCofiber.mapArrowHom_comp A.hom B.hom D.hom
    mappingConePredecessorWitness α β

/-- **Underlying object of the cone functor.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T(a)=\operatorname{Cone}(a).
\]

Source: derived here.
-/
@[simp]
theorem mappingConeArrowFunctor_obj (A : Arrow (CochainComplex C ℤ)) :
    (mappingConeArrowFunctor C).obj A = mappingCone A.hom := rfl

/-- **Native arrow map of the cone functor.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T(\alpha)=\operatorname{homotopyCofiber.mapArrowHom}(a,b,\alpha).
\]

Source: derived here.
-/
@[simp]
theorem mappingConeArrowFunctor_map {A B : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) :
    (mappingConeArrowFunctor C).map α = homotopyCofiber.mapArrowHom A.hom B.hom
      mappingConePredecessorWitness α := rfl

/-- **Upper component of a cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T(\alpha)^n\circ i_a^+=i_b^+\circ u^{n+1}.
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConeArrowFunctor_map_inl
    {A B : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) (n : ℤ) :
    homotopyCofiber.inlX A.hom (n + 1) n rfl ≫
        ((mappingConeArrowFunctor C).map α).f n =
      α.left.f (n + 1) ≫ homotopyCofiber.inlX B.hom (n + 1) n rfl := by
  dsimp only [mappingConeArrowFunctor]
  simp [homotopyCofiber.mapArrowHom, homotopyCofiber.desc_f,
    homotopyCofiber.inrCompHomotopy_hom, Category.assoc]

/-- **Lower component of a cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T(\alpha)^n\circ i_a^-=i_b^-\circ v^n.
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConeArrowFunctor_map_inr
    {A B : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) (n : ℤ) :
    homotopyCofiber.inrX A.hom n ≫ ((mappingConeArrowFunctor C).map α).f n =
      α.right.f n ≫ homotopyCofiber.inrX B.hom n := by
  simp [mappingConeArrowFunctor, homotopyCofiber.mapArrowHom]

/-- **Upper projection after a cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
\pi_b^+\circ T(\alpha)^n\circ i_a^+=u^{n+1}.
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConeArrowFunctor_inl_map_fst
    {A B : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) (n : ℤ) :
    homotopyCofiber.inlX A.hom (n + 1) n rfl ≫
        ((mappingConeArrowFunctor C).map α).f n ≫
        homotopyCofiber.fstX B.hom n (n + 1) rfl = α.left.f (n + 1) := by
  rw [mappingConeArrowFunctor_map_inl_assoc]
  simp

/-- **Lower projection after a cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
\pi_b^-\circ T(\alpha)^n\circ i_a^-=v^n.
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConeArrowFunctor_inr_map_snd
    {A B : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) (n : ℤ) :
    homotopyCofiber.inrX A.hom n ≫ ((mappingConeArrowFunctor C).map α).f n ≫
        homotopyCofiber.sndX B.hom n = α.right.f n := by
  rw [mappingConeArrowFunctor_map_inr_assoc]
  simp

/-- **Zero arrow components give a zero cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
u=0\ \land\ v=0\quad\Longrightarrow\quad T(\alpha)=0.
\]

Source: derived here.
-/
theorem mappingConeArrowFunctor_map_eq_zero
    {A B : Arrow (CochainComplex C ℤ)} (α : A ⟶ B)
    (hl : α.left = 0) (hr : α.right = 0) :
    (mappingConeArrowFunctor C).map α = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply homotopyCofiber.ext_from_X A.hom n (n + 1) rfl
  · simp [mappingConeArrowFunctor_map_inl, hl]
  · simp [mappingConeArrowFunctor_map_inr, hr]

/-- **Upper component of composed cone maps.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T(\beta)^n\circ T(\alpha)^n\circ i_a^+=i_c^+\circ u_\beta^{n+1}\circ
u_\alpha^{n+1}\quad(\alpha:a\to b,\ \beta:b\to c).
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConeArrowFunctor_comp_inl
    {A B D : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) (β : B ⟶ D) (n : ℤ) :
    homotopyCofiber.inlX A.hom (n + 1) n rfl ≫
        ((mappingConeArrowFunctor C).map α ≫ (mappingConeArrowFunctor C).map β).f n =
      α.left.f (n + 1) ≫ β.left.f (n + 1) ≫
        homotopyCofiber.inlX D.hom (n + 1) n rfl := by
  rw [HomologicalComplex.comp_f, mappingConeArrowFunctor_map_inl_assoc,
    mappingConeArrowFunctor_map_inl]

/-- **Lower component of composed cone maps.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be an integer cochain
map and \(T(a)=\operatorname{Cone}(a)\). Write \(i_a^+:X^{n+1}\to T(a)^n\), \(i_a^-:Y^n\to
T(a)^n\), and \(\pi_a^+,\pi_a^-\) for the native inclusions and projections. An arrow map
\(\alpha=(u,v):a\to b\) satisfies \(v\circ a=b\circ u\).

\[
T(\beta)^n\circ T(\alpha)^n\circ i_a^-=i_c^-\circ v_\beta^n\circ v_\alpha^n\quad(\alpha:a\to b,\
\beta:b\to c).
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConeArrowFunctor_comp_inr
    {A B D : Arrow (CochainComplex C ℤ)} (α : A ⟶ B) (β : B ⟶ D) (n : ℤ) :
    homotopyCofiber.inrX A.hom n ≫
        ((mappingConeArrowFunctor C).map α ≫ (mappingConeArrowFunctor C).map β).f n =
      α.right.f n ≫ β.right.f n ≫ homotopyCofiber.inrX D.hom n := by
  rw [HomologicalComplex.comp_f, mappingConeArrowFunctor_map_inr_assoc,
    mappingConeArrowFunctor_map_inr]

/-- **Functorial bounded-below cone.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a map in
\(\mathrm{Ch}^+(C)\) and \(T(a)=\operatorname{Cone}(a)\). The cone is bounded below using the
separate bounds of \(X,Y\). Write \(i_a^+,i_a^-\) for its native upper and lower inclusions, and
\(\alpha=(u,v)\) for an arrow map.

\[
T:\operatorname{Arr}(\mathrm{Ch}^+(C))\to\mathrm{Ch}^+(C),\qquad
a\longmapsto\operatorname{Cone}(a).
\]

If \(X,Y\) vanish below \(b_X,b_Y\), the cone vanishes below \(\min(b_X-1,b_Y)\).

Source: derived here.
-/
def mappingConePlusArrowFunctor :
    Arrow (CochainComplex.Plus C) ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _
    ((CochainComplex.Plus.ι C).mapArrow ⋙ mappingConeArrowFunctor C) (fun A => by
      change CochainComplex.plus C (mappingCone A.hom.hom)
      obtain ⟨n, hn⟩ := A.left.property
      obtain ⟨m, hm⟩ := A.right.property
      letI : A.left.obj.IsStrictlyGE n := hn
      letI : A.right.obj.IsStrictlyGE m := hm
      refine ⟨min (n - 1) m, ?_⟩
      exact isStrictlyGE_mappingCone A.hom.hom n m _ (by omega) (by omega))

/-- **Original object of the bounded cone lift.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a map in
\(\mathrm{Ch}^+(C)\) and \(T(a)=\operatorname{Cone}(a)\). The cone is bounded below using the
separate bounds of \(X,Y\). Write \(i_a^+,i_a^-\) for its native upper and lower inclusions, and
\(\alpha=(u,v)\) for an arrow map.

\[
\operatorname{underlying}(T(a))=\operatorname{Cone}(\operatorname{underlying}(a)).
\]

Source: derived here.
-/
@[simp]
theorem mappingConePlusArrowFunctor_obj (A : Arrow (CochainComplex.Plus C)) :
    ((mappingConePlusArrowFunctor C).obj A).obj = mappingCone A.hom.hom := rfl

/-- **Original map of the bounded cone lift.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a map in
\(\mathrm{Ch}^+(C)\) and \(T(a)=\operatorname{Cone}(a)\). The cone is bounded below using the
separate bounds of \(X,Y\). Write \(i_a^+,i_a^-\) for its native upper and lower inclusions, and
\(\alpha=(u,v)\) for an arrow map.

\[
\operatorname{underlying}(T(\alpha))=T(\operatorname{underlying}(\alpha)).
\]

Source: derived here.
-/
@[simp]
theorem mappingConePlusArrowFunctor_map
    {A B : Arrow (CochainComplex.Plus C)} (α : A ⟶ B) :
    ((mappingConePlusArrowFunctor C).map α).hom =
      (mappingConeArrowFunctor C).map ((CochainComplex.Plus.ι C).mapArrow.map α) := rfl

/-- **Upper component of a bounded cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a map in
\(\mathrm{Ch}^+(C)\) and \(T(a)=\operatorname{Cone}(a)\). The cone is bounded below using the
separate bounds of \(X,Y\). Write \(i_a^+,i_a^-\) for its native upper and lower inclusions, and
\(\alpha=(u,v)\) for an arrow map.

\[
T(\alpha)^n\circ i_a^+=i_b^+\circ u^{n+1}.
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConePlusArrowFunctor_map_inl
    {A B : Arrow (CochainComplex.Plus C)} (α : A ⟶ B) (n : ℤ) :
    homotopyCofiber.inlX A.hom.hom (n + 1) n rfl ≫
        ((mappingConePlusArrowFunctor C).map α).hom.f n =
      α.left.hom.f (n + 1) ≫ homotopyCofiber.inlX B.hom.hom (n + 1) n rfl :=
  mappingConeArrowFunctor_map_inl C ((CochainComplex.Plus.ι C).mapArrow.map α) n

/-- **Lower component of a bounded cone map.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a map in
\(\mathrm{Ch}^+(C)\) and \(T(a)=\operatorname{Cone}(a)\). The cone is bounded below using the
separate bounds of \(X,Y\). Write \(i_a^+,i_a^-\) for its native upper and lower inclusions, and
\(\alpha=(u,v)\) for an arrow map.

\[
T(\alpha)^n\circ i_a^-=i_b^-\circ v^n.
\]

Source: derived here.
-/
@[reassoc]
theorem mappingConePlusArrowFunctor_map_inr
    {A B : Arrow (CochainComplex.Plus C)} (α : A ⟶ B) (n : ℤ) :
    homotopyCofiber.inrX A.hom.hom n ≫ ((mappingConePlusArrowFunctor C).map α).hom.f n =
      α.right.hom.f n ≫ homotopyCofiber.inrX B.hom.hom n :=
  mappingConeArrowFunctor_map_inr C ((CochainComplex.Plus.ι C).mapArrow.map α) n

end CochainComplex

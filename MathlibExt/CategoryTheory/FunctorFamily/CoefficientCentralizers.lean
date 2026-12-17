/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientHomProbes
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Actual coefficient centralizers and commuting transport

For an endomorphism of a coefficient functor, its categorical commutator is
an integer-linear operator on the original natural-transformation hom group.
The kernel is the actual centralizer: it contains precisely the coefficient
maps that commute, and is closed under composition. No noncommutative
scalar-linear functor or expected transport comparison is imposed.

An actual intertwining natural isomorphism transports these maps by its
ordered inverse-map-map composite. The equations preserve both endpoints
and allow Hom tests on arbitrary objects of the target.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace MathlibExt.CoefficientHom

variable {C : Type uC} [Category.{vC} C]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F G : C ⥤ E}

/-- **The actual coefficient commutator is integer-linear.**
For \(e:F\Rightarrow F\), the operator is
\(a\mapsto a\gg e-e\gg a\) on the native natural-transformation hom group.

**Context.** The source category is arbitrary and the target is
preadditive. Only the canonical integer scalar action is used.

Source: derived here. -/
def commutatorLinear (e : F ⟶ F) : (F ⟶ F) →ₗ[ℤ] (F ⟶ F) :=
  CategoryTheory.Linear.rightComp ℤ F e - CategoryTheory.Linear.leftComp ℤ F e

/-- **The commutator retains its two ordered composites.**
For \(a,e:F\Rightarrow F\), its value is \(a\gg e-e\gg a\),
computed in the native preadditive functor category.

Source: derived here. -/
@[simp] theorem commutatorLinear_apply (e a : F ⟶ F) :
    commutatorLinear e a = a ≫ e - e ≫ a := rfl

/-- **The coefficient centralizer is the actual commutator kernel.**
The submodule consists of \(a\) with \(a\gg e=e\gg a\), inside the
existing integer module of coefficient endomorphisms.

**Context.** No action over a potentially noncommutative scalar ring or
new endomorphism multiplication convention is introduced.

Source: derived here. -/
def coefficientCentralizer (e : F ⟶ F) : Submodule ℤ (F ⟶ F) :=
  (commutatorLinear e).ker

/-- **Membership is the original coefficient commutation equation.**
One has \(a\in Z(e)\) exactly when \(a\gg e=e\gg a\).

**Context.** The submodule and equality use the same native coefficient
endomorphism type in the preadditive functor category.

Source: derived here. -/
theorem mem_coefficientCentralizer_iff (e a : F ⟶ F) :
    a ∈ coefficientCentralizer e ↔ a ≫ e = e ≫ a := by
  change a ≫ e - e ≫ a = 0 ↔ a ≫ e = e ≫ a
  exact sub_eq_zero

/-- **The identity coefficient lies in every centralizer.**
For \(e:F\Rightarrow F\), one has \(1_F\in Z(e)\).

**Context.** This is the native left and right identity law in the
preadditive functor category, with no scalar invertibility hypothesis.

Source: derived here. -/
theorem id_mem_coefficientCentralizer (e : F ⟶ F) :
    (𝟙 F) ∈ coefficientCentralizer e := by
  rw [mem_coefficientCentralizer_iff, Category.id_comp, Category.comp_id]

/-- **Commuting coefficient maps are closed under ordered composition.**
If \(a,b\in Z(e)\), then \(a\gg b\in Z(e)\).

**Context.** The original categorical composition is retained. Both
commutation equations have the same actual coefficient endomorphism \(e\).

Source: derived here. -/
theorem comp_mem_coefficientCentralizer (e a b : F ⟶ F)
    (ha : a ∈ coefficientCentralizer e) (hb : b ∈ coefficientCentralizer e) :
    (a ≫ b) ∈ coefficientCentralizer e := by
  rw [mem_coefficientCentralizer_iff] at ha hb ⊢
  rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]

/-- **A centralizer equation holds in every actual component.**
If \(a\in Z(e)\), then \(a_X\gg e_X=e_X\gg a_X\) for every \(X\).

**Context.** Component evaluation uses the original natural transformation
and native functor-category composition; no objectwise model is substituted.

Source: derived here. -/
theorem component_commutes_of_mem_coefficientCentralizer (e a : F ⟶ F)
    (ha : a ∈ coefficientCentralizer e) (X : C) :
    a.app X ≫ e.app X = e.app X ≫ a.app X := by
  exact congrArg (fun b : F ⟶ F => b.app X) ((mem_coefficientCentralizer_iff e a).mp ha)

/-- **Identity Hom probes detect a component commutator equation.**
The equality \(a_X\gg e_X=e_X\gg a_X\) is equivalent to all
\(f\gg a_X\gg e_X=f\gg e_X\gg a_X\), for \(f:U\to F(X)\).

**Context.** The test object is arbitrary; the identity at \(F(X)\)
supplies the converse, so no detecting-family outcome is assumed.

Source: derived here. -/
theorem component_commutes_iff_source_tests (e a : F ⟶ F) (X : C) :
    a.app X ≫ e.app X = e.app X ≫ a.app X ↔
      ∀ (U : E) (f : U ⟶ F.obj X),
        f ≫ (a.app X ≫ e.app X) = f ≫ (e.app X ≫ a.app X) := by
  constructor
  · intro h U f
    rw [h]
  · intro h
    simpa only [Category.id_comp] using h (F.obj X) (𝟙 _)

/-- **An actual coefficient isomorphism transports endomorphisms linearly.**
For \(s:F\cong G\), the map is \(a\mapsto s^{-1}\gg a\gg s\).

**Context.** The native integer-linear Hom congruence is used in the
preadditive functor category; the given isomorphism is an actual input.

Source: derived here. -/
def coefficientConjugateLinear (s : F ≅ G) : (F ⟶ F) ≃ₗ[ℤ] (G ⟶ G) :=
  CategoryTheory.Linear.homCongr ℤ s s

/-- **Coefficient conjugation preserves the actual composition order.**
Its value at \(a\) is \((s^{-1}\gg a)\gg s\) with the original maps.

**Context.** The left-associated expression is the native Hom-congruence
forward map and keeps both actual endpoints.

Source: derived here. -/
@[simp] theorem coefficientConjugateLinear_apply (s : F ≅ G) (a : F ⟶ F) :
    coefficientConjugateLinear s a = (s.inv ≫ a) ≫ s.hom := rfl

/-- **An intertwining isomorphism preserves coefficient commutation.**
If \(e\gg s=s\gg d\) and \(a\gg e=e\gg a\), then
\((s^{-1}as)\gg d=d\gg(s^{-1}as)\).

**Context.** \(s:F\cong G\) is an actual natural isomorphism and the
intertwining equation retains the original coefficient maps \(e,d\).

Source: derived here. -/
theorem conjugate_mem_coefficientCentralizer (s : F ≅ G) (e a : F ⟶ F)
    (d : G ⟶ G) (hs : e ≫ s.hom = s.hom ≫ d)
    (ha : a ∈ coefficientCentralizer e) :
    coefficientConjugateLinear s a ∈ coefficientCentralizer d := by
  rw [mem_coefficientCentralizer_iff] at ha ⊢
  change ((s.inv ≫ a) ≫ s.hom) ≫ d = d ≫ ((s.inv ≫ a) ≫ s.hom)
  have hinv : s.inv ≫ e = d ≫ s.inv := by
    calc
      s.inv ≫ e = (s.inv ≫ e) ≫ (s.hom ≫ s.inv) := by
        rw [s.hom_inv_id, Category.comp_id]
      _ = (s.inv ≫ (e ≫ s.hom)) ≫ s.inv := by simp only [Category.assoc]
      _ = (s.inv ≫ (s.hom ≫ d)) ≫ s.inv := by rw [hs]
      _ = ((s.inv ≫ s.hom) ≫ d) ≫ s.inv := by simp only [Category.assoc]
      _ = d ≫ s.inv := by rw [s.inv_hom_id, Category.id_comp]
  calc
    ((s.inv ≫ a) ≫ s.hom) ≫ d = s.inv ≫ a ≫ (s.hom ≫ d) := by
      simp only [Category.assoc]
    _ = s.inv ≫ a ≫ (e ≫ s.hom) := by rw [← hs]
    _ = s.inv ≫ ((a ≫ e) ≫ s.hom) := by simp only [Category.assoc]
    _ = s.inv ≫ ((e ≫ a) ≫ s.hom) := by rw [ha]
    _ = (s.inv ≫ e) ≫ a ≫ s.hom := by simp only [Category.assoc]
    _ = d ≫ ((s.inv ≫ a) ≫ s.hom) := by rw [hinv]; simp only [Category.assoc]

end MathlibExt.CoefficientHom

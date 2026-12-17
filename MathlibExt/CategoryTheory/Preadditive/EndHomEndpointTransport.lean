/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomCoimageTransport

/-!
# Actual endpoint changes of native end-Hom operator quotients

Native integer-linear Hom congruence transports source and target endpoints.
An actual intertwining equation on the target endomorphisms makes the two
postcomposition operators commute with that Hom congruence. Their native
kernel quotients are therefore linearly equivalent by the original endpoint
maps and inverse maps.

The comparison retains the native ordered map s⁻¹ f t. No expected coimage
isomorphism is a premise, and no noncommutative scalar-linear functor is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X X' Y Y' : E}

/-- **Actual endpoint Hom congruence intertwines the end-Hom operators.**
For \(s:X\cong X'\), \(t:Y\cong Y'\), and
\(e\gg t=t\gg e'\), one has
\(T_{s,t}(P_e(f))=P_{e'}(T_{s,t}(f))\).

**Context.** The map \(T\) is the native integer-linear Hom congruence;
the displayed equation is the actual target intertwining square.

Source: derived here. -/
theorem homCongr_postOperator (s : X ≅ X') (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (f : X ⟶ Y) :
    CategoryTheory.Linear.homCongr ℤ s t (postOperator X e f) =
      postOperator X' e' (CategoryTheory.Linear.homCongr ℤ s t f) := by
  change (s.inv ≫ (f ≫ e.asHom)) ≫ t.hom = ((s.inv ≫ f) ≫ t.hom) ≫ e'.asHom
  simp only [Category.assoc]
  rw [ht]

/-- **Actual Hom endpoint transport reflects operator zero in both directions.**
For the same square, \(P_{e'}(T_{s,t}(f))=0\iff P_e(f)=0\).

**Context.** Injectivity of the native Hom congruence and its actual
linear zero law supply the reflection, not an expected kernel comparison.

Source: derived here. -/
theorem homCongr_postOperator_zero_iff (s : X ≅ X') (t : Y ≅ Y')
    (e : End Y) (e' : End Y') (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (f : X ⟶ Y) :
    postOperator X' e' (CategoryTheory.Linear.homCongr ℤ s t f) = 0 ↔
      postOperator X e f = 0 := by
  rw [← homCongr_postOperator s t e e' ht]
  constructor
  · intro h
    apply (CategoryTheory.Linear.homCongr ℤ s t).injective
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

/-- **The actual inverse endpoint maps retain the inverse intertwining equation.**
From \(e\gg t=t\gg e'\), one obtains
\(e'\gg t^{-1}=t^{-1}\gg e\).

**Context.** The native target isomorphism supplies the inverse law;
the original endomorphism and target maps retain their actual order.

Source: derived here. -/
theorem inverse_endpoint_intertwining (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) :
    e'.asHom ≫ t.inv = t.inv ≫ e.asHom := by
  apply (cancel_epi t.hom).mp
  calc
    t.hom ≫ (e'.asHom ≫ t.inv) = (t.hom ≫ e'.asHom) ≫ t.inv := by
      rw [Category.assoc]
    _ = (e.asHom ≫ t.hom) ≫ t.inv := by rw [← ht]
    _ = e.asHom := by rw [Category.assoc, t.hom_inv_id, Category.comp_id]
    _ = t.hom ≫ (t.inv ≫ e.asHom) := by
      rw [← Category.assoc, t.hom_inv_id, Category.id_comp]

/-- **Actual endpoint changes induce the native operator-coimage quotient map.**
The map is \([f]\mapsto[s^{-1}ft]\) from the coimage of \(P_e\)
to the coimage of \(P_{e'}\).

**Context.** Operator intertwining proves the actual kernel inclusion,
and the native submodule quotient map is used without an outcome-isomorphism premise.

Source: derived here. -/
def endpointCoimageMap (s : X ≅ X') (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) : Coimage X e →ₗ[ℤ] Coimage X' e' :=
  (postOperator X e).ker.mapQ (postOperator X' e').ker
    (CategoryTheory.Linear.homCongr ℤ s t).toLinearMap (by
      intro f hf
      exact (homCongr_postOperator_zero_iff s t e e' ht f).mpr hf)

/-- **The endpoint quotient map retains its original Hom representative.**
The value of \([f]\) is the native class of \((s^{-1}\gg f)\gg t\).

Source: derived here. -/
@[simp] theorem endpointCoimageMap_mk (s : X ≅ X') (t : Y ≅ Y')
    (e : End Y) (e' : End Y') (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (f : X ⟶ Y) :
    endpointCoimageMap s t e e' ht (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ((s.inv ≫ f) ≫ t.hom) := rfl

/-- **Actual inverse endpoint transport is a left inverse on coimages.**
Transport by the inverse endpoints after the endpoints returns every
original native coimage class.

**Context.** The representative is restored by the two actual endpoint
inverse laws, using the native quotient projection's surjectivity.

Source: derived here. -/
theorem endpointCoimageMap_inverse (s : X ≅ X') (t : Y ≅ Y')
    (e : End Y) (e' : End Y') (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom)
    (q : Coimage X e) :
    endpointCoimageMap s.symm t.symm e' e (inverse_endpoint_intertwining t e e' ht)
      (endpointCoimageMap s t e e' ht q) = q := by
  obtain ⟨f, rfl⟩ := (postOperator X e).ker.mkQ_surjective q
  simp only [endpointCoimageMap_mk, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end MathlibExt.EndHom

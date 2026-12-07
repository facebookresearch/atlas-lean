/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyMaps
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Literal maps, homotopies and quasi-isomorphisms of zero families

Maps between the actual all-integer zero complexes are their original
degree maps. Their native homotopy equation has zero differential terms,
so homotopic maps are equal. The earned homology chart then identifies
quasi-isomorphisms with degreewise isomorphisms, hence with literal cochain
isomorphisms. These facts detect original nonzero maps before an additive
coefficient functor kills them in the unbounded computation clients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroDifferentialFamilyRigidity

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : ℤ → C}

/-- The actual complex map has no extra data beyond the degree maps. -/
def homEquiv : (ZeroDifferentialFamily.complex X ⟶ ZeroDifferentialFamily.complex Y) ≃
    (∀ q, X q ⟶ Y q) where
  toFun f := f.f
  invFun := ZeroDifferentialFamily.map
  left_inv f := by ext q; rfl
  right_inv _ := rfl

theorem homotopy_eq {f g : ZeroDifferentialFamily.complex X ⟶ ZeroDifferentialFamily.complex Y}
    (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro q
  simpa only [dNext, prevD, ZeroDifferentialFamily.complex, zero_comp,
    comp_zero, zero_add] using h.comm q

theorem homotopy_iff_eq (f g : ZeroDifferentialFamily.complex X ⟶ ZeroDifferentialFamily.complex Y) :
    Nonempty (Homotopy f g) ↔ f = g :=
  ⟨fun ⟨h⟩ => homotopy_eq h, fun h => ⟨Homotopy.ofEq h⟩⟩

/-- The formula retains the native homology map and both original
zero-differential quotient/inclusion factors. -/
theorem degree_map_value (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    f q = (ZeroDifferentialFamily.homologyIso X q).inv ≫
      homologyMap (ZeroDifferentialFamily.map f) q ≫
      (ZeroDifferentialFamily.homologyIso Y q).hom := by
  rw [ZeroDifferentialFamilyMaps.homology_map,
    Iso.inv_hom_id_assoc]

theorem quasiIso_map_iff (f : ∀ q, X q ⟶ Y q) :
    QuasiIso (ZeroDifferentialFamily.map f) ↔ ∀ q, IsIso (f q) := by
  constructor
  · intro h
    haveI := h
    intro q
    rw [degree_map_value f q]
    infer_instance
  · intro h
    haveI (q : ℤ) : IsIso ((ZeroDifferentialFamily.map f).f q) := h q
    haveI := HomologicalComplex.Hom.isIso_of_components (ZeroDifferentialFamily.map f)
    infer_instance

theorem quasiIso_iff_isIso (f : ZeroDifferentialFamily.complex X ⟶ ZeroDifferentialFamily.complex Y) :
    QuasiIso f ↔ IsIso f := by
  constructor
  · intro h
    have hf : ZeroDifferentialFamily.map f.f = f := by ext q; rfl
    have h' : QuasiIso (ZeroDifferentialFamily.map f.f) := by
      rw [hf]
      exact h
    haveI (q : ℤ) : IsIso (f.f q) := (quasiIso_map_iff f.f).mp h' q
    exact HomologicalComplex.Hom.isIso_of_components f
  · intro h
    haveI := h
    infer_instance

theorem homology_map_eq_zero_iff (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    homologyMap (ZeroDifferentialFamily.map f) q = 0 ↔ f q = 0 := by
  constructor
  · intro h
    rw [degree_map_value f q, h, zero_comp, comp_zero]
  · intro h
    apply (cancel_mono (ZeroDifferentialFamily.homologyIso Y q).hom).1
    rw [ZeroDifferentialFamilyMaps.homology_map, h, comp_zero, zero_comp]

end CochainComplex.ZeroDifferentialFamilyRigidity

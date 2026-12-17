/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.FunctorRetractCentralizerTransport
public import Mathlib.Tactic.Abel

/-!
# Original images and complements of split idempotents on hom groups

For \(a^2=a\) in \(\operatorname{End}_C(Y)\), the fixed hom submodule is the
image of postcomposition by \(a\), and the annihilated hom submodule is the
image of postcomposition by \(1-a\). Every original arrow has a unique
decomposition \(x=(x\gg a)+(x-x\gg a)\) into these two submodules.

If the idempotent comes from a native retract \(r:U\triangleleft Y\), its
fixed arrows are exactly those factoring through the original inclusion
\(i:U\to Y\). An additive functor preserves these two actual components,
including the factorization witness. This uses neither an abstract splitting
choice nor exactness of the functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.CentralizerHom

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {X Y U : C} (a : End Y)

private lemma idempotent_asHom (ha : a * a = a) :
    a.asHom ≫ a.asHom = a.asHom := congrArg End.asHom ha

/-- **The fixed hom submodule is the original idempotent image.**
For \(a^2=a\), an arrow \(x:X\to Y\) is fixed exactly when \(x=y\gg a\)
for some original arrow \(y:X\to Y\).

Source: derived here. -/
theorem mem_fixed_iff_image (ha : a * a = a) (x : X ⟶ Y) :
    x ∈ fixed a ↔ ∃ y : X ⟶ Y, y ≫ a.asHom = x := by
  constructor
  · intro hx
    exact ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    change (y ≫ a.asHom) ≫ a.asHom = y ≫ a.asHom
    rw [Category.assoc, idempotent_asHom a ha]

/-- **The annihilated hom submodule is the original complementary image.**
For \(a^2=a\), an arrow \(x:X\to Y\) is annihilated by \(a\) exactly when
\(x=y\gg(1-a)\) for an original arrow \(y:X\to Y\).

Source: derived here. -/
theorem mem_annihilated_iff_complement_image (ha : a * a = a) (x : X ⟶ Y) :
    x ∈ annihilated a ↔ ∃ y : X ⟶ Y, y ≫ (1 - a).asHom = x := by
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    change x ≫ (𝟙 Y - a.asHom) = x
    rw [Preadditive.comp_sub, Category.comp_id, hx, sub_zero]
  · rintro ⟨y, rfl⟩
    change (y ≫ (𝟙 Y - a.asHom)) ≫ a.asHom = 0
    rw [Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
      Category.assoc, idempotent_asHom a ha, sub_self]

/-- **Every original arrow has its fixed and complementary components.**
For \(a^2=a\), the arrows \(x\gg a\) and \(x-x\gg a\) are respectively
fixed and annihilated, and sum to \(x\).

Source: derived here. -/
theorem decomposition (ha : a * a = a) (x : X ⟶ Y) :
    x ≫ a.asHom ∈ fixed a ∧ x - x ≫ a.asHom ∈ annihilated a ∧
      x = x ≫ a.asHom + (x - x ≫ a.asHom) := by
  refine ⟨?_, ?_, ?_⟩
  · change (x ≫ a.asHom) ≫ a.asHom = x ≫ a.asHom
    rw [Category.assoc, idempotent_asHom a ha]
  · change (x - x ≫ a.asHom) ≫ a.asHom = 0
    rw [Preadditive.sub_comp, Category.assoc, idempotent_asHom a ha, sub_self]
  · abel

/-- **The two invariant hom submodules have zero intersection.**
An arrow simultaneously satisfying \(x\gg a=x\) and \(x\gg a=0\) is zero;
this conclusion does not require \(a\) to be idempotent.

Source: derived here. -/
theorem fixed_inf_annihilated : fixed a ⊓ annihilated a = ⊥ := by
  apply le_antisymm
  · intro x hx
    have h : x = 0 := hx.1.symm.trans hx.2
    simpa only [Submodule.mem_bot] using h
  · exact bot_le

/-- **A decomposition into fixed and annihilated arrows is unique.**
If \(x=u+v\), \(u\gg a=u\), and \(v\gg a=0\), then the components are
\(u=x\gg a\) and \(v=x-x\gg a\). No splitting or idempotence premise is needed.

Source: derived here. -/
theorem decomposition_unique (x u v : X ⟶ Y) (hu : u ∈ fixed a)
    (hv : v ∈ annihilated a) (hx : x = u + v) :
    u = x ≫ a.asHom ∧ v = x - x ≫ a.asHom := by
  have h : x ≫ a.asHom = u := by
    rw [hx, Preadditive.add_comp, hu, hv, add_zero]
  refine ⟨h.symm, ?_⟩
  rw [h, hx, add_sub_cancel_left]

/-- **A retract projector is fixed exactly on arrows through its original inclusion.**
For native \(r:U\triangleleft Y\), an arrow \(x:X\to Y\) is fixed by
\(p=r.r\gg r.i\) exactly when \(x=y\gg r.i\) for some \(y:X\to U\).

Source: derived here. -/
theorem mem_retract_fixed_iff (r : Retract U Y) (x : X ⟶ Y) :
    x ∈ fixed (retractEndProjector r) ↔ ∃ y : X ⟶ U, y ≫ r.i = x := by
  constructor
  · intro hx
    refine ⟨x ≫ r.r, ?_⟩
    change x ≫ (r.r ≫ r.i) = x at hx
    exact (Category.assoc x r.r r.i).trans hx
  · rintro ⟨y, rfl⟩
    change (y ≫ r.i) ≫ (r.r ≫ r.i) = y ≫ r.i
    calc
      _ = (y ≫ (r.i ≫ r.r)) ≫ r.i := by simp only [Category.assoc]
      _ = _ := by rw [r.retract, Category.comp_id]

variable (F : C ⥤ D) [F.Additive]

/-- **An additive functor maps the original fixed component.**
For every \(a\) and \(x\), the mapped fixed-component formula is
\(F(x\gg a)=F(x)\gg F(a)\), on the original arrows rather than a chosen image object.

Source: derived here. -/
theorem map_fixed_component (x : X ⟶ Y) :
    F.map (x ≫ a.asHom) = F.map x ≫ (F.mapEndRingHom Y a).asHom := F.map_comp _ _

/-- **An additive functor maps the original complementary component.**
The original difference \(x-x\gg a\) maps to
\(F(x)-F(x)\gg F(a)\), without a flatness or exactness assumption.

Source: derived here. -/
theorem map_complement_component (x : X ⟶ Y) :
    F.map (x - x ≫ a.asHom) =
      F.map x - F.map x ≫ (F.mapEndRingHom Y a).asHom := by
  rw [F.map_sub, F.map_comp]

/-- **The original retract image witness transports through the native mapped retract.**
If \(y\gg r.i=x\), then \(F(y)\gg(F(r)).i=F(x)\). Thus the same factorization
witness gives fixed membership for the mapped projector.

Source: derived here. -/
theorem map_retract_fixed_witness (r : Retract U Y) (x : X ⟶ Y)
    (y : X ⟶ U) (hy : y ≫ r.i = x) :
    F.map y ≫ (r.map F).i = F.map x ∧
      F.map x ∈ fixed (retractEndProjector (r.map F)) := by
  have h : F.map y ≫ (r.map F).i = F.map x := by
    change F.map y ≫ F.map r.i = F.map x
    rw [← F.map_comp, hy]
  exact ⟨h, (mem_retract_fixed_iff (r.map F) (F.map x)).mpr ⟨F.map y, h⟩⟩

end CategoryTheory.CentralizerHom

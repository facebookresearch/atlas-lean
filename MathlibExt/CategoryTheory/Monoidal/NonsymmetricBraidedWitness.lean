/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.Ring.Basic

/-!
# Concrete nonsymmetric braided category from an integer bicharacter

Minimal skeletal example with objects given by integers (wrapped in `Bichar`
to avoid the ambient preorder category instance on `ℤ` while remaining in
bijection with `ℤ`). A morphism `X ⟶ Y` carries a lifted equality
`PLift (X.val = Y.val)` together with an observable integer label; composition
adds labels and transports equalities. Tensor adds underlying integers and
labels. The associator and unitors carry label `0`; the braiding `β X Y`
carries label `X.val * Y.val` with inverse label `-(X.val * Y.val)`.

Bimultiplicativity `m * (n + p) = m * n + m * p` and `(m + n) * p = m * p + n * p`
gives the two hexagon identities honestly; the double braiding at `1, 1` has
label `2 ≠ 0`, hence is not the identity. This supplies the concrete
nonsymmetric witness required for the strict-3 obstruction.

Mathematical strategy follows the pinned primary sources (see blueprint):
Cheng–Gurski *The periodic table of n-categories II* Section 2.3–2.4
(Corollary 2.9, Proposition 2.10, Theorem 2.11, Corollary 2.12,
Proposition 2.14, Theorems 2.15--2.16) for the
doubly-degenerate/braided correspondence and delooping; Joyal–Street
*Braided Tensor Categories* (1993) for multiplication-to-braiding; and
Gordon–Power–Street *Coherence for tricategories* (1995) for tricategorical
background. These justify strategy only; all Lean claims are proved here.

Nonclaims: no symmetric structure is installed; no `Subsingleton` instance is
introduced; this file does not deloop the witness and does not claim the final
triequivalence obstruction.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace CategoryTheory
namespace NonsymmetricBraidedWitness

/-- Objects are integers, wrapped to keep the preorder category instance on `ℤ`
    from overlapping this concrete witness. -/
structure Bichar where
  val : ℤ
  deriving DecidableEq, Inhabited

/-- Projection of an explicit object to its underlying integer. -/
@[simp]
theorem Bichar_val_mk (n : ℤ) : (Bichar.mk n).val = n := rfl

/-- Category structure with observable integer labels; composition adds labels. -/
instance : Category Bichar where
  Hom X Y := PLift (X.val = Y.val) × ℤ
  id X := (PLift.up rfl, 0)
  comp f g := (PLift.up (f.1.down.trans g.1.down), f.2 + g.2)
  id_comp f := by
    obtain ⟨h, l⟩ := f
    apply Prod.ext
    · rfl
    · change (0 : ℤ) + l = l
      ring1
  comp_id f := by
    obtain ⟨h, l⟩ := f
    apply Prod.ext
    · rfl
    · change l + (0 : ℤ) = l
      ring1
  assoc f g h := by
    obtain ⟨h1, l1⟩ := f
    obtain ⟨h2, l2⟩ := g
    obtain ⟨h3, l3⟩ := h
    apply Prod.ext
    · rfl
    · change (l1 + l2) + l3 = l1 + (l2 + l3)
      ring1

@[simp]
private theorem comp_snd {X Y Z : Bichar} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).2 = f.2 + g.2 :=
  rfl

/-- Observable integer label of a morphism. -/
def label {X Y : Bichar} (f : X ⟶ Y) : ℤ :=
  f.2

/-- Skeletal equality carried by a morphism. -/
theorem skeletalEq {X Y : Bichar} (f : X ⟶ Y) : X.val = Y.val :=
  f.1.down

/-- Identity carries label `0`. -/
@[simp]
theorem label_id (X : Bichar) : label (𝟙 X) = 0 :=
  rfl

/-- Composition adds labels. -/
@[simp]
theorem label_comp {X Y Z : Bichar} (f : X ⟶ Y) (g : Y ⟶ Z) :
    label (f ≫ g) = label f + label g :=
  rfl

/-- An iso recovers equality of objects from the underlying integer equality. -/
theorem skeletal_obj_eq_of_iso {X Y : Bichar} (e : X ≅ Y) : X = Y := by
  have h : X.val = Y.val := e.hom.1.down
  cases X with
  | mk vx =>
    cases Y with
    | mk vy =>
      simp only at h
      subst h
      rfl

/-- Monoidal structure adding underlying integers and labels;
    associator and unitors carry label `0`. -/
instance : MonoidalCategory Bichar where
  tensorObj X Y := Bichar.mk (X.val + Y.val)
  tensorUnit := Bichar.mk 0
  whiskerLeft (X : Bichar) {Y₁ Y₂ : Bichar} (f : Y₁ ⟶ Y₂) :
      (Bichar.mk (X.val + Y₁.val)) ⟶ (Bichar.mk (X.val + Y₂.val)) :=
    (PLift.up (congrArg (X.val + ·) f.1.down), f.2)
  whiskerRight {X₁ X₂ : Bichar} (f : X₁ ⟶ X₂) (Y : Bichar) :
      (Bichar.mk (X₁.val + Y.val)) ⟶ (Bichar.mk (X₂.val + Y.val)) :=
    (PLift.up (congrArg (· + Y.val) f.1.down), f.2)
  associator X Y Z :=
    { hom := (PLift.up (add_assoc X.val Y.val Z.val), 0)
      inv := (PLift.up ((add_assoc X.val Y.val Z.val).symm), 0)
      hom_inv_id := by
        apply Prod.ext
        · rfl
        · change (0 : ℤ) + 0 = 0
          ring1
      inv_hom_id := by
        apply Prod.ext
        · rfl
        · change (0 : ℤ) + 0 = 0
          ring1 }
  leftUnitor X :=
    { hom := (PLift.up (zero_add X.val), 0)
      inv := (PLift.up ((zero_add X.val).symm), 0)
      hom_inv_id := by
        apply Prod.ext
        · rfl
        · change (0 : ℤ) + 0 = 0
          ring1
      inv_hom_id := by
        apply Prod.ext
        · rfl
        · change (0 : ℤ) + 0 = 0
          ring1 }
  rightUnitor X :=
    { hom := (PLift.up (add_zero X.val), 0)
      inv := (PLift.up ((add_zero X.val).symm), 0)
      hom_inv_id := by
        apply Prod.ext
        · rfl
        · change (0 : ℤ) + 0 = 0
          ring1
      inv_hom_id := by
        apply Prod.ext
        · rfl
        · change (0 : ℤ) + 0 = 0
          ring1 }
  tensorHom_def f g := rfl
  id_tensorHom_id X1 X2 := by
    apply Prod.ext
    · rfl
    · change (0 : ℤ) + 0 = 0
      ring1
  tensorHom_comp_tensorHom f1 f2 g1 g2 := by
    obtain ⟨h1, a1⟩ := f1
    obtain ⟨h2, a2⟩ := f2
    obtain ⟨k1, b1⟩ := g1
    obtain ⟨k2, b2⟩ := g2
    apply Prod.ext
    · rfl
    · change (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2)
      ring1
  whiskerLeft_id X Y := by
    apply Prod.ext
    · rfl
    · change (0 : ℤ) = 0
      rfl
  id_whiskerRight X Y := by
    apply Prod.ext
    · rfl
    · change (0 : ℤ) = 0
      rfl
  associator_naturality f1 f2 f3 := by
    obtain ⟨h1, a1⟩ := f1
    obtain ⟨h2, a2⟩ := f2
    obtain ⟨h3, a3⟩ := f3
    apply Prod.ext
    · rfl
    · change ((a1 + a2) + a3) + 0 = 0 + (a1 + (a2 + a3))
      ring1
  leftUnitor_naturality f := by
    obtain ⟨h, a⟩ := f
    apply Prod.ext
    · rfl
    · change a + 0 = 0 + a
      ring1
  rightUnitor_naturality f := by
    obtain ⟨h, a⟩ := f
    apply Prod.ext
    · rfl
    · change a + 0 = 0 + a
      ring1
  pentagon W X Y Z := by
    apply Prod.ext
    · rfl
    · change ((0 : ℤ) + 0) + 0 = (0 : ℤ) + 0
      ring1
  triangle X Y := by
    apply Prod.ext
    · rfl
    · change (0 : ℤ) + 0 = (0 : ℤ)
      ring1

/-- Left whiskering preserves the label. -/
@[simp]
theorem whiskerLeft_snd (X : Bichar) {Y₁ Y₂ : Bichar} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).2 = f.2 :=
  rfl

/-- Right whiskering preserves the label. -/
@[simp]
theorem whiskerRight_snd {X₁ X₂ : Bichar} (f : X₁ ⟶ X₂) (Y : Bichar) :
    (f ▷ Y).2 = f.2 :=
  rfl

@[simp]
private theorem associator_hom_snd (X Y Z : Bichar) : (α_ X Y Z).hom.2 = (0 : ℤ) :=
  rfl

@[simp]
private theorem associator_inv_snd (X Y Z : Bichar) : (α_ X Y Z).inv.2 = (0 : ℤ) :=
  rfl

@[simp]
private theorem leftUnitor_hom_snd (X : Bichar) : (λ_ X).hom.2 = (0 : ℤ) :=
  rfl

@[simp]
private theorem rightUnitor_hom_snd (X : Bichar) : (ρ_ X).hom.2 = (0 : ℤ) :=
  rfl

/-- Braiding with label `X.val * Y.val`; inverse carries the negated label. -/
instance : BraidedCategory Bichar where
  braiding X Y :=
    { hom := (PLift.up (add_comm X.val Y.val), X.val * Y.val)
      inv := (PLift.up (add_comm Y.val X.val), -(X.val * Y.val))
      hom_inv_id := by
        apply Prod.ext
        · rfl
        · change X.val * Y.val + -(X.val * Y.val) = (0 : ℤ)
          ring1
      inv_hom_id := by
        apply Prod.ext
        · rfl
        · change -(X.val * Y.val) + X.val * Y.val = (0 : ℤ)
          ring1 }
  braiding_naturality_right (X : Bichar) {Y Z : Bichar} (f : Y ⟶ Z) := by
    obtain ⟨h, b⟩ := f
    apply Prod.ext
    · rfl
    · change b + X.val * Z.val = X.val * Y.val + b
      rw [h.down]
      ring1
  braiding_naturality_left {X Y : Bichar} (f : X ⟶ Y) (Z : Bichar) := by
    obtain ⟨h, a⟩ := f
    apply Prod.ext
    · rfl
    · change a + Y.val * Z.val = X.val * Z.val + a
      rw [h.down]
      ring1
  hexagon_forward X Y Z := by
    apply Prod.ext
    · rfl
    · have hYZ : (Y ⊗ Z).val = Y.val + Z.val := rfl
      simp only [comp_snd, associator_hom_snd, add_zero, zero_add,
        whiskerRight_snd, whiskerLeft_snd] at *
      rw [hYZ] at *
      ring1
  hexagon_reverse X Y Z := by
    apply Prod.ext
    · rfl
    · have hXY : (X ⊗ Y).val = X.val + Y.val := rfl
      simp only [comp_snd, associator_inv_snd, add_zero, zero_add,
        whiskerLeft_snd, whiskerRight_snd] at *
      rw [hXY] at *
      ring1

/-- Braiding label is the product of the underlying integers. -/
@[simp]
theorem label_braiding (X Y : Bichar) :
    label (β_ X Y).hom = X.val * Y.val :=
  rfl

/-- Inverse braiding label is the negated product. -/
@[simp]
theorem label_braiding_inv (X Y : Bichar) :
    label (β_ X Y).inv = -(X.val * Y.val) :=
  rfl

/-- Objects `0` and `1` are distinct. -/
theorem obj_nontrivial : Nontrivial Bichar :=
  ⟨Bichar.mk 0, Bichar.mk 1, by
    intro h
    have h2 : (0 : ℤ) = 1 := congrArg Bichar.val h
    have hne : (0 : ℤ) ≠ 1 := by decide
    exact hne h2⟩

/-- Endomorphisms of `Bichar.mk 1` are nontrivial, witnessed by labels `0` and `1`. -/
theorem hom_nontrivial :
    Nontrivial ((Bichar.mk 1) ⟶ (Bichar.mk 1)) :=
  ⟨(PLift.up rfl, 0), (PLift.up rfl, 1), by
    intro h
    have hcongr := congrArg label h
    change (0 : ℤ) = 1 at hcongr
    have hne : (0 : ℤ) ≠ 1 := by decide
    exact hne hcongr⟩

/-- Endomorphisms of `Bichar.mk 1` do not collapse. -/
theorem hom_not_subsingleton :
    ¬ Subsingleton ((Bichar.mk 1) ⟶ (Bichar.mk 1)) := by
  intro hs
  have h : ((PLift.up rfl, 0) : (Bichar.mk 1) ⟶ (Bichar.mk 1)) =
      (PLift.up rfl, 1) :=
    Subsingleton.elim _ _
  have hcongr := congrArg label h
  change (0 : ℤ) = 1 at hcongr
  have hne : (0 : ℤ) ≠ 1 := by decide
  exact hne hcongr

/-- Explicit double braiding at `1, 1` is not the identity: labels `2 ≠ 0`. -/
theorem doubleBraiding_one_one_ne_id :
    (β_ (Bichar.mk 1) (Bichar.mk 1)).hom ≫
      (β_ (Bichar.mk 1) (Bichar.mk 1)).hom ≠
      𝟙 (Bichar.mk 1 ⊗ Bichar.mk 1) := by
  intro h
  have hcongr := congrArg label h
  simp only [label_comp, label_braiding, label_id] at hcongr
  have hlab : (1 : ℤ) * 1 + 1 * 1 = 0 := hcongr
  have hne : (1 : ℤ) * 1 + 1 * 1 ≠ 0 := by decide
  exact hne hlab

end NonsymmetricBraidedWitness
end CategoryTheory

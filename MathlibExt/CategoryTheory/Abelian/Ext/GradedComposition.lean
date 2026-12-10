/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Module

/-!
# Graded native Ext composition and endomorphism rings

Finite sums of native Ext classes compose by the existing bilinear Ext
product. The graded endomorphism ring follows ordinary endomorphism order.
The construction needs only native Ext-smallness, with the category,
morphism and Ext universes independent. Scalar compatibility uses a ring;
only the bundled bilinear map needs a commutative ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe w v u r

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z T : C}

/-- Finite sums of native Ext classes in nonnegative degrees. -/
abbrev Total (X Y : C) := ⨁ n : ℕ, Ext.{w} X Y n

/-- Inclusion of a homogeneous native Ext class. -/
abbrev «include» {n : ℕ} (x : Ext.{w} X Y n) : Total X Y := DirectSum.of (Ext.{w} X Y) n x

/-- Total composition, obtained directly from native Ext.bilinearComp. -/
def totalCompHom : Total X Y →+ (Total Y Z →+ Total X Z) :=
  DirectSum.toAddMonoid fun a =>
    { toFun x := DirectSum.toAddMonoid fun b =>
        (DirectSum.of (Ext.{w} X Z) (a + b)).comp (bilinearComp X Y Z a b (a + b) rfl x)
      map_zero' := by
        apply DirectSum.addHom_ext
        intro b y
        simp only [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, Ext.zero_comp,
          map_zero, AddMonoidHom.zero_apply]
      map_add' x x' := by
        apply DirectSum.addHom_ext
        intro b y
        simp only [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, Ext.add_comp,
          map_add, AddMonoidHom.add_apply] }

/-- Source-first composition of finite sums of native Ext classes. -/
def totalComp (x : Total X Y) (y : Total Y Z) : Total X Z := totalCompHom x y

@[simp]
theorem totalComp_include {a b : ℕ} (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b) :
    totalComp («include» x) («include» y) = «include» (x.comp y rfl) := by
  simpa only [totalComp, totalCompHom, «include», DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply] using congrArg (DirectSum.of (Ext.{w} X Z) (a + b))
      (show bilinearComp X Y Z a b (a + b) rfl x y = x.comp y rfl from rfl)

@[simp]
theorem totalComp_zero (x : Total X Y) : totalComp x (0 : Total Y Z) = 0 :=
  map_zero (totalCompHom x)

@[simp]
theorem zero_totalComp (y : Total Y Z) : totalComp (0 : Total X Y) y = 0 := by
  exact congrArg (fun f : Total Y Z →+ Total X Z => f y) (map_zero totalCompHom)

theorem totalComp_add (x : Total X Y) (y z : Total Y Z) :
    totalComp x (y + z) = totalComp x y + totalComp x z := map_add (totalCompHom x) y z

theorem add_totalComp (x y : Total X Y) (z : Total Y Z) :
    totalComp (x + y) z = totalComp x z + totalComp y z := by
  exact congrArg (fun f : Total Y Z →+ Total X Z => f z) (map_add totalCompHom x y)

@[simp]
theorem neg_totalComp (x : Total X Y) (y : Total Y Z) :
    totalComp (-x) y = -totalComp x y := by
  exact congrArg (fun f : Total Y Z →+ Total X Z => f y) (map_neg totalCompHom x)

@[simp]
theorem totalComp_neg (x : Total X Y) (y : Total Y Z) :
    totalComp x (-y) = -totalComp x y := map_neg (totalCompHom x) y

theorem totalComp_assoc (x : Total X Y) (y : Total Y Z) (z : Total Z T) :
    totalComp (totalComp x y) z = totalComp x (totalComp y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_totalComp]
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [totalComp_zero, zero_totalComp]
    | of b y =>
      induction z using DirectSum.induction_on with
      | zero => simp only [totalComp_zero]
      | of c z =>
        simp only [totalComp_include]
        have h := comp_assoc x y z rfl rfl (rfl : a + b + c = a + b + c)
        simpa only [add_assoc] using congrArg (DirectSum.of (Ext.{w} X T) (a + b + c)) h
      | add z z' hz hz' => simp only [totalComp_add, hz, hz']
    | add y y' hy hy' => simp only [totalComp_add, add_totalComp, hy, hy']
  | add x x' hx hx' => simp only [add_totalComp, hx, hx']

/-- An actual object morphism in the grade-zero part of total Ext. -/
def totalOfHom (f : X ⟶ Y) : Total X Y := «include» (mk₀ f)

/-- The inclusion of actual grade-zero maps is additive. -/
def totalOfHomAddHom : (X ⟶ Y) →+ Total X Y where
  toFun := totalOfHom
  map_zero' := by rw [totalOfHom, mk₀_zero]; exact map_zero _
  map_add' f g := by rw [totalOfHom, mk₀_add, map_add]; rfl

@[simp]
theorem totalOfHom_zero : totalOfHom (0 : X ⟶ Y) = 0 := map_zero totalOfHomAddHom

theorem totalOfHom_add (f g : X ⟶ Y) :
    totalOfHom (f + g) = totalOfHom f + totalOfHom g := map_add totalOfHomAddHom f g

@[simp]
theorem totalOfHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalComp (totalOfHom f) (totalOfHom g) = totalOfHom (f ≫ g) := by
  simp only [totalOfHom, totalComp_include, mk₀_comp_mk₀]

@[simp]
theorem totalComp_id (x : Total X Y) : totalComp x (totalOfHom (𝟙 Y)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_totalComp]
  | of a x => simp only [totalOfHom, totalComp_include, add_zero, comp_mk₀_id]
  | add x y hx hy => simp only [add_totalComp, hx, hy]

@[simp]
theorem id_totalComp (x : Total X Y) : totalComp (totalOfHom (𝟙 X)) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [totalComp_zero]
  | of a x => simp only [totalOfHom, totalComp_include, zero_add, mk₀_id_comp]
  | add x y hx hy => simp only [totalComp_add, hx, hy]

/-- Native heterogeneous ring data for all self-Ext degrees. -/
instance gradedRing (X : C) : DirectSum.GRing (Ext.{w} X X) where
  one := mk₀ (𝟙 X)
  mul x y := y.comp x (by omega)
  mul_zero _ := by simp only [Ext.zero_comp]
  zero_mul _ := by simp only [Ext.comp_zero]
  mul_add _ _ _ := by simp only [Ext.add_comp]
  add_mul _ _ _ := by simp only [Ext.comp_add]
  one_mul := by
    rintro ⟨a, x⟩
    change GradedMonoid.mk (0 + a) (x.comp (mk₀ (𝟙 X)) _) = GradedMonoid.mk a x
    simpa only [zero_add] using congrArg (GradedMonoid.mk (A := Ext.{w} X X) a)
      (comp_mk₀_id x)
  mul_one := by
    rintro ⟨a, x⟩
    change GradedMonoid.mk (a + 0) ((mk₀ (𝟙 X)).comp x _) = GradedMonoid.mk a x
    simpa only [add_zero] using congrArg (GradedMonoid.mk (A := Ext.{w} X X) a)
      (mk₀_id_comp x)
  mul_assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    change GradedMonoid.mk ((a + b) + c) (z.comp (y.comp x _) _) =
      GradedMonoid.mk (a + (b + c)) ((z.comp y _).comp x _)
    have h := comp_assoc z y x (show c + b = b + c by omega)
      (show b + a = a + b by omega) (show c + b + a = (a + b) + c by omega)
    simpa only [add_assoc] using congrArg (GradedMonoid.mk (A := Ext.{w} X X) ((a + b) + c))
      h.symm
  natCast n := n • mk₀ (𝟙 X)
  natCast_zero := by simp
  natCast_succ n := by simp only [add_nsmul, one_nsmul]
  intCast n := n • mk₀ (𝟙 X)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp

/-- The ordinary endomorphism ring of finite sums of self-Ext classes. -/
abbrev GradedEnd (X : C) := Total X X

@[simp]
theorem gradedEnd_one (X : C) : (1 : GradedEnd X) = totalOfHom (𝟙 X) := rfl

theorem include_mul_include {a b : ℕ} (x : Ext.{w} X X a) (y : Ext.{w} X X b) :
    («include» x : GradedEnd X) * «include» y = «include» (y.comp x (by omega)) :=
  DirectSum.of_mul_of x y

theorem gradedEnd_mul (x y : GradedEnd X) : x * y = totalComp y x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_mul, totalComp_zero]
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero, zero_totalComp]
    | of b y => rw [include_mul_include, totalComp_include]; simp only [add_comm]
    | add y z hy hz => simp only [mul_add, add_totalComp, hy, hz]
  | add x z hx hz => simp only [add_mul, totalComp_add, hx, hz]

/-- The native object endomorphism ring embeds in grade zero. -/
def totalOfEnd (X : C) : End X →+* GradedEnd X where
  toFun f := totalOfHom f.asHom
  map_zero' := by change totalOfHom (0 : X ⟶ X) = 0; exact totalOfHom_zero
  map_one' := rfl
  map_add' f g := by change totalOfHom (f.asHom + g.asHom) = _; exact totalOfHom_add _ _
  map_mul' f g := by rw [gradedEnd_mul, totalOfHom_comp]; rfl

@[simp]
theorem include_eq_zero_iff {a : ℕ} (x : Ext.{w} X Y a) : («include» x : Total X Y) = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply DirectSum.of_injective (Ext.{w} X Y) a
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem smul_totalComp (r : R) (x : Total X Y) (y : Total Y Z) :
    totalComp (r • x) y = r • totalComp x y := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, zero_totalComp]
  | of a x =>
    rw [← DirectSum.of_smul]
    induction y using DirectSum.induction_on with
    | zero => simp only [totalComp_zero, smul_zero]
    | of b y => simp only [totalComp_include, smul_comp, DirectSum.of_smul]
    | add y z hy hz => simp only [totalComp_add, hy, hz, smul_add]
  | add x z hx hz => simp only [smul_add, add_totalComp, hx, hz]

theorem totalComp_smul (x : Total X Y) (r : R) (y : Total Y Z) :
    totalComp x (r • y) = r • totalComp x y := by
  induction y using DirectSum.induction_on with
  | zero => simp only [smul_zero, totalComp_zero]
  | of b y =>
    rw [← DirectSum.of_smul]
    induction x using DirectSum.induction_on with
    | zero => simp only [zero_totalComp, smul_zero]
    | of a x => simp only [totalComp_include, comp_smul, DirectSum.of_smul]
    | add x z hx hz => simp only [add_totalComp, hx, hz, smul_add]
  | add y z hy hz => simp only [smul_add, totalComp_add, hy, hz]

end Scalar

section Bilinear

variable (R : Type r) [CommRing R] [Linear R C]

/-- Bundled scalar-bilinear composition of finite sums of native Ext classes. -/
def totalBilinearComp : Total X Y →ₗ[R] Total Y Z →ₗ[R] Total X Z where
  toFun x :=
    { toFun := totalComp x
      map_add' := totalComp_add x
      map_smul' r y := totalComp_smul x r y }
  map_add' x y := by ext z; exact add_totalComp x y z
  map_smul' r x := by ext y; exact smul_totalComp r x y

@[simp]
theorem totalBilinearComp_apply (x : Total X Y) (y : Total Y Z) :
    totalBilinearComp R x y = totalComp x y := rfl

end Bilinear
end CategoryTheory.Abelian.Ext

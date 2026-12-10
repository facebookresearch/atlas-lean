/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.Grp.AlternatingDoublingDifference
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneConnectingLifts
public import MathlibExt.Algebra.Category.Grp.AddCommGrpProduct
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A nonzero order-three native sequential Snake connecting class

The exact row is `(ℤ,×2) → (ℤ,id) → (ZMod(2ⁿ⁺¹),reduction)`. The compatible
right element is the residue of the alternating binary partial sum.
Its native Snake image is the actual alternating class in the doubling
difference cokernel. Nonvanishing uses integer divisibility bounds;
three-torsion uses the explicit alternating integer difference preimage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open IntAlternatingDoubling

namespace MathlibExtTest.SequentialSnakeAlternatingOrderThree

abbrev Z : AddCommGrpCat := AddCommGrpCat.of ℤ

def elementHom (X : AddCommGrpCat.{0}) (x : X) : Z ⟶ X := AddCommGrpCat.ofHom
  { toFun := fun k => k • x
    map_zero' := zero_zsmul x
    map_add' := fun k l => add_zsmul x k l }

def tupleProduct (T : ℕᵒᵖ ⥤ AddCommGrpCat.{0})
    (x : ∀ n : ℕ, T.obj (Opposite.op n)) : sequentialProduct T :=
  (AddCommGrpCat.piIsoPi (fun n : ℕ => T.obj (Opposite.op n))).inv x

theorem tupleProduct_π (T : ℕᵒᵖ ⥤ AddCommGrpCat.{0})
    (x : ∀ n : ℕ, T.obj (Opposite.op n)) (n : ℕ) :
    (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) (tupleProduct T x) = x n :=
  AddCommGrpCat.piIsoPi_inv_apply _ x n

theorem product_ext (T : ℕᵒᵖ ⥤ AddCommGrpCat.{0})
    {x y : sequentialProduct T}
    (h : ∀ n : ℕ, (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) x =
      (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) y) : x = y := by
  let f := fun n : ℕ => T.obj (Opposite.op n)
  apply AddCommGrpCat.injective_of_mono (AddCommGrpCat.piIsoPi f).hom
  funext n
  have hx := ConcreteCategory.congr_hom (AddCommGrpCat.piIsoPi_hom_comp_eval f n) x
  have hy := ConcreteCategory.congr_hom (AddCommGrpCat.piIsoPi_hom_comp_eval f n) y
  simp only [CategoryTheory.comp_apply, AddCommGrpCat.hom_ofHom,
    Pi.evalAddMonoidHom_apply] at hx hy
  exact hx.trans ((h n).trans hy.symm)

theorem productMap_π {T U : ℕᵒᵖ ⥤ AddCommGrpCat.{0}}
    (α : T ⟶ U) (x : sequentialProduct T) (n : ℕ) :
    (Pi.π (fun n : ℕ => U.obj (Opposite.op n)) n) (sequentialProductMap α x) =
      α.app (Opposite.op n) ((Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) x) := by
  simpa using ConcreteCategory.congr_hom (sequentialProductMap_π α n) x

theorem difference_π (T : ℕᵒᵖ ⥤ AddCommGrpCat.{0}) (x : sequentialProduct T) (n : ℕ) :
    (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) (sequentialDifference T x) =
      (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) x -
        T.map (homOfLE (Nat.le_succ n)).op
          ((Pi.π (fun n : ℕ => T.obj (Opposite.op n)) (n + 1)) x) := by
  simpa using ConcreteCategory.congr_hom (sequentialDifference_π T n) x

def timesTwo : Z ⟶ Z := AddCommGrpCat.ofHom
  { toFun := fun x => 2 * x
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add] }
def A : ℕᵒᵖ ⥤ AddCommGrpCat :=
  Functor.ofOpSequence (X := fun _ : ℕ => Z) (fun _ => timesTwo)
def B : ℕᵒᵖ ⥤ AddCommGrpCat := Functor.ofOpSequence (X := fun _ : ℕ => Z) (fun _ => 𝟙 Z)
def C : ℕᵒᵖ ⥤ AddCommGrpCat := Functor.ofOpSequence
  (X := fun n : ℕ => AddCommGrpCat.of (ZMod (2 ^ (n + 1))))
  (fun n => AddCommGrpCat.ofHom
    (ZMod.castHom (pow_dvd_pow (2 : ℕ) (by omega : n + 1 ≤ (n + 1) + 1))
      (ZMod (2 ^ (n + 1)))).toAddMonoidHom)

def inclusionAt (n : ℕ) : Z ⟶ Z := AddCommGrpCat.ofHom
  { toFun := fun x => (2 : ℤ) ^ (n + 1) * x
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add] }
def quotientAt (n : ℕ) : Z ⟶ AddCommGrpCat.of (ZMod (2 ^ (n + 1))) :=
  AddCommGrpCat.ofHom (Int.castAddHom _)

theorem modulus_intCast_zero (n : ℕ) :
    (((2 : ℤ) ^ (n + 1) : ℤ) : ZMod (2 ^ (n + 1))) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
  simpa using (dvd_refl (((2 : ℕ) ^ (n + 1) : ℕ) : ℤ))

theorem C_transition_intCast (n : ℕ) (x : ℤ) :
    C.map (homOfLE (Nat.le_succ n)).op (x : ZMod (2 ^ ((n + 1) + 1))) =
      (x : ZMod (2 ^ (n + 1))) := by
  rw [show C.map (homOfLE (Nat.le_succ n)).op =
    AddCommGrpCat.ofHom
      (ZMod.castHom (pow_dvd_pow (2 : ℕ) (by omega : n + 1 ≤ (n + 1) + 1))
        (ZMod (2 ^ (n + 1)))).toAddMonoidHom from
          Functor.ofOpSequence_map_homOfLE_succ _ n]
  exact map_intCast _ x

def inclusion : A ⟶ B := NatTrans.ofOpSequence inclusionAt (fun n => by
  rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
  ext x
  change (2 : ℤ) ^ (n + 1) * (2 * x) = (2 : ℤ) ^ ((n + 1) + 1) * x
  rw [pow_succ]
  ring)
def quotient : B ⟶ C := NatTrans.ofOpSequence quotientAt (fun n => by
  ext x
  change (B.map (homOfLE (Nat.le_succ n)).op x : ZMod (2 ^ (n + 1))) =
    C.map (homOfLE (Nat.le_succ n)).op (x : ZMod (2 ^ ((n + 1) + 1)))
  rw [Functor.ofOpSequence_map_homOfLE_succ, C_transition_intCast]
  rfl)
def row : ShortComplex (ℕᵒᵖ ⥤ AddCommGrpCat) := ShortComplex.mk inclusion quotient (by
  ext n x
  change (((2 : ℤ) ^ (n.unop + 1) * x : ℤ) : ZMod (2 ^ (n.unop + 1))) = 0
  rw [Int.cast_mul, modulus_intCast_zero, zero_mul])

theorem row_exact_at (n : ℕ) :
    (row.map ((evaluation (ℕᵒᵖ) AddCommGrpCat).obj (Opposite.op n))).Exact := by
  apply (ShortComplex.ab_exact_iff _).2
  intro x hx
  change (x : ZMod (2 ^ (n + 1))) = 0 at hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x (2 ^ (n + 1))).1 hx
  refine ⟨y, ?_⟩
  change (2 : ℤ) ^ (n + 1) * y = x
  simpa using hy.symm

theorem row_shortExact : row.ShortExact := by
  have he : row.Exact := by
    apply (row.exact_iff_isZero_homology).2
    apply Functor.isZero
    intro n
    have hz := (ShortComplex.exact_iff_isZero_homology _).1 (row_exact_at n.unop)
    exact hz.of_iso (row.mapHomologyIso
      ((evaluation (ℕᵒᵖ) AddCommGrpCat).obj n))
  letI (n : ℕᵒᵖ) : Mono (row.f.app n) :=
    ConcreteCategory.mono_of_injective _ (by
      intro x y h
      change (2 : ℤ) ^ (n.unop + 1) * x = (2 : ℤ) ^ (n.unop + 1) * y at h
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) h)
  letI (n : ℕᵒᵖ) : Epi (row.g.app n) :=
    ConcreteCategory.epi_of_surjective _ (ZMod.intCast_surjective)
  exact ShortComplex.ShortExact.mk' he
    (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)

def alternatingClass : sequentialLimOne A :=
  sequentialLimOneπ A (tupleProduct A (fun n => v n))

theorem alternatingClass_ne_zero : alternatingClass ≠ 0 := by
  intro hc
  change sequentialLimOneπ A (tupleProduct A (fun n => v n)) = 0 at hc
  obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).1
    (sequentialDifference_limOne_exact A) (tupleProduct A (fun n => v n)) hc
  apply no_difference_preimage
  refine ⟨fun n => (Pi.π (fun n : ℕ => A.obj (Opposite.op n)) n) x, fun n => ?_⟩
  have h := congrArg (fun y => (Pi.π (fun n : ℕ => A.obj (Opposite.op n)) n) y) hx
  simp only [difference_π, tupleProduct_π] at h
  simpa [A, timesTwo, Functor.ofOpSequence_map_homOfLE_succ] using h

theorem alternatingClass_three_nsmul : 3 • alternatingClass = 0 := by
  have hz : sequentialDifference A (tupleProduct A (fun n => z n)) =
      3 • tupleProduct A (fun n => v n) := by
    apply product_ext A
    intro n
    simp only [difference_π, map_nsmul, tupleProduct_π]
    simpa [A, timesTwo, Functor.ofOpSequence_map_homOfLE_succ, nsmul_eq_mul]
      using z_difference n
  have h := ConcreteCategory.congr_hom (sequentialDifference_comp_limOneπ A)
    (tupleProduct A (fun n => z n))
  simpa [hz, alternatingClass] using h

theorem alternatingClass_addOrderOf : addOrderOf alternatingClass = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact addOrderOf_eq_prime alternatingClass_three_nsmul alternatingClass_ne_zero

theorem shiftedClass_eq :
    sequentialLimOneπ A (tupleProduct A (fun n => w n)) = alternatingClass := by
  have hdiff : tupleProduct A (fun n => w n) - tupleProduct A (fun n => v n) =
      sequentialDifference A (tupleProduct A (fun _ => 1)) := by
    apply product_ext A
    intro n
    simp only [map_sub, difference_π, tupleProduct_π]
    simpa [A, timesTwo, Functor.ofOpSequence_map_homOfLE_succ] using w_sub_v n
  apply sub_eq_zero.mp
  change sequentialLimOneπ A (tupleProduct A (fun n => w n)) -
    sequentialLimOneπ A (tupleProduct A (fun n => v n)) = 0
  rw [← map_sub, hdiff]
  simpa using ConcreteCategory.congr_hom (sequentialDifference_comp_limOneπ A)
    (tupleProduct A (fun _ => 1))

def ξConcrete : sequentialProduct C :=
  tupleProduct C (fun n => (partial n : ZMod (2 ^ (n + 1))))

theorem ξConcrete_difference : sequentialDifference C ξConcrete = 0 := by
  apply product_ext C
  intro n
  simp only [difference_π, ξConcrete, tupleProduct_π, map_zero]
  rw [C_transition_intCast, partial_succ, Int.cast_add, Int.cast_mul,
    modulus_intCast_zero, zero_mul, add_zero, sub_self]

def ξHom : Z ⟶ limit C :=
  kernel.lift (sequentialDifference C) (elementHom _ ξConcrete) (by
    ext k
    simp [elementHom, ξConcrete_difference]) ≫ (sequentialLimitKernelIso C).inv

def ξ : limit C := ξHom (1 : ℤ)
def b : sequentialProduct B := tupleProduct B (fun n => partial n)
def a : sequentialProduct A := tupleProduct A (fun n => w n)

theorem ξ_toProduct : sequentialLimitToProduct C ξ = ξConcrete := by
  have h : ξHom ≫ sequentialLimitToProduct C = elementHom _ ξConcrete := by
    rw [ξHom, Category.assoc, sequentialLimitKernelIso_inv_comp_toProduct, kernel.lift_ι]
  simpa [ξ, elementHom] using ConcreteCategory.congr_hom h (1 : ℤ)

theorem product_quotient_lift :
    sequentialProductMap quotient b = sequentialLimitToProduct C ξ := by
  apply product_ext C
  intro n
  simp only [productMap_π, b, tupleProduct_π, ξ_toProduct, ξConcrete]
  rfl

theorem product_difference_lift :
    sequentialProductMap inclusion a = sequentialDifference B b := by
  apply product_ext B
  intro n
  simp only [productMap_π, a, tupleProduct_π, difference_π, b]
  simpa [inclusion, inclusionAt, B,
    Functor.ofOpSequence_map_homOfLE_succ] using (partial_difference n).symm

theorem native_connecting_class :
    sequentialLimOneConnecting row row_shortExact ξ = alternatingClass := by
  letI : Epi row.g := row_shortExact.epi_g
  have hPg := epi_sequentialProductMap_of_countableAB4Star row.g
  have hb : elementHom _ b ≫ sequentialProductMap row.g =
      elementHom _ ξ ≫ sequentialLimitToProduct row.X₃ := by
    ext k
    simpa [elementHom, map_zsmul] using congrArg (fun x => k • x) product_quotient_lift
  have ha : elementHom _ a ≫ sequentialProductMap row.f =
      elementHom _ b ≫ sequentialDifference row.X₂ := by
    ext k
    simpa [elementHom, map_zsmul] using congrArg (fun x => k • x) product_difference_lift
  have h := sequentialLimOneConnectingOfProductEpi_comp_eq_of_lifts
    row row_shortExact hPg (elementHom _ ξ) (elementHom _ b) (elementHom _ a) hb ha
  have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
  have hv : sequentialLimOneConnecting row row_shortExact ξ = sequentialLimOneπ A a := by
    simpa [sequentialLimOneConnecting, elementHom] using h1
  rw [hv]
  simpa only [a] using shiftedClass_eq

theorem native_connecting_nonzero_order_three :
    sequentialLimOneConnecting row row_shortExact ξ ≠ 0 ∧
      addOrderOf (sequentialLimOneConnecting row row_shortExact ξ) = 3 := by
  rw [native_connecting_class]
  exact ⟨alternatingClass_ne_zero, alternatingClass_addOrderOf⟩

end MathlibExtTest.SequentialSnakeAlternatingOrderThree

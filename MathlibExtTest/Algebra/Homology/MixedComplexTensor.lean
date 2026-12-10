/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.TensorCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Nonzero finite-ring clients of native mixed tensor products

The odd-source sign is read through independent tensor-coordinate maps
over `ZMod 4`. An unsigned operator has nonzero square. The same native
tensor construction receives the nonflat `ZMod 2` coefficient over
`ZMod 4`, with an injective source map whose tensor map kills a decoded
nonzero class. No expected operator or residue is a hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open scoped TensorProduct

namespace MixedComplexTensorTests

abbrev R := ZMod 4
abbrev A := ModuleCat.of R R

/-- A constant native chain complex with zero differential. -/
def zeroChain {S : Type*} [Ring S] (V : ModuleCat S) : ChainComplex (ModuleCat S) ℕ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

@[simp] theorem zeroChain_X {S : Type*} [Ring S] (V : ModuleCat S) (n : ℕ) :
    (zeroChain V).X n = V := rfl

@[simp] theorem zeroChain_d {S : Type*} [Ring S] (V : ModuleCat S) (i j : ℕ) :
    (zeroChain V).d i j = 0 := rfl

/-- A genuine periodic mixed complex: B is identity in even degrees and
zero in odd degrees. Its two consecutive B operators always compose to zero. -/
def periodic (V : ModuleCat R) : MixedComplex (ModuleCat R) where
  underlying := zeroChain V
  B n := if n % 2 = 0 then 𝟙 V else 0
  B_sq n := by
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']
  B_b_zero := by simp
  anticomm n := by simp

abbrev M := periodic A
abbrev T := MixedComplex.tensorObj M M

@[simp] theorem periodic_B_zero (V : ModuleCat R) : (periodic V).B 0 = 𝟙 V := by simp [periodic]

@[simp] theorem periodic_B_one (V : ModuleCat R) : (periodic V).B 1 = 0 := by simp [periodic]

/-- A coefficient reader defined independently on the native coproduct
summands, using the ordinary tensor left-unit map. -/
def reader (p q n : ℕ) : T.underlying.X n ⟶ A :=
  HomologicalComplex.mapBifunctorDesc (fun i j _ =>
    if i = p ∧ j = q then ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap else 0)

/-- The original pure tensor in a native degree summand. -/
def element (p q n : ℕ) (h : p + q = n) (a b : R) : T.underlying.X n :=
  (HomologicalComplex.ιTensorObj M.underlying M.underlying p q n h) (a ⊗ₜ[R] b)

@[reassoc]
theorem ι_reader (p q i j n : ℕ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj M.underlying M.underlying i j n h ≫ reader p q n =
      if i = p ∧ j = q then ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap else 0 :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

@[simp] theorem reader_element (p q i j n : ℕ) (h : i + j = n) (a b : R) :
    reader p q n (element i j n h a b) = if i = p ∧ j = q then a * b else 0 := by
  have hi := congrArg (fun f => f (a ⊗ₜ[R] b)) (ι_reader p q i j n h)
  simpa [element, ModuleCat.comp_apply] using hi

/-- The left coordinate of the actual B image is one. -/
theorem read_B_zero_left : reader 1 0 1 (T.B 0 (element 0 0 0 rfl 1 1)) = 1 := by
  have h := MixedComplex.tensorObj_B_ι_assoc M M 0 0 0 rfl (reader 1 0 1)
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  simpa [element, ι_reader, ModuleCat.comp_apply, MixedComplex.tensorSign,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] using hx

/-- The right coordinate is independently one, so B0 is genuinely nonzero. -/
theorem read_B_zero_right : reader 0 1 1 (T.B 0 (element 0 0 0 rfl 1 1)) = 1 := by
  have h := MixedComplex.tensorObj_B_ι_assoc M M 0 0 0 rfl (reader 0 1 1)
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  simpa [element, ι_reader, ModuleCat.comp_apply, MixedComplex.tensorSign,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] using hx

/-- At positive source degree `(1,0)`, the second-factor operator is
negative. Over ZMod4 its independent reader is 3, rather than 1. -/
theorem read_B_one_odd : reader 1 1 2 (T.B 1 (element 1 0 1 rfl 1 1)) = 3 := by
  have h := MixedComplex.tensorObj_B_ι_assoc M M 1 0 1 rfl (reader 1 1 2)
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  norm_num [element, ι_reader, ModuleCat.comp_apply, MixedComplex.tensorSign,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] at hx ⊢
  exact hx

/-- The other degree-one summand has positive first-factor contribution. -/
theorem read_B_one_even : reader 1 1 2 (T.B 1 (element 0 1 1 (by decide) 1 1)) = 1 := by
  have h := MixedComplex.tensorObj_B_ι_assoc M M 0 1 1 (by decide) (reader 1 1 2)
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  simpa [element, ι_reader, ModuleCat.comp_apply, MixedComplex.tensorSign,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] using hx

theorem tensor_B_zero_ne_zero : T.B 0 ≠ 0 := by
  intro h
  have hx := read_B_zero_left
  rw [h] at hx
  norm_num at hx

/-- A deliberately unsigned comparison operator on the same native degree
objects. It is not packaged as a mixed complex. -/
def unsignedB (n : ℕ) : T.underlying.X n ⟶ T.underlying.X (n + 1) :=
  HomologicalComplex.mapBifunctorDesc (fun p q h =>
    (M.B p ▷ M.underlying.X q) ≫
        HomologicalComplex.ιTensorObj M.underlying M.underlying (p + 1) q (n + 1)
          (by have hpq : p + q = n := h; omega) +
      (M.underlying.X p ◁ M.B q) ≫
        HomologicalComplex.ιTensorObj M.underlying M.underlying p (q + 1) (n + 1)
          (by have hpq : p + q = n := h; omega))

@[reassoc] theorem ι_unsignedB (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj M.underlying M.underlying p q n h ≫ unsignedB n =
      (M.B p ▷ M.underlying.X q) ≫
          HomologicalComplex.ιTensorObj M.underlying M.underlying (p + 1) q (n + 1) (by omega) +
        (M.underlying.X p ◁ M.B q) ≫
          HomologicalComplex.ιTensorObj M.underlying M.underlying p (q + 1) (n + 1) (by omega) :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

/-- The unsigned operator has nonzero square on an actual source class. -/
theorem read_unsigned_square :
    reader 1 1 2 (unsignedB 1 (unsignedB 0 (element 0 0 0 rfl 1 1))) = 2 := by
  have h : HomologicalComplex.ιTensorObj M.underlying M.underlying 0 0 0 rfl ≫
      unsignedB 0 ≫ unsignedB 1 ≫ reader 1 1 2 =
        (2 : ℤ) • ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap := by
    rw [ι_unsignedB_assoc]
    simp [ι_unsignedB, ι_unsignedB_assoc, ι_reader, ι_reader_assoc, periodic,
      zeroChain, add_comp, comp_add, Category.assoc]
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  simpa [element, ModuleCat.comp_apply] using hx

theorem unsigned_square_ne_zero : unsignedB 0 ≫ unsignedB 1 ≠ 0 := by
  intro h
  have hx := read_unsigned_square
  have hv : unsignedB 1 (unsignedB 0 (element 0 0 0 rfl 1 1)) = 0 := by
    simpa [ModuleCat.comp_apply] using congrArg (fun f => f (element 0 0 0 rfl 1 1)) h
  rw [hv] at hx
  norm_num at hx

/-- The earned native mixed operator has zero square on that same source. -/
theorem read_actual_square :
    reader 1 1 2 (T.B 1 (T.B 0 (element 0 0 0 rfl 1 1))) = 0 := by
  have h := T.B_comp_B 0
  have hx := congrArg (fun f => f (element 0 0 0 rfl 1 1)) h
  simpa [ModuleCat.comp_apply] using congrArg (fun x => reader 1 1 2 x) hx

/-- Multiplication by a ring coefficient, as an original native chain map. -/
def scaleMap (a : R) : M ⟶ M where
  underlying :=
    { f _ := a • 𝟙 A
      comm' i j hij := by simp [zeroChain] }
  comm_B' n := by by_cases h : n % 2 = 0 <;> simp [periodic, h]

/-- A nonunit map remains nonzero on the actual tensor B image. -/
theorem read_tensor_nonunit_B :
    reader 1 0 1 ((MixedComplex.tensorHom (scaleMap 2) (𝟙 M)).underlying.f 1
      (T.B 0 (element 0 0 0 rfl 1 1))) = 2 := by
  have hb := (MixedComplex.tensorHom (scaleMap 2) (𝟙 M)).comm_B 0
  have hx := congrArg (fun f => f (element 0 0 0 rfl 1 1)) hb
  rw [← hx]
  have ht := MixedComplex.tensorHom_ι (scaleMap 2) (𝟙 M) 0 0 0 rfl
  have hv := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) ht
  simp [element, scaleMap, ModuleCat.comp_apply] at hv
  rw [hv]
  have h := MixedComplex.tensorObj_B_ι_assoc M M 0 0 0 rfl (reader 1 0 1)
  have hx' := congrArg (fun f => f ((2 : R) ⊗ₜ[R] (1 : R))) h
  norm_num [element, ι_reader, ModuleCat.comp_apply, MixedComplex.tensorSign] at hx' ⊢
  exact hx'

example : reader 1 0 1 (T.B 0 (element 0 0 0 rfl 1 1)) = 1 := read_B_zero_left
example : reader 0 1 1 (T.B 0 (element 0 0 0 rfl 1 1)) = 1 := read_B_zero_right
example : reader 1 1 2 (T.B 1 (element 1 0 1 rfl 1 1)) = 3 := read_B_one_odd
example : reader 1 1 2 (T.B 1 (element 0 1 1 (by decide) 1 1)) = 1 := read_B_one_even
example : (3 : R) ≠ 1 := by decide
example : T.B 0 ≠ 0 := tensor_B_zero_ne_zero
example : unsignedB 0 ≫ unsignedB 1 ≠ 0 := unsigned_square_ne_zero
example : reader 1 1 2 (T.B 1 (T.B 0 (element 0 0 0 rfl 1 1))) = 0 := read_actual_square

section NonzeroDifferential

theorem scalar_two_square : (2 : R) • 𝟙 A ≫ (2 : R) • 𝟙 A = 0 := by
  ext x
  change (2 : R) * (2 * x) = 0
  ring_nf
  norm_num

/-- This native chain complex has genuinely nonzero differential, whose
square vanishes over ZMod4. -/
def twoChain : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun _ : ℕ => A) (fun _ => (2 : R) • 𝟙 A)
    (fun _ => scalar_two_square)

/-- Both b and B are multiplication by two. Their actual composites, not
an assumed boundary-value certificate, earn the mixed laws. -/
def twoMixed : MixedComplex (ModuleCat R) where
  underlying := twoChain
  B _ := (2 : R) • 𝟙 A
  B_sq _ := scalar_two_square
  B_b_zero := by simpa only [twoChain, ChainComplex.of_d] using scalar_two_square
  anticomm n := by simp only [twoChain, ChainComplex.of_d, scalar_two_square, add_zero]

theorem twoMixed_d_nonzero : twoMixed.underlying.d 1 0 ≠ 0 := by
  intro h
  have hx := congrArg (fun f => f (1 : R)) h
  norm_num [twoMixed, twoChain, ChainComplex.of_d] at hx

theorem twoMixed_B_nonzero : twoMixed.B 0 ≠ 0 := by
  intro h
  have hx := congrArg (fun f => f (1 : R)) h
  norm_num [twoMixed] at hx

abbrev Ttwo := MixedComplex.tensorObj twoMixed M

def twoReader (n : ℕ) : Ttwo.underlying.X n ⟶ A :=
  HomologicalComplex.mapBifunctorDesc
    (fun _ _ _ => ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap)

/-- The native tensor differential retains the actual value two from the
positive-degree first-factor summand. -/
theorem read_two_tensor_d :
    twoReader 0 (Ttwo.underlying.d 1 0
      ((HomologicalComplex.ιTensorObj twoMixed.underlying M.underlying 1 0 1 rfl)
        ((1 : R) ⊗ₜ[R] (1 : R)))) = 2 := by
  have h : HomologicalComplex.ιTensorObj twoMixed.underlying M.underlying 1 0 1 rfl ≫
      Ttwo.underlying.d 1 0 ≫ twoReader 0 =
        ((2 : R) • 𝟙 A ▷ A) ≫ ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap := by
    rw [HomologicalComplex.mapBifunctor.d_eq, comp_add, add_comp,
      HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
    rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 0 rfl]
    simp [HomologicalComplex.mapBifunctor.d₂, zeroChain, twoMixed, twoChain,
      ChainComplex.of_d, twoReader, HomologicalComplex.ι_mapBifunctorDesc]
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  simpa [ModuleCat.comp_apply] using hx

example : twoMixed.underlying.d 1 0 ≠ 0 := twoMixed_d_nonzero
example : twoMixed.B 0 ≠ 0 := twoMixed_B_nonzero
example : Ttwo.B 1 ≫ Ttwo.underlying.d 2 1 + Ttwo.underlying.d 1 0 ≫ Ttwo.B 0 = 0 :=
  Ttwo.anticomm 0

end NonzeroDifferential

section NonflatCoefficient

/-- The actual quotient homomorphism ZMod4 → ZMod2. -/
def modFourToTwo : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

local instance : Algebra R (ZMod 2) := modFourToTwo.toAlgebra

abbrev Vtwo := ModuleCat.of R (ZMod 2)
abbrev Ktwo := MixedComplex.zeroB (zeroChain Vtwo)
abbrev Kfour := MixedComplex.zeroB (zeroChain A)

/-- The standard injective R-linear map ZMod2 → ZMod4 sends one to two. -/
def embedTwo : ZMod 2 →ₗ[R] R where
  toFun x := 2 * (x.val : R)
  map_add' x y := by
    fin_cases x <;> fin_cases y <;> norm_num
  map_smul' r x := by
    fin_cases r <;> fin_cases x <;> norm_num [Algebra.smul_def, modFourToTwo]

@[simp] theorem embedTwo_one : embedTwo 1 = 2 := by norm_num [embedTwo]

theorem embedTwo_injective : Function.Injective embedTwo := by
  intro x y h
  fin_cases x <;> fin_cases y <;> norm_num [embedTwo] at h ⊢

/-- The independent balanced multiplication reader on ZMod2 ⊗[ZMod4] ZMod2. -/
def multiplyTwo : ZMod 2 →ₗ[R] ZMod 2 →ₗ[R] ZMod 2 where
  toFun x :=
    { toFun y := x * y
      map_add' y z := mul_add x y z
      map_smul' r y := by simp [Algebra.smul_def, mul_assoc, mul_left_comm] }
  map_add' x y := by ext z; exact add_mul x y z
  map_smul' r x := by ext y; simp [Algebra.smul_def, mul_assoc]

def multiplyTwoTensor : ZMod 2 ⊗[R] ZMod 2 →ₗ[R] ZMod 2 :=
  TensorProduct.lift multiplyTwo

@[simp] theorem multiplyTwoTensor_tmul (x y : ZMod 2) :
    multiplyTwoTensor (x ⊗ₜ[R] y) = x * y := by simp [multiplyTwoTensor, multiplyTwo]

/-- The original injective coefficient map is a mixed map between the
zero-operator native complexes. -/
def embedTwoMixed : Ktwo ⟶ Kfour where
  underlying :=
    { f _ := ModuleCat.ofHom embedTwo
      comm' i j hij := by simp [zeroChain] }
  comm_B' n := by simp

abbrev TtwoTwo := MixedComplex.tensorObj Ktwo Ktwo
abbrev TfourTwo := MixedComplex.tensorObj Kfour Ktwo

def readerTwo (n : ℕ) : TtwoTwo.underlying.X n ⟶ Vtwo :=
  HomologicalComplex.mapBifunctorDesc (fun _ _ _ => ModuleCat.ofHom multiplyTwoTensor)

def nonflatClass : TtwoTwo.underlying.X 0 :=
  (HomologicalComplex.ιTensorObj Ktwo.underlying Ktwo.underlying 0 0 0 rfl)
    ((1 : ZMod 2) ⊗ₜ[R] (1 : ZMod 2))

/-- The decoder reads one on the actual source class. -/
theorem readerTwo_nonflatClass : readerTwo 0 nonflatClass = 1 := by
  have h := HomologicalComplex.ι_mapBifunctorDesc
    (fun _ _ _ => ModuleCat.ofHom multiplyTwoTensor) 0 0 rfl
  have hx := congrArg (fun f => f ((1 : ZMod 2) ⊗ₜ[R] (1 : ZMod 2))) h
  simpa [nonflatClass, readerTwo, ModuleCat.comp_apply] using hx

theorem nonflatClass_nonzero : nonflatClass ≠ 0 := by
  intro h
  have hx := readerTwo_nonflatClass
  rw [h] at hx
  norm_num at hx

/-- The coefficient tensor 2⊗1 vanishes by the actual balanced relation. -/
theorem two_tmul_one_zero : (2 : R) ⊗ₜ[R] (1 : ZMod 2) = 0 := by
  have htwo : (2 : R) • (1 : ZMod 2) = 0 := by
    change modFourToTwo 2 * 1 = 0
    norm_num [modFourToTwo]
  calc
    (2 : R) ⊗ₜ[R] (1 : ZMod 2) = ((2 : R) • (1 : R)) ⊗ₜ[R] (1 : ZMod 2) := by simp
    _ = (1 : R) ⊗ₜ[R] ((2 : R) • (1 : ZMod 2)) := TensorProduct.smul_tmul' _ _ _
    _ = 0 := by rw [htwo, TensorProduct.tmul_zero]

/-- Tensoring the injective coefficient map kills that independently
decoded nonzero class. This records the nonflat behavior without a flatness premise. -/
theorem tensor_embedTwo_kills_nonflatClass :
    (MixedComplex.tensorHom embedTwoMixed (𝟙 Ktwo)).underlying.f 0 nonflatClass = 0 := by
  have h := MixedComplex.tensorHom_ι embedTwoMixed (𝟙 Ktwo) 0 0 0 rfl
  have hx := congrArg (fun f => f ((1 : ZMod 2) ⊗ₜ[R] (1 : ZMod 2))) h
  simpa [nonflatClass, embedTwoMixed, ModuleCat.comp_apply, two_tmul_one_zero] using hx

theorem tensor_embedTwo_not_injective :
    ¬ Function.Injective ((MixedComplex.tensorHom embedTwoMixed (𝟙 Ktwo)).underlying.f 0) := by
  intro h
  apply nonflatClass_nonzero
  exact h (by simpa using tensor_embedTwo_kills_nonflatClass)

example : Function.Injective embedTwo := embedTwo_injective
example : readerTwo 0 nonflatClass = 1 := readerTwo_nonflatClass
example : nonflatClass ≠ 0 := nonflatClass_nonzero
example : (MixedComplex.tensorHom embedTwoMixed (𝟙 Ktwo)).underlying.f 0 nonflatClass = 0 :=
  tensor_embedTwo_kills_nonflatClass
example : ¬ Function.Injective ((MixedComplex.tensorHom embedTwoMixed (𝟙 Ktwo)).underlying.f 0) :=
  tensor_embedTwo_not_injective

end NonflatCoefficient

section PolynomialDerivative

abbrev PA := ModuleCat.of R (Polynomial R)

/-- The native polynomial derivative is the actual even-degree operator;
odd-degree operators are zero, so square-zero uses no hypothesis on a
second derivative and no characteristic-zero or HKR comparison. -/
def polynomialMixed : MixedComplex (ModuleCat R) where
  underlying := zeroChain PA
  B n := if n % 2 = 0 then ModuleCat.ofHom (Polynomial.derivative (R := R)) else 0
  B_sq n := by
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']
  B_b_zero := by simp
  anticomm n := by simp

abbrev PT := MixedComplex.tensorObj polynomialMixed polynomialMixed

/-- A polynomial coefficient reader, independent of the mixed operator. -/
def polynomialCoefficient (k : ℕ) : Polynomial R →ₗ[R] R where
  toFun f := f.coeff k
  map_add' f g := by simp
  map_smul' r f := by simp

def polynomialTensorReader (i j : ℕ) : Polynomial R ⊗[R] Polynomial R →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (polynomialCoefficient i) (polynomialCoefficient j))

@[simp] theorem polynomialTensorReader_tmul (i j : ℕ) (f g : Polynomial R) :
    polynomialTensorReader i j (f ⊗ₜ[R] g) = f.coeff i * g.coeff j := by
  simp [polynomialTensorReader, polynomialCoefficient]

def polynomialReader (p q n i j : ℕ) : PT.underlying.X n ⟶ A :=
  HomologicalComplex.mapBifunctorDesc (fun a b _ =>
    if a = p ∧ b = q then ModuleCat.ofHom (polynomialTensorReader i j) else 0)

def polynomialElement (p q n : ℕ) (h : p + q = n) (f g : Polynomial R) : PT.underlying.X n :=
  (HomologicalComplex.ιTensorObj polynomialMixed.underlying polynomialMixed.underlying p q n h)
    (f ⊗ₜ[R] g)

@[reassoc] theorem ι_polynomialReader (p q a b n i j : ℕ) (h : a + b = n) :
    HomologicalComplex.ιTensorObj polynomialMixed.underlying polynomialMixed.underlying a b n h ≫
        polynomialReader p q n i j =
      if a = p ∧ b = q then ModuleCat.ofHom (polynomialTensorReader i j) else 0 :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

/-- The actual derivative of X is read as one in the left tensor summand. -/
theorem polynomial_B_X_X_left :
    polynomialReader 1 0 1 0 1
      (PT.B 0 (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) = 1 := by
  have h := MixedComplex.tensorObj_B_ι_assoc polynomialMixed polynomialMixed
    0 0 0 rfl (polynomialReader 1 0 1 0 1)
  have hx := congrArg (fun f => f (Polynomial.X ⊗ₜ[R] Polynomial.X)) h
  simpa [polynomialElement, ι_polynomialReader, polynomialMixed,
    MixedComplex.tensorSign, ModuleCat.comp_apply, polynomialTensorReader,
    polynomialCoefficient] using hx

/-- The independent right reader also sees one on the actual derivative image. -/
theorem polynomial_B_X_X_right :
    polynomialReader 0 1 1 1 0
      (PT.B 0 (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) = 1 := by
  have h := MixedComplex.tensorObj_B_ι_assoc polynomialMixed polynomialMixed
    0 0 0 rfl (polynomialReader 0 1 1 1 0)
  have hx := congrArg (fun f => f (Polynomial.X ⊗ₜ[R] Polynomial.X)) h
  simpa [polynomialElement, ι_polynomialReader, polynomialMixed,
    MixedComplex.tensorSign, ModuleCat.comp_apply, polynomialTensorReader,
    polynomialCoefficient] using hx

/-- A genuine degree-one polynomial source reads the negative right-factor
derivative as three in ZMod4. -/
theorem polynomial_B_odd_source :
    polynomialReader 1 1 2 0 0
      (PT.B 1 (polynomialElement 1 0 1 rfl 1 Polynomial.X)) = 3 := by
  have h := MixedComplex.tensorObj_B_ι_assoc polynomialMixed polynomialMixed
    1 0 1 rfl (polynomialReader 1 1 2 0 0)
  have hx := congrArg (fun f => f ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X)) h
  norm_num [polynomialElement, ι_polynomialReader, polynomialMixed,
    MixedComplex.tensorSign, ModuleCat.comp_apply, polynomialTensorReader,
    polynomialCoefficient] at hx ⊢
  exact hx

theorem polynomial_actual_square :
    PT.B 1 (PT.B 0 (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) = 0 := by
  have h := PT.B_comp_B 0
  simpa [ModuleCat.comp_apply] using
    congrArg (fun f => f (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) h

example : polynomialReader 1 0 1 0 1
    (PT.B 0 (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) = 1 := polynomial_B_X_X_left
example : polynomialReader 0 1 1 1 0
    (PT.B 0 (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) = 1 := polynomial_B_X_X_right
example : polynomialReader 1 1 2 0 0
    (PT.B 1 (polynomialElement 1 0 1 rfl 1 Polynomial.X)) = 3 := polynomial_B_odd_source
example : PT.B 1 (PT.B 0 (polynomialElement 0 0 0 rfl Polynomial.X Polynomial.X)) = 0 :=
  polynomial_actual_square

end PolynomialDerivative

section NativeCoherence

/-- Every constructed mixed isomorphism reads back the genuine B0 class
of this nonzero fixture after traversing its inverse and forward maps. -/
private theorem iso_B_readback {X : MixedComplex (ModuleCat R)} (U : X ≅ M) :
    U.hom.underlying.f 1 (X.B 0 (U.inv.underlying.f 0 (1 : R))) = 1 := by
  have hb := U.inv.comm_B 0
  have hx := congrArg (fun f => f (1 : R)) hb
  have hi : U.inv.underlying.f 1 ≫ U.hom.underlying.f 1 = 𝟙 A := by
    simpa only [MixedComplex.comp_underlying, HomologicalComplex.comp_f,
      MixedComplex.id_underlying, HomologicalComplex.id_f] using
        congrArg (fun f => f.underlying.f 1) U.inv_hom_id
  calc
    U.hom.underlying.f 1 (X.B 0 (U.inv.underlying.f 0 (1 : R))) =
        U.hom.underlying.f 1 (U.inv.underlying.f 1 (M.B 0 (1 : R))) := by
      exact congrArg (fun x => U.hom.underlying.f 1 x) hx
    _ = M.B 0 (1 : R) := by
      simpa [ModuleCat.comp_apply] using congrArg (fun f => f (M.B 0 (1 : R))) hi
    _ = 1 := by simp [periodic]

/-- The earned native left unitor retains a nonzero mixed class. -/
theorem leftUnitor_B_readback :
    (MixedComplex.tensorLeftUnitor M).hom.underlying.f 1
      ((MixedComplex.tensorObj MixedComplex.tensorUnit M).B 0
        ((MixedComplex.tensorLeftUnitor M).inv.underlying.f 0 (1 : R))) = 1 :=
  iso_B_readback (MixedComplex.tensorLeftUnitor M)

/-- The right unitor independently retains the same original class. -/
theorem rightUnitor_B_readback :
    (MixedComplex.tensorRightUnitor M).hom.underlying.f 1
      ((MixedComplex.tensorObj M MixedComplex.tensorUnit).B 0
        ((MixedComplex.tensorRightUnitor M).inv.underlying.f 0 (1 : R))) = 1 :=
  iso_B_readback (MixedComplex.tensorRightUnitor M)

abbrev LeftThree := MixedComplex.tensorObj T M
abbrev RightThree := MixedComplex.tensorObj M T

def rightThreeProduct : R ⊗[R] (R ⊗[R] R) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.lid R (R ⊗[R] R)).toLinearMap

def rightThreeReader (n : ℕ) : RightThree.underlying.X n ⟶ A :=
  HomologicalComplex.mapBifunctor₂₃.mapBifunctor₂₃Desc (ComplexShape.down ℕ)
    (fun p q r _ => if p = 1 ∧ q = 0 ∧ r = 0 then ModuleCat.ofHom rightThreeProduct else 0)

def leftThreeClass : LeftThree.underlying.X 0 :=
  (MixedComplex.tensorTripleιLeft M M M 0 0 0 0 rfl)
    (((1 : R) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (1 : R))

@[reassoc] theorem ι_rightThreeReader (p q r n : ℕ) (h : p + q + r = n) :
    MixedComplex.tensorTripleιRight M M M p q r n h ≫ rightThreeReader n =
      if p = 1 ∧ q = 0 ∧ r = 0 then ModuleCat.ofHom rightThreeProduct else 0 := by
  apply HomologicalComplex.mapBifunctor₂₃.ι_mapBifunctor₂₃Desc

/-- The actual native associator carries the original triple source class
to a B image whose independent first-factor reader is one. -/
theorem associator_nonzero_B_readback :
    rightThreeReader 1 (RightThree.B 0
      ((MixedComplex.tensorAssociator M M M).hom.underlying.f 0 leftThreeClass)) = 1 := by
  have h := MixedComplex.tensorTripleι_associator_assoc M M M 0 0 0 0 rfl
    (RightThree.B 0 ≫ rightThreeReader 1)
  rw [Category.assoc, MixedComplex.tensorTripleιRight_B_assoc] at h
  simp only [MixedComplex.tensorAssociator_hom_underlying, add_comp,
    Linear.units_smul_comp, Category.assoc, ι_rightThreeReader,
    periodic_B_zero, MixedComplex.tensorSign_zero, one_smul,
    if_pos, if_neg, zero_comp, comp_zero, add_zero] at h
  have hx := congrArg (fun f => f (((1 : R) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (1 : R))) h
  simpa [leftThreeClass, ModuleCat.comp_apply, rightThreeProduct] using hx

example : (MixedComplex.tensorLeftUnitor M).hom.underlying.f 1
    ((MixedComplex.tensorObj MixedComplex.tensorUnit M).B 0
      ((MixedComplex.tensorLeftUnitor M).inv.underlying.f 0 (1 : R))) = 1 := leftUnitor_B_readback
example : (MixedComplex.tensorRightUnitor M).hom.underlying.f 1
    ((MixedComplex.tensorObj M MixedComplex.tensorUnit).B 0
      ((MixedComplex.tensorRightUnitor M).inv.underlying.f 0 (1 : R))) = 1 := rightUnitor_B_readback
example : rightThreeReader 1 (RightThree.B 0
    ((MixedComplex.tensorAssociator M M M).hom.underlying.f 0 leftThreeClass)) = 1 :=
  associator_nonzero_B_readback

end NativeCoherence

end MixedComplexTensorTests

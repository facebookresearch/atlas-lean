/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOneNaturality
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public meta import Mathlib.Tactic

/-!
# A principal submodule in the lim-one of polynomial multiplication

For a commutative ring R, the inverse sequence of R[X]-modules has object R[X]
at every stage and bonding map multiplication by X. The original alternating
tuple (1,0,1,0,...) defines a class in its native identity-minus-shift cokernel.

The tuple (1,X,1,X,...) has difference (1-X²) times that original tuple. A boundary
for p times the alternating tuple forces (1-X²)*x₀-p to be divisible by X^(2k)
for every k. Native coefficient vanishing proves that polynomial is zero, over
arbitrary coefficient rings. Thus the original class has principal annihilator
(1-X²), and the native module quotient embeds in lim-one and the chosen R¹lim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u

namespace CategoryTheory.Limits.SequentialPolynomial

variable (R : Type u) [CommRing R]

abbrev S := Polynomial R
abbrev Modules := ModuleCat.{u} (S R)
abbrev regular : Modules R := ModuleCat.of (S R) (S R)
abbrev symbol : S R := Polynomial.X
abbrev annihilatorPolynomial : S R := 1 - symbol R ^ 2

/-- Native left multiplication is an R[X]-linear map. -/
def scalar (p : S R) : regular R ⟶ regular R :=
  ModuleCat.ofHom (LinearMap.mulLeft (S R) p)

@[simp]
theorem scalar_apply (p q : S R) : (scalar R p).hom q = p * q := rfl

/-- The original inverse sequence, with bonding map multiplication by X. -/
def tower : ℕᵒᵖ ⥤ Modules R :=
  Functor.ofOpSequence (X := fun _ => regular R) (fun _ => scalar R (symbol R))

@[simp]
theorem tower_transition (n : ℕ) :
    (tower R).map (homOfLE (Nat.le_succ n)).op = scalar R (symbol R) := by
  simpa only [tower] using
    Functor.ofOpSequence_map_homOfLE_succ (fun _ => scalar R (symbol R)) n

abbrev family : ℕ → Modules R := fun n => (tower R).obj (op n)
abbrev product : Modules R := sequentialProduct (tower R)
abbrev limOne : Modules R := sequentialLimOne (tower R)
abbrev projection : product R ⟶ limOne R := sequentialLimOneπ (tower R)

def alternating (n : ℕ) : S R := if n % 2 = 0 then 1 else 0
def periodic (n : ℕ) : S R := if n % 2 = 0 then 1 else symbol R

@[simp]
theorem alternating_even (k : ℕ) : alternating R (2 * k) = 1 := by
  simp [alternating, show (2 * k) % 2 = 0 by omega]

@[simp]
theorem alternating_odd (k : ℕ) : alternating R (2 * k + 1) = 0 := by
  simp [alternating, show (2 * k + 1) % 2 = 1 by omega]

/-- The periodic tuple has precisely the original principal-annihilator difference. -/
theorem periodic_coordinates (n : ℕ) :
    periodic R n - symbol R * periodic R (n + 1) =
      annihilatorPolynomial R * alternating R n := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · have hn : (n + 1) % 2 = 1 := by omega
    simp [periodic, alternating, h, hn, annihilatorPolynomial, pow_two]
  · have hn : (n + 1) % 2 = 0 := by omega
    simp [periodic, alternating, h, hn, annihilatorPolynomial]

/-- The alternating and periodic tuples are actual native product maps. -/
def alternatingMap : regular R ⟶ product R :=
  Pi.lift (fun n => scalar R (alternating R n))

def periodicMap : regular R ⟶ product R :=
  Pi.lift (fun n => scalar R (periodic R n))

@[reassoc]
theorem alternatingMap_π (n : ℕ) :
    alternatingMap R ≫ Pi.π (family R) n = scalar R (alternating R n) :=
  Pi.lift_comp_π (fun n => scalar R (alternating R n)) n

@[reassoc]
theorem periodicMap_π (n : ℕ) :
    periodicMap R ≫ Pi.π (family R) n = scalar R (periodic R n) :=
  Pi.lift_comp_π (fun n => scalar R (periodic R n)) n

/-- The ORIGINAL difference equation holds before taking any cokernel. -/
theorem periodic_boundary_map :
    periodicMap R ≫ sequentialDifference (tower R) =
      scalar R (annihilatorPolynomial R) ≫ alternatingMap R := by
  apply Pi.hom_ext
  intro n
  calc
    (periodicMap R ≫ sequentialDifference (tower R)) ≫ Pi.π (family R) n =
        periodicMap R ≫
          (Pi.π (family R) n - Pi.π (family R) (n + 1) ≫ scalar R (symbol R)) := by
      rw [Category.assoc, sequentialDifference_π, tower_transition]
    _ = scalar R (periodic R n) - scalar R (periodic R (n + 1)) ≫
        scalar R (symbol R) := by
      rw [Preadditive.comp_sub, ← Category.assoc, periodicMap_π, periodicMap_π]
    _ = scalar R (annihilatorPolynomial R) ≫ scalar R (alternating R n) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change periodic R n * z - symbol R * (periodic R (n + 1) * z) =
        alternating R n * (annihilatorPolynomial R * z)
      calc
        _ = (periodic R n - symbol R * periodic R (n + 1)) * z := by ring
        _ = (annihilatorPolynomial R * alternating R n) * z := by rw [periodic_coordinates]
        _ = _ := by ring
    _ = (scalar R (annihilatorPolynomial R) ≫ alternatingMap R) ≫
        Pi.π (family R) n := by rw [Category.assoc, alternatingMap_π]

def representative : product R := (alternatingMap R).hom (1 : S R)
def periodicPreimage : product R := (periodicMap R).hom (1 : S R)

@[simp]
theorem representative_π (n : ℕ) :
    (Pi.π (family R) n).hom (representative R) = alternating R n := by
  have h := congrArg (fun f : regular R ⟶ regular R => f.hom (1 : S R))
    (alternatingMap_π R n)
  simpa only [representative, ModuleCat.hom_comp, LinearMap.comp_apply,
    scalar_apply, mul_one] using h

/-- The periodic actual element is a boundary for (1-X²) times the original representative. -/
theorem periodic_boundary :
    (sequentialDifference (tower R)).hom (periodicPreimage R) =
      annihilatorPolynomial R • representative R := by
  have h := congrArg (fun f : regular R ⟶ product R => f.hom (1 : S R))
    (periodic_boundary_map R)
  have hp : (sequentialDifference (tower R)).hom (periodicPreimage R) =
      (alternatingMap R).hom (annihilatorPolynomial R) := by
    simpa only [periodicPreimage, ModuleCat.hom_comp, LinearMap.comp_apply,
      scalar_apply, mul_one] using h
  have hs := (alternatingMap R).hom.map_smul (annihilatorPolynomial R) (1 : S R)
  have hone : annihilatorPolynomial R • (1 : S R) = annihilatorPolynomial R := by
    simp only [smul_eq_mul, mul_one]
  rw [hone] at hs
  exact hp.trans hs

/-- The two consecutive ORIGINAL boundary equations give the even-coordinate recurrence. -/
theorem recurrence_even (p : S R) (a : ℕ → S R)
    (ha : ∀ n, a n - symbol R * a (n + 1) = p * alternating R n) (k : ℕ) :
    a (2 * k) = p + symbol R ^ 2 * a (2 * (k + 1)) := by
  have he := ha (2 * k)
  have ho := ha (2 * k + 1)
  rw [alternating_even, mul_one] at he
  rw [alternating_odd, mul_zero] at ho
  have hindex : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [hindex] at ho
  have ho' : a (2 * k + 1) = symbol R * a (2 * (k + 1)) := sub_eq_zero.mp ho
  calc
    a (2 * k) = (a (2 * k) - symbol R * a (2 * k + 1)) +
        symbol R * a (2 * k + 1) := by ring
    _ = p + symbol R * a (2 * k + 1) := by rw [he]
    _ = p + symbol R * (symbol R * a (2 * (k + 1))) := by rw [ho']
    _ = _ := by ring

theorem recurrence_defect_step (p : S R) (a : ℕ → S R)
    (ha : ∀ n, a n - symbol R * a (n + 1) = p * alternating R n) (k : ℕ) :
    annihilatorPolynomial R * a (2 * k) - p = symbol R ^ 2 *
      (annihilatorPolynomial R * a (2 * (k + 1)) - p) := by
  rw [recurrence_even R p a ha k]
  dsimp only [annihilatorPolynomial]
  ring

/-- The actual recurrence makes the initial defect divisible by every even power of X. -/
theorem recurrence_defect_pow (p : S R) (a : ℕ → S R)
    (ha : ∀ n, a n - symbol R * a (n + 1) = p * alternating R n) (k : ℕ) :
    annihilatorPolynomial R * a 0 - p = symbol R ^ (2 * k) *
      (annihilatorPolynomial R * a (2 * k) - p) := by
  induction k with
  | zero => simp only [Nat.mul_zero, pow_zero, one_mul]
  | succ k ih =>
    calc
      _ = symbol R ^ (2 * k) * (annihilatorPolynomial R * a (2 * k) - p) := ih
      _ = symbol R ^ (2 * k) * (symbol R ^ 2 *
          (annihilatorPolynomial R * a (2 * (k + 1)) - p)) :=
        congrArg (fun q : S R => symbol R ^ (2 * k) * q)
          (recurrence_defect_step R p a ha k)
      _ = _ := by
        rw [← mul_assoc, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]

/-- Coefficient vanishing proves the initial defect is zero, without a domain assumption. -/
theorem recurrence_principal (p : S R) (a : ℕ → S R)
    (ha : ∀ n, a n - symbol R * a (n + 1) = p * alternating R n) :
    p = annihilatorPolynomial R * a 0 := by
  have hz : annihilatorPolynomial R * a 0 - p = 0 := by
    apply Polynomial.ext
    intro n
    have hd : symbol R ^ (2 * (n + 1)) ∣ annihilatorPolynomial R * a 0 - p :=
      ⟨annihilatorPolynomial R * a (2 * (n + 1)) - p,
        recurrence_defect_pow R p a ha (n + 1)⟩
    simpa only [Polynomial.coeff_zero] using
      (Polynomial.X_pow_dvd_iff.mp hd) n (by omega)
  exact (sub_eq_zero.mp hz).symm

/-- Every actual boundary for p times the tuple supplies its original polynomial multiplier. -/
theorem boundary_principal (p : S R) (x : product R)
    (hx : (sequentialDifference (tower R)).hom x = p • representative R) :
    ∃ q : S R, p = annihilatorPolynomial R * q := by
  let a : ℕ → S R := fun n => (Pi.π (family R) n).hom x
  have ha : ∀ n, a n - symbol R * a (n + 1) = p * alternating R n := by
    intro n
    have hδ := congrArg (fun f : product R ⟶ regular R => f.hom x)
      (sequentialDifference_π (tower R) n)
    have hd : (Pi.π (family R) n).hom ((sequentialDifference (tower R)).hom x) =
        a n - symbol R * a (n + 1) := by
      simpa only [a, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
        LinearMap.sub_apply, tower_transition, scalar_apply] using hδ
    have hp : (Pi.π (family R) n).hom ((sequentialDifference (tower R)).hom x) =
        p * alternating R n := by
      calc
        _ = (Pi.π (family R) n).hom (p • representative R) :=
          congrArg (fun y : product R => (Pi.π (family R) n).hom y) hx
        _ = p • (Pi.π (family R) n).hom (representative R) :=
          (Pi.π (family R) n).hom.map_smul p (representative R)
        _ = _ := by rw [representative_π, smul_eq_mul]
    exact hd.symm.trans hp
  exact ⟨a 0, recurrence_principal R p a ha⟩

/-- Every principal multiple has the explicit scalar multiple of the periodic preimage. -/
theorem boundary_of_principal (p q : S R) (hp : p = annihilatorPolynomial R * q) :
    ∃ x : product R, (sequentialDifference (tower R)).hom x = p • representative R := by
  refine ⟨q • periodicPreimage R, ?_⟩
  calc
    _ = q • (sequentialDifference (tower R)).hom (periodicPreimage R) :=
      (sequentialDifference (tower R)).hom.map_smul q (periodicPreimage R)
    _ = q • (annihilatorPolynomial R • representative R) :=
      congrArg (fun y : product R => q • y) (periodic_boundary R)
    _ = (annihilatorPolynomial R * q) • representative R := by
      rw [smul_smul, mul_comm q (annihilatorPolynomial R)]
    _ = _ := by rw [← hp]

def rawClass : limOne R := (projection R).hom (representative R)
def rawClassMap : regular R ⟶ limOne R := alternatingMap R ≫ projection R
def annihilatorIdeal : Ideal (S R) := Ideal.span ({annihilatorPolynomial R} : Set (S R))

/-- The principal annihilator is proved using the ORIGINAL native cokernel exactness. -/
theorem rawClass_annihilator_iff (p : S R) :
    p • rawClass R = 0 ↔ p ∈ annihilatorIdeal R := by
  constructor
  · intro hp
    have hzero : (projection R).hom (p • representative R) = 0 := by
      calc
        _ = p • (projection R).hom (representative R) :=
          (projection R).hom.map_smul p (representative R)
        _ = 0 := hp
    have hex := (ShortComplex.moduleCat_exact_iff
      (ShortComplex.mk (sequentialDifference (tower R)) (projection R)
        (sequentialDifference_comp_limOneπ (tower R)))).mp
          (sequentialDifference_limOne_exact (tower R))
    obtain ⟨x, hx⟩ := hex (p • representative R) hzero
    obtain ⟨q, hq⟩ := boundary_principal R p x hx
    exact Ideal.mem_span_singleton.mpr ⟨q, hq⟩
  · intro hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
    obtain ⟨x, hx⟩ := boundary_of_principal R p q hq
    have hz : (projection R).hom ((sequentialDifference (tower R)).hom x) = 0 := by
      have h := congrArg (fun f : product R ⟶ limOne R => f.hom x)
        (sequentialDifference_comp_limOneπ (tower R))
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] using h
    calc
      p • rawClass R = (projection R).hom (p • representative R) :=
        ((projection R).hom.map_smul p (representative R)).symm
      _ = (projection R).hom ((sequentialDifference (tower R)).hom x) :=
        congrArg (fun y : product R => (projection R).hom y) hx.symm
      _ = 0 := hz

/-- Evaluation at X=1 detects all constant coefficients in the original cokernel class. -/
theorem constant_smul_rawClass_eq_zero_iff (c : R) :
    Polynomial.C c • rawClass R = 0 ↔ c = 0 := by
  constructor
  · intro hc
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((rawClass_annihilator_iff R _).mp hc)
    have h := congrArg (fun p : S R => p.eval (1 : R)) hq
    simpa only [annihilatorPolynomial, symbol, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, sub_self, zero_mul] using h
  · rintro rfl
    simp only [Polynomial.C_0, zero_smul]

/-- The original class morphism has exactly the earned principal kernel. -/
theorem rawClassMap_apply (p : S R) : (rawClassMap R).hom p = p • rawClass R := by
  have h := (rawClassMap R).hom.map_smul p (1 : S R)
  simpa only [smul_eq_mul, mul_one, rawClassMap, ModuleCat.hom_comp,
    LinearMap.comp_apply, rawClass, representative] using h

theorem rawClassMap_kernel : LinearMap.ker (rawClassMap R).hom = annihilatorIdeal R := by
  apply Submodule.ext
  intro p
  simp only [LinearMap.mem_ker, rawClassMap_apply, rawClass_annihilator_iff]

/-- The actual native ideal quotient, viewed in the SAME R[X]-module category. -/
abbrev quotientModule : Modules R := ModuleCat.of (S R) ((S R) ⧸ annihilatorIdeal R)

/-- Native module-quotient descent of the ORIGINAL product/cokernel class map. -/
def quotientToLimOne : quotientModule R ⟶ limOne R :=
  ModuleCat.ofHom (Submodule.liftQ (annihilatorIdeal R) (rawClassMap R).hom
    (rawClassMap_kernel R).symm.le)

theorem quotientToLimOne_mk (p : S R) :
    (quotientToLimOne R).hom (Submodule.Quotient.mk p) = p • rawClass R := by
  change (rawClassMap R).hom p = p • rawClass R
  exact rawClassMap_apply R p

/-- Equality of the earned kernel makes this canonical quotient map injective. -/
theorem quotientToLimOne_injective : Function.Injective (quotientToLimOne R).hom := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot (annihilatorIdeal R) (rawClassMap R).hom
    (rawClassMap_kernel R).symm.le (rawClassMap_kernel R).le

abbrev inverseLimit : (ℕᵒᵖ ⥤ Modules R) ⥤ Modules R := lim (J := ℕᵒᵖ) (C := Modules R)
abbrev derivedOne : Modules R := ((inverseLimit R).rightDerived 1).obj (tower R)
abbrev derivedOneChart : derivedOne R ≅ limOne R :=
  sequentialRightDerivedOneIsoLimOne (Modules R) (tower R)

/-- The native computed R¹lim comparison transports the SAME canonical quotient embedding. -/
def quotientToRightDerived : quotientModule R ⟶ derivedOne R :=
  quotientToLimOne R ≫ (derivedOneChart R).inv

@[reassoc]
theorem quotientToRightDerived_readout :
    quotientToRightDerived R ≫ (derivedOneChart R).hom = quotientToLimOne R := by
  simp only [quotientToRightDerived, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem quotientToRightDerived_injective : Function.Injective (quotientToRightDerived R).hom := by
  intro x y hxy
  apply quotientToLimOne_injective R
  have hx : (derivedOneChart R).hom.hom ((quotientToRightDerived R).hom x) =
      (quotientToLimOne R).hom x := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : quotientModule R ⟶ limOne R => f.hom x)
        (quotientToRightDerived_readout R)
  have hy : (derivedOneChart R).hom.hom ((quotientToRightDerived R).hom y) =
      (quotientToLimOne R).hom y := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : quotientModule R ⟶ limOne R => f.hom y)
        (quotientToRightDerived_readout R)
  exact hx.symm.trans ((congrArg (derivedOneChart R).hom.hom hxy).trans hy)

def derivedClass : derivedOne R := (derivedOneChart R).inv.hom (rawClass R)

theorem derivedClass_readout : (derivedOneChart R).hom.hom (derivedClass R) = rawClass R := by
  have h := congrArg (fun f : limOne R ⟶ limOne R => f.hom (rawClass R))
    (derivedOneChart R).inv_hom_id
  simpa only [derivedClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

variable [Nontrivial R]

/-- Evaluating X at one earns nonzeroness over EVERY nontrivial commutative coefficient ring. -/
theorem rawClass_ne_zero : rawClass R ≠ 0 := by
  intro hz
  have hc : Polynomial.C (1 : R) • rawClass R = 0 := by
    simpa only [Polynomial.C_1, one_smul] using hz
  exact one_ne_zero ((constant_smul_rawClass_eq_zero_iff R 1).mp hc)

theorem derivedClass_ne_zero : derivedClass R ≠ 0 := by
  intro hz
  apply rawClass_ne_zero R
  rw [← derivedClass_readout, hz, map_zero]

end CategoryTheory.Limits.SequentialPolynomial

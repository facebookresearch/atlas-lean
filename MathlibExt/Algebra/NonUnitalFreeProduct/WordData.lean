/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift

/-!
# Nonempty alternating tensor words

The carrier is the direct sum over Bool × Nat of right-nested alternating
A/B tensor words. Index zero means one factor. The first factor is A on the
false side and B on the true side. There is no scalar or empty-word summand.
Prepending a factor multiplies only a matching first-factor boundary, in the
original left-to-right order. All algebraic module actions are the supplied
ones; no topology, norm or projective-completion structure is required.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped TensorProduct DirectSum
namespace Algebra.NonUnitalFreeProduct
universe uR uA uB
variable (R : Type uR) [CommRing R]
variable (A : Type uA) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
variable (B : Type uB) [NonUnitalRing B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B]

/-- False selects the canonical lift of A and true the canonical lift of B,
with independent factor universes. -/
def Factor (_R : Type uR) (A : Type uA) (B : Type uB) (s : Bool) :
    Type (max uA uB) := if s then ULift.{uA} B else ULift.{uB} A

/-- The given selected factor ring dictionary, available to downstream word constructors. -/
@[instance_reducible] def factorNonUnitalRing (s : Bool) :
    NonUnitalRing (Factor R A B s) := by
  cases s <;> dsimp [Factor] <;> infer_instance

/-- The given selected coefficient module dictionary, with no new scalar action. -/
@[instance_reducible] def factorModule (s : Bool) :
    letI : NonUnitalRing (Factor R A B s) := factorNonUnitalRing R A B s
    Module R (Factor R A B s) := by
  cases s
  · exact ULift.module' (R := R) (M := A)
  · exact ULift.module' (R := R) (M := B)

/-- Original factor multiplication respects the existing coefficient scalar tower. -/
@[instance_reducible] def factorScalarTower (s : Bool) :
    letI : NonUnitalRing (Factor R A B s) := factorNonUnitalRing R A B s
    letI : Module R (Factor R A B s) := factorModule R A B s
    IsScalarTower R (Factor R A B s) (Factor R A B s) := by
  cases s
  · change IsScalarTower R (ULift.{uB} A) (ULift.{uB} A)
    refine ⟨?_⟩
    intro r x y
    apply ULift.ext
    change (r • x.down) * y.down = r • (x.down * y.down)
    exact smul_mul_assoc r x.down y.down
  · change IsScalarTower R (ULift.{uA} B) (ULift.{uA} B)
    refine ⟨?_⟩
    intro r x y
    apply ULift.ext
    change (r • x.down) * y.down = r • (x.down * y.down)
    exact smul_mul_assoc r x.down y.down

/-- The factor scalar action commutes with multiplication. -/
@[instance_reducible] def factorSMulComm (s : Bool) :
    letI : NonUnitalRing (Factor R A B s) := factorNonUnitalRing R A B s
    letI : Module R (Factor R A B s) := factorModule R A B s
    SMulCommClass R (Factor R A B s) (Factor R A B s) := by
  cases s
  · change SMulCommClass R (ULift.{uB} A) (ULift.{uB} A)
    refine ⟨?_⟩
    intro r x y
    apply ULift.ext
    change r • (x.down * y.down) = x.down * (r • y.down)
    exact (mul_smul_comm r x.down y.down).symm
  · change SMulCommClass R (ULift.{uA} B) (ULift.{uA} B)
    refine ⟨?_⟩
    intro r x y
    apply ULift.ext
    change r • (x.down * y.down) = x.down * (r • y.down)
    exact (mul_smul_comm r x.down y.down).symm

@[reducible] instance factorRingInst (s : Bool) : NonUnitalRing (Factor R A B s) :=
  factorNonUnitalRing R A B s
@[reducible] instance factorModuleInst (s : Bool) : Module R (Factor R A B s) :=
  factorModule R A B s
instance factorScalarTowerInst (s : Bool) : IsScalarTower R (Factor R A B s)
    (Factor R A B s) := factorScalarTower R A B s
instance factorSMulCommInst (s : Bool) : SMulCommClass R (Factor R A B s)
    (Factor R A B s) := factorSMulComm R A B s

/-- Build each nonempty right-nested tensor and its actual inherited module data together. -/
def wordModuleData : Bool → ℕ → ModuleCat.{max uA uB} R
  | s, 0 => ModuleCat.of R (Factor R A B s)
  | s, n + 1 => ModuleCat.of R (Factor R A B s ⊗[R] wordModuleData (!s) n)

/-- Right-nested alternating tensors of length n+1, using the canonical lifted original factors. -/
abbrev Word (s : Bool) (n : ℕ) : Type (max uA uB) := wordModuleData R A B s n

/-- The additive-group dictionary is inherited from the actual lifted factor/tensor construction. -/
@[instance_reducible] def wordAddCommGroup (s : Bool) (n : ℕ) :
    AddCommGroup (Word R A B s n) := (wordModuleData R A B s n).isAddCommGroup

instance wordAddCommGroupInst (s : Bool) (n : ℕ) : AddCommGroup (Word R A B s n) :=
  wordAddCommGroup R A B s n

/-- The coefficient-module dictionary is inherited from the same right-nested tensor. -/
@[instance_reducible] def wordModule (s : Bool) (n : ℕ) :
    Module R (Word R A B s n) := (wordModuleData R A B s n).isModule

instance wordModuleInst (s : Bool) (n : ℕ) : Module R (Word R A B s n) :=
  wordModule R A B s n

/-- Exactly the nonempty direct sum: one nonempty word for each side and positive length. -/
abbrev Carrier :=
  ⨁ w : Bool × ℕ, Word R A B w.1 w.2

/-- Include a nonempty alternating tensor summand. -/
def wordInclusion (s : Bool) (n : ℕ) :
    Word R A B s n →ₗ[R] Carrier R A B :=
  DirectSum.lof R (Bool × ℕ) (fun w => Word R A B w.1 w.2) (s,n)

/-- The first factor A is the length-one false-side summand. -/
def leftLinear :
    A →ₗ[R] Carrier R A B := by
  let e : A ≃ₗ[R] Word R A B false 0 := by
    change A ≃ₗ[R] ULift.{uB} A
    exact (ULift.moduleEquiv : ULift.{uB} A ≃ₗ[R] A).symm
  exact (wordInclusion R A B false 0).comp e.toLinearMap
/-- The second factor B is the length-one true-side summand. -/
def rightLinear :
    B →ₗ[R] Carrier R A B := by
  let e : B ≃ₗ[R] Word R A B true 0 := by
    change B ≃ₗ[R] ULift.{uA} B
    exact (ULift.moduleEquiv : ULift.{uA} B ≃ₗ[R] B).symm
  exact (wordInclusion R A B true 0).comp e.toLinearMap

/-- The algebraic same-factor multiplication, with the order preserved. -/
def factorProduct (s : Bool) :
    Factor R A B s ⊗[R] Factor R A B s →ₗ[R]
      Factor R A B s :=
  TensorProduct.lift (LinearMap.mul R (Factor R A B s))

theorem factorProduct_tmul (s : Bool)
    (x y : Factor R A B s) :
    factorProduct R A B s (x ⊗ₜ[R] y) = x*y := rfl

/-- Prepending a same-side factor contracts ONLY the first same-factor boundary. -/
def prependSame (s : Bool) : (n : ℕ) →
    Factor R A B s ⊗[R] Word R A B s n →ₗ[R]
      Word R A B s n
  | 0 => factorProduct R A B s
  | n+1 =>
      (TensorProduct.map (factorProduct R A B s)
        (LinearMap.id : Word R A B (!s) n →ₗ[R]
          Word R A B (!s) n)).comp
        (TensorProduct.assoc R (Factor R A B s)
          (Factor R A B s) (Word R A B (!s) n)).symm.toLinearMap

theorem prependSame_single (s : Bool)
    (x y : Factor R A B s) :
    prependSame R A B s 0 (x ⊗ₜ[R] y) = x*y := rfl

/-- The factor order x*y is kept when contracting a nontrivial word. -/
theorem prependSame_tmul (s : Bool) (n : ℕ)
    (x y : Factor R A B s) (z : Word R A B (!s) n) :
    prependSame R A B s (n+1) (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (x*y) ⊗ₜ[R] z := by
  change TensorProduct.map (factorProduct R A B s) LinearMap.id
    ((TensorProduct.assoc R (Factor R A B s) (Factor R A B s)
      (Word R A B (!s) n)).symm (x ⊗ₜ[R] (y ⊗ₜ[R] z))) = (x * y) ⊗ₜ[R] z
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
    factorProduct_tmul, LinearMap.id_apply]

/-- Different-side concatenation adds the given new factor without reduction. -/
def prependOther (s : Bool) (n : ℕ) :
    Factor R A B s ⊗[R] Word R A B (!s) n →ₗ[R]
      Word R A B s (n+1) := LinearMap.id

theorem prependOther_tmul (s : Bool) (n : ℕ)
    (x : Factor R A B s) (y : Word R A B (!s) n) :
    prependOther R A B s n (x ⊗ₜ[R] y) = x ⊗ₜ[R] y := rfl

/-- The normalization of a factor followed by an alternating word, in the algebraic direct sum. -/
def prepend (s t : Bool) (n : ℕ) :
    Factor R A B s ⊗[R] Word R A B t n →ₗ[R]
      Carrier R A B := by
  by_cases h : t=s
  · subst t
    exact (wordInclusion R A B s n).comp (prependSame R A B s n)
  · have ht : t=(!s) := by cases s <;> cases t <;> simp_all
    subst t
    exact (wordInclusion R A B s (n+1)).comp (prependOther R A B s n)

/-- Equal-side normalization is algebraic multiplication in that factor. -/
theorem prepend_same (s : Bool) (n : ℕ)
    (x : Factor R A B s) (y : Word R A B s n) :
    prepend R A B s s n (x ⊗ₜ[R] y) =
      wordInclusion R A B s n (prependSame R A B s n (x ⊗ₜ[R] y)) := by
  simp [prepend] <;> rfl

/-- Opposite-side normalization keeps the exact new tensor and length. -/
theorem prepend_other (s : Bool) (n : ℕ)
    (x : Factor R A B s) (y : Word R A B (!s) n) :
    prepend R A B s (!s) n (x ⊗ₜ[R] y) =
      wordInclusion R A B s (n+1) (x ⊗ₜ[R] y) := by
  cases s <;> simp [prepend, prependOther] <;> rfl

end Algebra.NonUnitalFreeProduct

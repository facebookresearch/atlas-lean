/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.Algebra.NonUnitalFreeProduct.WordData
public import Mathlib.Algebra.Module.End

/-!
# Multiplication of alternating nonunital tensor words

Factor prepending extends linearly over the finite-support direct sum. Each
right-nested word acts by composing its successive factor actions, and tensor
lift makes the definition independent of presentations. The resulting product
is bilinear over the original commutative coefficient ring.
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
local notation "F" => Factor R A B
local notation "W" => Word R A B
local notation "D" => Carrier R A B

/-- Extend the algebraic factor-boundary normalizer over the given finite direct sum. -/
def factorAction (s : Bool) : F s →ₗ[R] D →ₗ[R] D :=
  (DirectSum.toModule R (Bool × ℕ) (F s →ₗ[R] D)
    (fun w => (TensorProduct.curry (prepend R A B s w.1 w.2)).flip)).flip

/-- Each algebraic factor action has precisely the boundary normalization on a word summand. -/
theorem factorAction_word (s t : Bool) (n : ℕ)
    (x : F s) (y : W t n) :
    factorAction R A B s x (wordInclusion R A B t n y) =
      prepend R A B s t n (x ⊗ₜ[R] y) := by
  simp only [factorAction,LinearMap.flip_apply,wordInclusion,
    DirectSum.toModule_lof,TensorProduct.curry_apply]

/-- A literal word acts by successive factor actions, using tensor lift and composition. -/
def wordAction : (s : Bool) → (n : ℕ) → W s n →ₗ[R] D →ₗ[R] D
  | s, 0 => factorAction R A B s
  | s, n+1 =>
      TensorProduct.lift (LinearMap.mk₂ R
        (fun (x : F s) (y : W (!s) n) =>
          (factorAction R A B s x).comp (wordAction (!s) n y))
        (by intro x x' y; ext z; simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply])
        (by intro c x y; ext z; simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_apply])
        (by intro x y y'; ext z; simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply])
        (by intro c x y; ext z; simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_apply]))

/-- The algebraic right-nested tensor recursion preserves the exact factor order. -/
theorem wordAction_tmul (s : Bool) (n : ℕ)
    (x : F s) (y : W (!s) n) (z : D) :
    wordAction R A B s (n+1) (x ⊗ₜ[R] y) z =
      factorAction R A B s x (wordAction R A B (!s) n y z) := rfl

/-- The algebraic bilinear direct-sum product, with no assumed associativity or algebra instance. -/
def product : D →ₗ[R] D →ₗ[R] D :=
  DirectSum.toModule R (Bool × ℕ) (D →ₗ[R] D)
    (fun w => wordAction R A B w.1 w.2)

/-- Every given word summand acts by its algebraic recursively constructed endomorphism. -/
theorem product_word (s : Bool) (n : ℕ)
    (x : W s n) (y : D) :
    product R A B (wordInclusion R A B s n x) y =
      wordAction R A B s n x y := by
  simp only [product,wordInclusion,DirectSum.toModule_lof]

/-- Length-one multiplication uses exactly the factor/word boundary normalizer. -/
theorem product_factor_word (s t : Bool) (n : ℕ)
    (x : F s) (y : W t n) :
    product R A B (wordInclusion R A B s 0 x)
      (wordInclusion R A B t n y) =
        prepend R A B s t n (x ⊗ₜ[R] y) := by
  have h := product_word R A B s 0 (show W s 0 from x)
    (wordInclusion R A B t n y)
  exact h.trans (factorAction_word R A B s t n x y)

/-- Bilinearity uses the given coefficient scalar action on both literal direct-sum inputs. -/
theorem product_smul_left (c : R) (x y : D) :
    product R A B (c • x) y = c • product R A B x y := by
  exact congrArg (fun f : D →ₗ[R] D => f y) (map_smul (product R A B) c x)
theorem product_smul_right (c : R) (x y : D) :
    product R A B x (c • y) = c • product R A B x y :=
  map_smul (product R A B x) c y

end Algebra.NonUnitalFreeProduct

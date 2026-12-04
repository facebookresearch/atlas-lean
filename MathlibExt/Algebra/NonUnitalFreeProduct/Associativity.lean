/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.Algebra.NonUnitalFreeProduct.Multiplication

/-!
# Associativity and nonunital ring data

The ordered factor multiplication law extends by tensor/direct-sum induction
to associativity of the alternating-word product. The original carrier then
has a nonunital ring structure and its given coefficient module action is
compatible with that multiplication. No algebra-law certificate is assumed.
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
local notation "ι" => wordInclusion R A B
local notation "L" => factorAction R A B
local notation "act" => wordAction R A B
local notation "μ" => product R A B

private theorem factor_same_single (s : Bool) (x y z : F s) :
    L s (x*y) (ι s 0 z) = L s x (L s y (ι s 0 z)) := by
  rw (config := { transparency := .default })
    [factorAction_word,prepend_same,
    prependSame_single,factorAction_word,
    prepend_same,prependSame_single,
    factorAction_word,prepend_same,
    prependSame_single,mul_assoc]

private theorem factor_same_tensor (s : Bool) (n : ℕ) (x y z : F s)
    (w : W (!s) n) :
    L s (x*y) (ι s (n+1) (z ⊗ₜ[R] w)) =
      L s x (L s y (ι s (n+1) (z ⊗ₜ[R] w))) := by
  rw (config := { transparency := .default })
    [factorAction_word,prepend_same,
    prependSame_tmul,factorAction_word,
    prepend_same,prependSame_tmul,
    factorAction_word,prepend_same,
    prependSame_tmul,mul_assoc]

private theorem factor_same_word (s : Bool) (x y : F s) (t : Bool) (n : ℕ) :
    ∀ z : W t n, L s (x*y) (ι t n z) = L s x (L s y (ι t n z)) := by
  by_cases h : t=s
  · subst t
    cases n with
    | zero => exact factor_same_single R A B s x y
    | succ n =>
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul z w => exact factor_same_tensor R A B s n x y z w
        | add u v hu hv =>
            have hl := map_add ((L s (x * y)).comp (ι s (n + 1))) u v
            have hr := map_add ((L s x).comp ((L s y).comp (ι s (n + 1)))) u v
            exact hl.trans
              ((congrArg₂ (fun a b : D => a + b) hu hv).trans hr.symm)
  · have ht : t=(!s) := by cases s <;> cases t <;> simp_all
    subst t
    intro z
    rw (config := { transparency := .default })
      [factorAction_word,prepend_other,
      factorAction_word,prepend_other,
      factorAction_word,prepend_same,
      prependSame_tmul]

/-- Same-factor actions compose using with the ordered multiplication. -/
theorem factorAction_mul (s : Bool) (x y : F s) (z : D) :
    L s (x*y) z = L s x (L s y z) := by
  refine DirectSum.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · rintro ⟨t,n⟩ w
    change L s (x*y) (ι t n w) = L s x (L s y (ι t n w))
    exact factor_same_word R A B s x y t n w
  · intro u v hu hv
    simp only [map_add,hu,hv]

private theorem factor_action_word_action (s t : Bool) (n : ℕ) (x : F s)
    (y : W t n) (z : D) :
    μ (L s x (ι t n y)) z = L s x (act t n y z) := by
  by_cases h : t=s
  · subst t
    cases n with
    | zero =>
        let y₀ : F s := y
        have h₁ := factorAction_word R A B s s 0 x y
        have h₂ := prepend_same R A B s 0 x y
        have h₃ : prependSame R A B s 0 (x ⊗ₜ[R] y) = x * y₀ :=
          prependSame_single R A B s x y₀
        have hEval := h₁.trans (h₂.trans (congrArg (ι s 0) h₃))
        have hProd : μ (ι s 0 (x * y₀)) z = L s (x * y₀) z :=
          product_word R A B s 0 (show W s 0 from x * y₀) z
        exact (congrArg (fun v : D => μ v z) hEval).trans
          (hProd.trans (factorAction_mul R A B s x y₀ z))
    | succ n =>
        induction y using TensorProduct.inductionOn with
        | tmul y w =>
            let u : W s (n + 1) := y ⊗ₜ[R] w
            have h₁ := factorAction_word R A B s s (n + 1) x u
            have h₂ := prepend_same R A B s (n + 1) x u
            have h₃ : prependSame R A B s (n + 1) (x ⊗ₜ[R] u) =
                (x * y) ⊗ₜ[R] w := prependSame_tmul R A B s n x y w
            have hEval := h₁.trans (h₂.trans (congrArg (ι s (n + 1)) h₃))
            have hProd := product_word R A B s (n + 1)
              (show W s (n + 1) from (x * y) ⊗ₜ[R] w) z
            have hLeft := wordAction_tmul R A B s n (x * y) w z
            have hRight := wordAction_tmul R A B s n y w z
            exact ((congrArg (fun v : D => μ v z) hEval).trans
              (hProd.trans (hLeft.trans
                (factorAction_mul R A B s x y (act (!s) n w z))))).trans
                  (congrArg (fun v : D => L s x v) hRight).symm
        | add u v hu hv =>
            have hl := map_add
              ((LinearMap.flip (product R A B) z).comp ((L s x).comp (ι s (n + 1)))) u v
            have hr := map_add ((L s x).comp ((act s (n + 1)).flip z)) u v
            exact hl.trans
              ((congrArg₂ (fun a b : D => a + b) hu hv).trans hr.symm)
  · have ht : t=(!s) := by cases s <;> cases t <;> simp_all
    subst t
    let u : W s (n + 1) := x ⊗ₜ[R] y
    have hEval := (factorAction_word R A B s (!s) n x y).trans
      (prepend_other R A B s n x y)
    have hProd := product_word R A B s (n + 1) u z
    exact (congrArg (fun v : D => μ v z) hEval).trans
      (hProd.trans (wordAction_tmul R A B s n x y z))

/-- Applying an algebraic factor before a product equals applying it to the first input. -/
theorem product_factorAction (s : Bool)
    (x : F s) (y z : D) : μ (L s x y) z = L s x (μ y z) := by
  refine DirectSum.induction_on y ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply]
  · rintro ⟨t,n⟩ w
    change μ (L s x (ι t n w)) z = L s x (μ (ι t n w) z)
    rw [product_word]
    exact factor_action_word_action R A B s t n x w z
  · intro u v hu hv
    simp only [map_add,LinearMap.add_apply,hu,hv]

private theorem word_product_action (s : Bool) (n : ℕ) :
    ∀ (x : W s n) (y z : D), μ (act s n x y) z = act s n x (μ y z) := by
  induction n generalizing s with
  | zero => exact product_factorAction R A B s
  | succ n ih =>
      intro x y z
      induction x using TensorProduct.inductionOn with
      | tmul a w =>
          rw [wordAction_tmul,product_factorAction,
            ih (!s) w y z,wordAction_tmul]
      | add u v hu hv =>
          have hl := map_add ((LinearMap.flip (product R A B) z).comp ((act s (n + 1)).flip y)) u v
          have hr := map_add ((act s (n + 1)).flip (μ y z)) u v
          exact hl.trans
            ((congrArg₂ (fun a b : D => a + b) hu hv).trans hr.symm)

/-- Associativity follows from factor multiplication and tensor/direct-sum induction. -/
theorem product_assoc (x y z : D) :
    μ (μ x y) z = μ x (μ y z) := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp only [map_zero,LinearMap.zero_apply]
  · rintro ⟨s,n⟩ w
    change μ (μ (ι s n w) y) z = μ (ι s n w) (μ y z)
    rw [product_word,product_word]
    exact word_product_action R A B s n w y z
  · intro u v hu hv
    simp only [map_add,LinearMap.add_apply,hu,hv]

/-- The alternating-word nonunital ring on its alternating-word direct sum. -/
@[instance_reducible] def carrierNonUnitalRing : NonUnitalRing D where
  toAddCommGroup := inferInstance
  mul := fun x y => μ x y
  zero_mul x := congrArg (fun f : D →ₗ[R] D => f x) (map_zero μ)
  mul_zero x := map_zero (μ x)
  right_distrib x y z := congrArg (fun f : D →ₗ[R] D => f z) (map_add μ x y)
  left_distrib x y z := map_add (μ x) y z
  mul_assoc := product_assoc R A B

instance carrierRingInst : NonUnitalRing D := carrierNonUnitalRing R A B

/-- The given coefficient scalar tower is derived from the constructed bilinear product. -/
@[instance_reducible] def carrierScalarTower : IsScalarTower R D D where
  smul_assoc c x y := product_smul_left R A B c x y
instance carrierScalarTowerInst : IsScalarTower R D D := carrierScalarTower R A B

/-- The given coefficient scalar action commutes with the algebraic product. -/
@[instance_reducible] def carrierSMulComm : SMulCommClass R D D where
  smul_comm c x y := (product_smul_right R A B c x y).symm

instance carrierSMulCommInst : SMulCommClass R D D := carrierSMulComm R A B

/-- The left factor injects as the length-one false-side word and preserves multiplication. -/
def inl : A →ₙₐ[R] D where
  toFun := leftLinear R A B
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := by
    change wordInclusion R A B false 0 (ULift.up (a * b)) =
      product R A B (wordInclusion R A B false 0 (ULift.up a))
        (wordInclusion R A B false 0 (ULift.up b))
    rw (config := { transparency := .default })
      [product_factor_word, prepend_same, prependSame_single]
    rfl

/-- The right factor injects as the length-one true-side word and preserves multiplication. -/
def inr : B →ₙₐ[R] D where
  toFun := rightLinear R A B
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := by
    change wordInclusion R A B true 0 (ULift.up (a * b)) =
      product R A B (wordInclusion R A B true 0 (ULift.up a))
        (wordInclusion R A B true 0 (ULift.up b))
    rw (config := { transparency := .default })
      [product_factor_word, prepend_same, prependSame_single]
    rfl

/-- Every nontrivial word is the ordered product of its first factor and remaining word. -/
theorem wordInclusion_tmul (s : Bool) (n : ℕ) (x : Factor R A B s)
    (y : Word R A B (!s) n) :
    wordInclusion R A B s (n + 1) (x ⊗ₜ[R] y) =
      wordInclusion R A B s 0 x * wordInclusion R A B (!s) n y := by
  change wordInclusion R A B s (n + 1) (x ⊗ₜ[R] y) =
    product R A B (wordInclusion R A B s 0 x) (wordInclusion R A B (!s) n y)
  rw [product_factor_word, prepend_other]

/-- The two factor maps are injective since they are direct-sum summand inclusions. -/
theorem inl_injective : Function.Injective (inl R A B) := by
  intro a b h
  change DirectSum.of (fun w : Bool × ℕ => Word R A B w.1 w.2)
    (false, 0) (ULift.up a) =
      DirectSum.of (fun w : Bool × ℕ => Word R A B w.1 w.2)
        (false, 0) (ULift.up b) at h
  have hLift : (ULift.up a : ULift.{uB} A) = ULift.up b :=
    DirectSum.of_injective (β := fun w : Bool × ℕ => Word R A B w.1 w.2)
      (false, 0) h
  exact congrArg ULift.down hLift

theorem inr_injective : Function.Injective (inr R A B) := by
  intro a b h
  change DirectSum.of (fun w : Bool × ℕ => Word R A B w.1 w.2)
    (true, 0) (ULift.up a) =
      DirectSum.of (fun w : Bool × ℕ => Word R A B w.1 w.2)
        (true, 0) (ULift.up b) at h
  have hLift : (ULift.up a : ULift.{uA} B) = ULift.up b :=
    DirectSum.of_injective (β := fun w : Bool × ℕ => Word R A B w.1 w.2)
      (true, 0) h
  exact congrArg ULift.down hLift

end Algebra.NonUnitalFreeProduct

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.Algebra.NonUnitalFreeProduct.Associativity
public import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Ordered evaluation of the nonunital free product

Two given nonunital algebra homomorphisms evaluate each right-nested
alternating word in its original order. Tensor lifts and the finite direct
sum extend the evaluation linearly. The factor boundary normalization and
word action identities prove multiplication preservation. The resulting
homomorphism is uniquely determined by the two length-one factor values.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped TensorProduct DirectSum
namespace Algebra.NonUnitalFreeProduct
universe uR uA uB uC
variable (R : Type uR) [CommRing R]
variable (A : Type uA) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
variable (B : Type uB) [NonUnitalRing B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B]
variable (C : Type uC) [NonUnitalRing C] [Module R C]
  [IsScalarTower R C C] [SMulCommClass R C C]
variable (alpha : A →ₙₐ[R] C) (beta : B →ₙₐ[R] C)
local notation "F" => Factor R A B
local notation "W" => Word R A B
local notation "D" => Carrier R A B
local notation "ι" => wordInclusion R A B
local notation "L" => factorAction R A B
local notation "act" => wordAction R A B

/-- The given homomorphism on each given side of a word. -/
def factorMap (s : Bool) : F s →ₙₐ[R] C := by
  cases s
  · exact
      { toFun := fun x => alpha x.down
        map_zero' := map_zero alpha
        map_add' := fun x y => map_add alpha x.down y.down
        map_smul' := fun r x => map_smul alpha r x.down
        map_mul' := fun x y => map_mul alpha x.down y.down }
  · exact
      { toFun := fun x => beta x.down
        map_zero' := map_zero beta
        map_add' := fun x y => map_add beta x.down y.down
        map_smul' := fun r x => map_smul beta r x.down
        map_mul' := fun x y => map_mul beta x.down y.down }

/-- Ordered evaluation of every nonempty tensor word through the two given maps. -/
def wordMap : (s : Bool) → (n : ℕ) → W s n →ₗ[R] C
  | s, 0 =>
      { toFun := factorMap R A B C alpha beta s
        map_add' := map_add (factorMap R A B C alpha beta s)
        map_smul' := map_smul (factorMap R A B C alpha beta s) }
  | s, n+1 => TensorProduct.lift
      (((LinearMap.mul R C).comp
        ({ toFun := factorMap R A B C alpha beta s
           map_add' := map_add (factorMap R A B C alpha beta s)
           map_smul' := map_smul (factorMap R A B C alpha beta s) } : F s →ₗ[R] C)).compl₂
        (wordMap (!s) n))
theorem wordMap_tmul (s : Bool) (n : ℕ)
    (x : F s) (y : W (!s) n) :
    wordMap R A B C alpha beta s (n+1) (x ⊗ₜ[R] y) =
      factorMap R A B C alpha beta s x * wordMap R A B C alpha beta (!s) n y := rfl

/-- The finite direct-sum evaluator, with no selected universal map. -/
def liftLinear : D →ₗ[R] C :=
  DirectSum.toModule R (Bool × ℕ) C
    (fun w => wordMap R A B C alpha beta w.1 w.2)
theorem liftLinear_word (s : Bool) (n : ℕ) (x : W s n) :
    liftLinear R A B C alpha beta (ι s n x) = wordMap R A B C alpha beta s n x := by
  simp only [liftLinear,wordInclusion,DirectSum.toModule_lof]

private theorem word_prependSame (s : Bool) (n : ℕ) (x : F s) (y : W s n) :
    wordMap R A B C alpha beta s n
      (prependSame R A B s n (x ⊗ₜ[R] y)) =
      factorMap R A B C alpha beta s x * wordMap R A B C alpha beta s n y := by
  cases n with
  | zero =>
      let y₀ : F s := y
      have h := prependSame_single R A B s x y₀
      exact (congrArg (wordMap R A B C alpha beta s 0) h).trans
        (map_mul (factorMap R A B C alpha beta s) x y₀)
  | succ n =>
      induction y using TensorProduct.inductionOn with
      | tmul z w =>
          rw [prependSame_tmul,wordMap_tmul,map_mul,
            wordMap_tmul,mul_assoc]
      | add u v hu hv =>
          have hl := map_add
            ((wordMap R A B C alpha beta s (n + 1)).comp
              ((prependSame R A B s (n + 1)).comp
                (TensorProduct.mk R (F s) (W s (n + 1)) x))) u v
          have hr := map_add
            ((LinearMap.mul R C (factorMap R A B C alpha beta s x)).comp
              (wordMap R A B C alpha beta s (n + 1))) u v
          exact hl.trans
            ((congrArg₂ (fun a b : C => a + b) hu hv).trans hr.symm)

private theorem dense_prepend (s t : Bool) (n : ℕ) (x : F s) (y : W t n) :
    liftLinear R A B C alpha beta (prepend R A B s t n (x ⊗ₜ[R] y)) =
      factorMap R A B C alpha beta s x * wordMap R A B C alpha beta t n y := by
  by_cases h : t=s
  · subst t
    rw [prepend_same,liftLinear_word]
    exact word_prependSame R A B C alpha beta s n x y
  · have ht : t=(!s) := by cases s <;> cases t <;> simp_all
    subst t
    have hEval := liftLinear_word R A B C alpha beta s (n + 1)
      (show W s (n + 1) from x ⊗ₜ[R] y)
    exact (congrArg (liftLinear R A B C alpha beta)
      (prepend_other R A B s n x y)).trans
        (hEval.trans (wordMap_tmul R A B C alpha beta s n x y))

private theorem dense_factorAction (s : Bool) (x : F s) (y : D) :
    liftLinear R A B C alpha beta (L s x y) =
      factorMap R A B C alpha beta s x * liftLinear R A B C alpha beta y := by
  refine DirectSum.induction_on y ?_ ?_ ?_
  · simp only [map_zero,mul_zero]
  · rintro ⟨t,n⟩ w
    change liftLinear R A B C alpha beta (L s x (ι t n w)) =
      factorMap R A B C alpha beta s x * liftLinear R A B C alpha beta (ι t n w)
    have hAction := congrArg (liftLinear R A B C alpha beta)
      (factorAction_word R A B s t n x w)
    have hEval := dense_prepend R A B C alpha beta s t n x w
    have hWord := congrArg (fun v : C => factorMap R A B C alpha beta s x * v)
      (liftLinear_word R A B C alpha beta t n w)
    exact (hAction.trans hEval).trans hWord.symm
  · intro u v hu hv
    simp only [map_add,mul_add,hu,hv]

private theorem dense_wordAction (s : Bool) (n : ℕ) :
    ∀ (x : W s n) (y : D), liftLinear R A B C alpha beta (act s n x y) =
      wordMap R A B C alpha beta s n x * liftLinear R A B C alpha beta y := by
  induction n generalizing s with
  | zero => exact dense_factorAction R A B C alpha beta s
  | succ n ih =>
      intro x y
      induction x using TensorProduct.inductionOn with
      | tmul a w =>
          rw [wordAction_tmul,dense_factorAction,ih (!s) w y,
            wordMap_tmul,mul_assoc]
      | add u v hu hv =>
          have hl := map_add
            ((liftLinear R A B C alpha beta).comp ((wordAction R A B s (n + 1)).flip y))
              u v
          have hr := map_add
            (((LinearMap.mul R C).flip (liftLinear R A B C alpha beta y)).comp
              (wordMap R A B C alpha beta s (n + 1))) u v
          exact hl.trans
            ((congrArg₂ (fun a b : C => a + b) hu hv).trans hr.symm)

/-- The ordered evaluator is multiplicative for the alternating-word product. -/
theorem liftLinear_mul (x y : D) :
    liftLinear R A B C alpha beta (x*y) =
      liftLinear R A B C alpha beta x * liftLinear R A B C alpha beta y := by
  change liftLinear R A B C alpha beta (product R A B x y) = _
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp only [map_zero,LinearMap.zero_apply,zero_mul]
  · rintro ⟨s,n⟩ w
    change liftLinear R A B C alpha beta (product R A B (ι s n w) y) =
      liftLinear R A B C alpha beta (ι s n w) * liftLinear R A B C alpha beta y
    have hProduct := congrArg (liftLinear R A B C alpha beta)
      (product_word R A B s n w y)
    have hEval := dense_wordAction R A B C alpha beta s n w y
    have hWord := congrArg (fun v : C => v * liftLinear R A B C alpha beta y)
      (liftLinear_word R A B C alpha beta s n w)
    exact (hProduct.trans hEval).trans hWord.symm
  · intro u v hu hv
    simp only [map_add,LinearMap.add_apply,add_mul,hu,hv]

/-- Algebraic homomorphism for the two-map evaluation, on the nonempty word carrier. -/
def lift : D →ₙₐ[R] C where
  toFun := liftLinear R A B C alpha beta
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := liftLinear_mul R A B C alpha beta


/-- The algebraic universal homomorphism has precisely the given left factor value. -/
@[simp] theorem lift_inl (a : A) : lift R A B C alpha beta (inl R A B a) = alpha a := by
  exact liftLinear_word R A B C alpha beta false 0 (ULift.up a)

/-- The algebraic universal homomorphism has precisely the given right factor value. -/
@[simp] theorem lift_inr (b : B) : lift R A B C alpha beta (inr R A B b) = beta b := by
  exact liftLinear_word R A B C alpha beta true 0 (ULift.up b)

private theorem hom_word (g : D →ₙₐ[R] C)
    (hleft : ∀ a : A, g (inl R A B a) = alpha a)
    (hright : ∀ b : B, g (inr R A B b) = beta b) :
    ∀ (s : Bool) (n : ℕ) (x : W s n), g (ι s n x) = wordMap R A B C alpha beta s n x := by
  intro s n
  induction n generalizing s with
  | zero =>
      cases s
      · intro x
        exact hleft x.down
      · intro x
        exact hright x.down
  | succ n ih =>
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a w =>
          rw [wordInclusion_tmul, map_mul, wordMap_tmul]
          have hfactor : g (ι s 0 a) = factorMap R A B C alpha beta s a := by
            cases s
            · exact hleft a.down
            · exact hright a.down
          rw [hfactor, ih (!s) w]
      | add x y hx hy =>
          have hInclusion := congrArg (fun v : D => g v) (map_add (ι s (n + 1)) x y)
          have hMap := map_add g (ι s (n + 1) x) (ι s (n + 1) y)
          have hWord := map_add (wordMap R A B C alpha beta s (n + 1)) x y
          exact hInclusion.trans
            (hMap.trans ((congrArg₂ (fun a b : C => a + b) hx hy).trans hWord.symm))

/-- The prescribed two factor values uniquely determine the constructed nonunital homomorphism. -/
theorem lift_unique (g : D →ₙₐ[R] C)
    (hleft : ∀ a : A, g (inl R A B a) = alpha a)
    (hright : ∀ b : B, g (inr R A B b) = beta b) : g = lift R A B C alpha beta := by
  apply DFunLike.ext
  intro x
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp only [map_zero]
  · rintro ⟨s, n⟩ w
    change g (ι s n w) = lift R A B C alpha beta (ι s n w)
    change g (ι s n w) = liftLinear R A B C alpha beta (ι s n w)
    rw [liftLinear_word]
    exact hom_word R A B C alpha beta g hleft hright s n w
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- Two nonunital homomorphisms agree once they agree on both original factor inclusions. -/
theorem hom_ext {f g : D →ₙₐ[R] C}
    (hleft : ∀ a : A, f (inl R A B a) = g (inl R A B a))
    (hright : ∀ b : B, f (inr R A B b) = g (inr R A B b)) : f = g := by
  let alpha : A →ₙₐ[R] C := g.comp (inl R A B)
  let beta : B →ₙₐ[R] C := g.comp (inr R A B)
  exact (lift_unique R A B C alpha beta f hleft hright).trans
    (lift_unique R A B C alpha beta g (fun _ => rfl) (fun _ => rfl)).symm

/-- The algebraic free product has the actual universal nonunital homomorphism equivalence. -/
def liftEquiv : ((A →ₙₐ[R] C) × (B →ₙₐ[R] C)) ≃ (D →ₙₐ[R] C) where
  toFun maps := lift R A B C maps.1 maps.2
  invFun f := (f.comp (inl R A B), f.comp (inr R A B))
  left_inv maps := by
    apply Prod.ext
    · apply DFunLike.ext
      intro a
      exact lift_inl R A B C maps.1 maps.2 a
    · apply DFunLike.ext
      intro b
      exact lift_inr R A B C maps.1 maps.2 b
  right_inv f :=
    (lift_unique R A B C (f.comp (inl R A B)) (f.comp (inr R A B)) f
      (fun _ => rfl) (fun _ => rfl)).symm

end Algebra.NonUnitalFreeProduct

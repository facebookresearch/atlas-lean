/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Module.BialgebraTensorAction
public import MathlibExt.Algebra.Module.HopfHomAction
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The tensor–Hom adjunction for Hopf modules

The coproduct tensor action and antipode Hom action admit evaluation, currying and
uncurrying for arbitrary Hopf algebras. The order is `Hom(M,N) ⊗ M → N`. Coassociativity
and the two antipode cancellation laws prove the adjunction without cocommutativity or
an invertible antipode. The scalar ring, Hopf algebra and coefficient universes are independent.
-/

@[expose] public section
noncomputable section

universe u v w w' w'' w3 w4 w5

open scoped TensorProduct
open Coalgebra

namespace HopfAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [HopfAlgebra R A]

section Cancellation

/-- Cancel the antipode against the last two factors of the iterated coproduct. -/
theorem comul_antipode_right_triangle (a : A) :
    ((LinearMap.mul' R A).comp ((antipode R).rTensor A)).lTensor A
        ((Coalgebra.comul (R := R)).lTensor A (Coalgebra.comul a)) =
      a ⊗ₜ[R] (1 : A) := by
  rw [← LinearMap.lTensor_comp_apply,
    LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul,
    LinearMap.lTensor_comp_apply,
    Coalgebra.lTensor_counit_comul, LinearMap.lTensor_tmul]
  simp only [Algebra.linearMap_apply, map_one]

/-- The second cancellation law contracts the last two factors in the opposite order. -/
theorem comul_antipode_left_triangle (a : A) :
    ((LinearMap.mul' R A).comp ((antipode R).lTensor A)).lTensor A
        ((Coalgebra.comul (R := R)).lTensor A (Coalgebra.comul a)) =
      a ⊗ₜ[R] (1 : A) := by
  rw [← LinearMap.lTensor_comp_apply,
    LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul,
    LinearMap.lTensor_comp_apply,
    Coalgebra.lTensor_counit_comul, LinearMap.lTensor_tmul]
  simp only [Algebra.linearMap_apply, map_one]

end Cancellation

section RepresentationValues

variable {M : Type w} [AddCommGroup M] [Module R M]
  {N : Type w'} [AddCommGroup N] [Module R N]

/-- A finite coproduct presentation evaluates the actual tensor representation. -/
theorem tensorRepresentation_repr
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) (m : M) (n : N) :
    Bialgebra.tensorRepresentation ρ σ a (m ⊗ₜ[R] n) =
      ∑ i ∈ r.index, ρ (r.left i) m ⊗ₜ[R] σ (r.right i) n := by
  change Bialgebra.tensorOperator ρ σ (Coalgebra.comul a) (m ⊗ₜ[R] n) = _
  rw [← r.eq]
  simp only [map_sum, LinearMap.sum_apply, Bialgebra.tensorOperator_tmul]

/-- A finite coproduct presentation evaluates the actual antipode Hom representation. -/
theorem homRepresentation_repr
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    {a : A} {ι : Type*} (r : Coalgebra.Repr R a ι) (f : M →ₗ[R] N) (m : M) :
    homRepresentation ρ σ a f m =
      ∑ i ∈ r.index, σ (r.left i) (f (ρ (antipode R (r.right i)) m)) := by
  change homOperator ρ σ (Coalgebra.comul a) f m = _
  rw [← r.eq]
  simp only [map_sum, LinearMap.sum_apply, homOperator_tmul]

end RepresentationValues

section ModuleValues

variable {M : Type w} [AddCommGroup M] [Module R M] [Module A M]
  [IsScalarTower R A M]
  {N : Type w'} [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- Coassociativity and the right antipode law make evaluation equivariant. -/
theorem hom_tensor_evaluation_action (a : A) (f : M →ₗ[R] N) (m : M) :
    ∑ i ∈ (ℛ R a).index,
        homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N)
          ((ℛ R a).left i) f ((ℛ R a).right i • m) =
      a • f m := by
  classical
  let F : A ⊗[R] A →ₗ[R] N := TensorProduct.lift
    (LinearMap.mk₂ R (fun b c : A => b • f (c • m))
      (by intro b c d; simp only [add_smul])
      (by intro r b c; simp only [smul_assoc])
      (by intro b c d; simp only [add_smul, map_add, smul_add])
      (by intro r b c; simp only [smul_assoc, map_smul, smul_comm b r]))
  let K : A ⊗[R] A →ₗ[R] A :=
    (LinearMap.mul' R A).comp ((antipode R).rTensor A)
  let T : A ⊗[R] A →ₗ[R] N := TensorProduct.lift
    (LinearMap.mk₂ R
      (fun b c : A => homRepresentation (Algebra.lsmul R R M)
        (Algebra.lsmul R R N) b f (c • m))
      (by intro b c d; simp only [map_add, LinearMap.add_apply])
      (by intro r b c; simp only [map_smul, LinearMap.smul_apply])
      (by intro b c d; simp only [add_smul, map_add])
      (by intro r b c; simp only [smul_assoc, map_smul]))
  have hT : T = F.comp ((K.lTensor A).comp
      ((TensorProduct.assoc R A A A).toLinearMap.comp
        ((Coalgebra.comul (R := R)).rTensor A))) := by
    apply TensorProduct.ext'
    intro b c
    change homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N)
        b f (c • m) =
      F (K.lTensor A (TensorProduct.assoc R A A A
        (Coalgebra.comul b ⊗ₜ[R] c)))
    rw [homRepresentation_repr (Algebra.lsmul R R M) (Algebra.lsmul R R N) (ℛ R b),
      ← (ℛ R b).eq]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, K, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, F, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      Algebra.lsmul_apply, mul_smul]
  calc
    _ = T (Coalgebra.comul a) := by
      rw [← (ℛ R a).eq]
      simp only [map_sum, T, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    _ = F (K.lTensor A (TensorProduct.assoc R A A A
        ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul a)))) := by
      rw [hT]
      rfl
    _ = F (K.lTensor A ((Coalgebra.comul (R := R)).lTensor A
        (Coalgebra.comul a))) := by rw [Coalgebra.coassoc_apply]
    _ = F (a ⊗ₜ[R] (1 : A)) := by rw [comul_antipode_right_triangle]
    _ = a • f m := by simp only [F, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, one_smul]

/-- The left antipode law recovers a coefficient tensor from its transported arguments. -/
theorem tensor_antipode_action_sum (a : A) (m : M) (n : N) :
    ∑ i ∈ (ℛ R a).index,
        Bialgebra.tensorRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N)
          ((ℛ R a).left i) (m ⊗ₜ[R] (antipode R ((ℛ R a).right i) • n)) =
      (a • m) ⊗ₜ[R] n := by
  classical
  let F : A ⊗[R] A →ₗ[R] M ⊗[R] N := TensorProduct.lift
    (LinearMap.mk₂ R (fun b c : A => (b • m) ⊗ₜ[R] (c • n))
      (by intro b c d; simp only [add_smul, TensorProduct.add_tmul])
      (by intro r b c; simp only [smul_assoc, ← TensorProduct.smul_tmul'])
      (by intro b c d; simp only [add_smul, TensorProduct.tmul_add])
      (by intro r b c; simp only [smul_assoc, TensorProduct.tmul_smul]))
  let K : A ⊗[R] A →ₗ[R] A :=
    (LinearMap.mul' R A).comp ((antipode R).lTensor A)
  let T : A ⊗[R] A →ₗ[R] M ⊗[R] N := TensorProduct.lift
    (LinearMap.mk₂ R
      (fun b c : A => Bialgebra.tensorRepresentation (Algebra.lsmul R R M)
        (Algebra.lsmul R R N) b (m ⊗ₜ[R] (antipode R c • n)))
      (by intro b c d; simp only [map_add, LinearMap.add_apply])
      (by intro r b c; simp only [map_smul, LinearMap.smul_apply])
      (by intro b c d; simp only [map_add, add_smul, TensorProduct.tmul_add])
      (by intro r b c; simp only [map_smul, smul_assoc,
        TensorProduct.tmul_smul]))
  have hT : T = F.comp ((K.lTensor A).comp
      ((TensorProduct.assoc R A A A).toLinearMap.comp
        ((Coalgebra.comul (R := R)).rTensor A))) := by
    apply TensorProduct.ext'
    intro b c
    change Bialgebra.tensorRepresentation (Algebra.lsmul R R M)
        (Algebra.lsmul R R N) b (m ⊗ₜ[R] (antipode R c • n)) =
      F (K.lTensor A (TensorProduct.assoc R A A A (Coalgebra.comul b ⊗ₜ[R] c)))
    rw [tensorRepresentation_repr (Algebra.lsmul R R M) (Algebra.lsmul R R N) (ℛ R b),
      ← (ℛ R b).eq]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, K, LinearMap.comp_apply,
      LinearMap.mul'_apply, F, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      Algebra.lsmul_apply, mul_smul]
    change (∑ i ∈ (ℛ R b).index,
      ((ℛ R b).left i • m) ⊗ₜ[R] ((ℛ R b).right i • (antipode R c • n))) =
        ∑ i ∈ (ℛ R b).index,
          ((ℛ R b).left i • m) ⊗ₜ[R] (((ℛ R b).right i * antipode R c) • n)
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun z : N => ((ℛ R b).left i • m) ⊗ₜ[R] z)
      (mul_smul ((ℛ R b).right i) (antipode R c) n).symm
  calc
    _ = T (Coalgebra.comul a) := by
      rw [← (ℛ R a).eq]
      simp only [map_sum, T, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    _ = F (K.lTensor A (TensorProduct.assoc R A A A
        ((Coalgebra.comul (R := R)).rTensor A (Coalgebra.comul a)))) := by
      rw [hT]
      rfl
    _ = F (K.lTensor A ((Coalgebra.comul (R := R)).lTensor A
        (Coalgebra.comul a))) := by rw [Coalgebra.coassoc_apply]
    _ = F (a ⊗ₜ[R] (1 : A)) := by rw [comul_antipode_left_triangle]
    _ = (a • m) ⊗ₜ[R] n := by
      simp only [F, TensorProduct.lift.tmul, LinearMap.mk₂_apply, one_smul]
      change (a • m) ⊗ₜ[R] ((1 : A) • n) = (a • m) ⊗ₜ[R] n
      rw [one_smul]

end ModuleValues

section Adjunction

variable {X : Type w} [AddCommGroup X] [Module R X] [Module A X]
  [IsScalarTower R A X]
  {M : Type w'} [AddCommGroup M] [Module R M] [Module A M]
  [IsScalarTower R A M]
  {N : Type w''} [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- Currying an equivariant ground-linear tensor map intertwines the antipode Hom action. -/
theorem curry_intertwines (f : X ⊗[R] M →ₗ[R] N)
    (hf : ∀ (a : A) (t : X ⊗[R] M),
      f (Bialgebra.tensorRepresentation (Algebra.lsmul R R X)
        (Algebra.lsmul R R M) a t) = a • f t) (a : A) (x : X) :
    homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N) a
        (TensorProduct.curry f x) =
      TensorProduct.curry f (a • x) := by
  classical
  apply LinearMap.ext
  intro m
  rw [homRepresentation_repr (Algebra.lsmul R R M) (Algebra.lsmul R R N) (ℛ R a)]
  change (∑ i ∈ (ℛ R a).index,
      (ℛ R a).left i • f (x ⊗ₜ[R] (antipode R ((ℛ R a).right i) • m))) =
    f ((a • x) ⊗ₜ[R] m)
  calc
    _ = ∑ i ∈ (ℛ R a).index,
        f (Bialgebra.tensorRepresentation (Algebra.lsmul R R X)
          (Algebra.lsmul R R M) ((ℛ R a).left i)
          (x ⊗ₜ[R] (antipode R ((ℛ R a).right i) • m))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hf _ _).symm
    _ = f (∑ i ∈ (ℛ R a).index,
        Bialgebra.tensorRepresentation (Algebra.lsmul R R X) (Algebra.lsmul R R M)
          ((ℛ R a).left i) (x ⊗ₜ[R] (antipode R ((ℛ R a).right i) • m))) :=
      (map_sum f _ _).symm
    _ = f ((a • x) ⊗ₜ[R] m) := congrArg f (tensor_antipode_action_sum a x m)

/-- Uncurrying an equivariant Hom-valued map intertwines the coproduct tensor action. -/
theorem uncurry_intertwines (g : X →ₗ[R] M →ₗ[R] N)
    (hg : ∀ (a : A) (x : X), g (a • x) =
      homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N) a (g x))
    (a : A) (t : X ⊗[R] M) :
    TensorProduct.lift g (Bialgebra.tensorRepresentation (Algebra.lsmul R R X)
        (Algebra.lsmul R R M) a t) =
      a • TensorProduct.lift g t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul x m =>
    rw [tensorRepresentation_repr (Algebra.lsmul R R X) (Algebra.lsmul R R M) (ℛ R a)]
    simp only [map_sum, TensorProduct.lift.tmul, Algebra.lsmul_apply, hg]
    exact hom_tensor_evaluation_action a (g x) m
  | add s t hs ht => simp only [map_add, smul_add, hs, ht]

/-- Equivariance of a tensor map is equivalent to equivariance of its native curry. -/
theorem curry_intertwines_iff (f : X ⊗[R] M →ₗ[R] N) :
    (∀ (a : A) (t : X ⊗[R] M), f (Bialgebra.tensorRepresentation
      (Algebra.lsmul R R X) (Algebra.lsmul R R M) a t) = a • f t) ↔
    (∀ (a : A) (x : X), TensorProduct.curry f (a • x) =
      homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N) a
        (TensorProduct.curry f x)) := by
  constructor
  · intro hf a x
    exact (curry_intertwines f hf a x).symm
  · intro hf a t
    have h := uncurry_intertwines (TensorProduct.curry f) hf a t
    have hc : TensorProduct.lift (TensorProduct.curry f) = f :=
      (TensorProduct.lift.equiv (RingHom.id R) X M N).apply_symm_apply f
    simpa only [hc] using h

/-- Hopf-linear currying uses the native ground-linear curry and the actual Hom action. -/
def tensorHomCurry :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : IsScalarTower R A (X ⊗[R] M) :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    (X ⊗[R] M →ₗ[A] N) → (X →ₗ[A] M →ₗ[R] N) := by
  letI : Module A (X ⊗[R] M) :=
    Bialgebra.tensorModule
      (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  letI : IsScalarTower R A (X ⊗[R] M) :=
    Bialgebra.tensorModuleScalarTower
      (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  letI : Module A (M →ₗ[R] N) :=
    homModule
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  intro f
  let fR := f.restrictScalars R
  let c := TensorProduct.curry fR
  exact
    { toFun := c
      map_add' := c.map_add
      map_smul' := by
        intro a x
        exact (curry_intertwines fR (fun a t => f.map_smul a t) a x).symm }

/-- Hopf-linear uncurrying uses the native tensor lift and the coproduct action. -/
def tensorHomUncurry :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : IsScalarTower R A (M →ₗ[R] N) :=
      homModuleScalarTower
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    (X →ₗ[A] M →ₗ[R] N) → (X ⊗[R] M →ₗ[A] N) := by
  letI : Module A (X ⊗[R] M) :=
    Bialgebra.tensorModule
      (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  letI : Module A (M →ₗ[R] N) :=
    homModule
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  letI : IsScalarTower R A (M →ₗ[R] N) :=
    homModuleScalarTower
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  intro g
  let gR := g.restrictScalars R
  let f := TensorProduct.lift gR
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a t
        exact uncurry_intertwines gR (fun a x => g.map_smul a x) a t }

/-- Evaluation is linear for the actual coproduct tensor and antipode Hom actions. -/
def tensorHomEval :
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A ((M →ₗ[R] N) ⊗[R] M) :=
      Bialgebra.tensorModule
        (homRepresentation
          (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
          (Algebra.lsmul R R N : A →ₐ[R] Module.End R N))
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    (M →ₗ[R] N) ⊗[R] M →ₗ[A] N := by
  letI : Module A (M →ₗ[R] N) :=
    homModule
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  letI : Module A ((M →ₗ[R] N) ⊗[R] M) :=
    Bialgebra.tensorModule
      (homRepresentation
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N))
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  let e : (M →ₗ[R] N) ⊗[R] M →ₗ[R] N :=
    TensorProduct.lift (LinearMap.id : (M →ₗ[R] N) →ₗ[R] M →ₗ[R] N)
  exact
    { toFun := e
      map_add' := e.map_add
      map_smul' := by
        intro a t
        classical
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero, smul_zero]
        | tmul f m =>
          change e (Bialgebra.tensorRepresentation
            (homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N))
            (Algebra.lsmul R R M) a (f ⊗ₜ[R] m)) = a • e (f ⊗ₜ[R] m)
          rw [tensorRepresentation_repr
            (homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N))
            (Algebra.lsmul R R M) (ℛ R a)]
          simp only [map_sum, e, TensorProduct.lift.tmul, LinearMap.id_apply,
            Algebra.lsmul_apply]
          exact hom_tensor_evaluation_action a f m
        | add s t hs ht => simp only [map_add, smul_add, hs, ht] }

/-- Hopf-linear evaluation retains every coefficient value. -/
theorem tensorHomEval_tmul (f : M →ₗ[R] N) (m : M) :
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A ((M →ₗ[R] N) ⊗[R] M) :=
      Bialgebra.tensorModule
        (homRepresentation
          (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
          (Algebra.lsmul R R N : A →ₐ[R] Module.End R N))
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    tensorHomEval (A := A) (f ⊗ₜ[R] m) = f m := rfl

/-- Evaluation intertwines the actual representation operators, independently of scalar notation. -/
theorem tensorHomEval_action (a : A) (t : (M →ₗ[R] N) ⊗[R] M) :
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A ((M →ₗ[R] N) ⊗[R] M) :=
      Bialgebra.tensorModule
        (homRepresentation
          (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
          (Algebra.lsmul R R N : A →ₐ[R] Module.End R N))
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    tensorHomEval (A := A)
        (Bialgebra.tensorRepresentation
          (homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N))
          (Algebra.lsmul R R M) a t) =
      Algebra.lsmul R R N a (tensorHomEval (A := A) t) := by
  letI : Module A (M →ₗ[R] N) :=
    homModule
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  letI : Module A ((M →ₗ[R] N) ⊗[R] M) :=
    Bialgebra.tensorModule
      (homRepresentation
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N))
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  let e : (M →ₗ[R] N) ⊗[R] M →ₗ[A] N := tensorHomEval (A := A)
  exact e.map_smul a t

/-- The tensor–Hom adjunction is linear over the original scalar ring. -/
def tensorHomEquiv :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : IsScalarTower R A (X ⊗[R] M) :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : IsScalarTower R A (M →ₗ[R] N) :=
      homModuleScalarTower
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    (X ⊗[R] M →ₗ[A] N) ≃ₗ[R] X →ₗ[A] M →ₗ[R] N := by
  letI : Module A (X ⊗[R] M) :=
    Bialgebra.tensorModule
      (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  letI : IsScalarTower R A (X ⊗[R] M) :=
    Bialgebra.tensorModuleScalarTower
      (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  letI : Module A (M →ₗ[R] N) :=
    homModule
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  letI : IsScalarTower R A (M →ₗ[R] N) :=
    homModuleScalarTower
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  exact
    { toFun := tensorHomCurry (A := A)
      invFun := tensorHomUncurry (A := A)
      left_inv := by
        intro f
        apply LinearMap.ext
        intro t
        exact congrArg (fun g : X ⊗[R] M →ₗ[R] N => g t)
          ((TensorProduct.lift.equiv (RingHom.id R) X M N).apply_symm_apply
            (f.restrictScalars R))
      right_inv := by
        intro g
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro m
        rfl
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro m
        rfl
      map_smul' := by
        intro r f
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro m
        rfl }

/-- The forward adjunction evaluates on a coefficient tensor. -/
theorem tensorHomEquiv_apply :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : IsScalarTower R A (X ⊗[R] M) :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : IsScalarTower R A (M →ₗ[R] N) :=
      homModuleScalarTower
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    ∀ (f : X ⊗[R] M →ₗ[A] N) (x : X) (m : M),
      tensorHomEquiv (A := A) f x m = f (x ⊗ₜ[R] m) := by
  dsimp only
  intro f x m
  rfl

/-- The inverse adjunction evaluates its curried coefficient map. -/
theorem tensorHomEquiv_symm_apply :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : IsScalarTower R A (X ⊗[R] M) :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : IsScalarTower R A (M →ₗ[R] N) :=
      homModuleScalarTower
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    ∀ (g : X →ₗ[A] M →ₗ[R] N) (x : X) (m : M),
      (tensorHomEquiv (A := A)).symm g (x ⊗ₜ[R] m) = g x m := by
  dsimp only
  intro g x m
  rfl

end Adjunction

section CoefficientMaps

variable {X : Type w} [AddCommGroup X] [Module R X] [Module A X]
  [IsScalarTower R A X]
  {M : Type w'} [AddCommGroup M] [Module R M] [Module A M]
  [IsScalarTower R A M]
  {N : Type w''} [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]
  {X' : Type w3} [AddCommGroup X'] [Module R X'] [Module A X']
  [IsScalarTower R A X']
  {M' : Type w4} [AddCommGroup M'] [Module R M'] [Module A M']
  [IsScalarTower R A M']
  {N' : Type w5} [AddCommGroup N'] [Module R N'] [Module A N']
  [IsScalarTower R A N']

/-- The native tensor map intertwines coproduct actions for arbitrary coefficient maps. -/
theorem tensorMap_intertwines (f : X' →ₗ[A] X) (g : M' →ₗ[A] M)
    (a : A) (t : X' ⊗[R] M') :
    TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)
        (Bialgebra.tensorRepresentation (Algebra.lsmul R R X')
          (Algebra.lsmul R R M') a t) =
      Bialgebra.tensorRepresentation (Algebra.lsmul R R X) (Algebra.lsmul R R M) a
        (TensorProduct.map (f.restrictScalars R) (g.restrictScalars R) t) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x m =>
    rw [tensorRepresentation_repr (Algebra.lsmul R R X')
      (Algebra.lsmul R R M') (ℛ R a), TensorProduct.map_tmul,
      tensorRepresentation_repr (Algebra.lsmul R R X) (Algebra.lsmul R R M) (ℛ R a)]
    simp only [map_sum, TensorProduct.map_tmul, Algebra.lsmul_apply,
      LinearMap.restrictScalars_apply, f.map_smul, g.map_smul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The native tensor coefficient map is linear for the actual coproduct modules. -/
def tensorCoefficientMap (f : X' →ₗ[A] X) (g : M' →ₗ[A] M) :
    letI : Module A (X' ⊗[R] M') :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    X' ⊗[R] M' →ₗ[A] X ⊗[R] M := by
  letI : Module A (X' ⊗[R] M') :=
    Bialgebra.tensorModule
      (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
      (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
  letI : Module A (X ⊗[R] M) :=
    Bialgebra.tensorModule
      (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
  exact
    { toFun := TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)
      map_add' := map_add _
      map_smul' := tensorMap_intertwines f g }

/-- Tensor coefficient transport has its original value on each pure tensor. -/
theorem tensorCoefficientMap_tmul (f : X' →ₗ[A] X) (g : M' →ₗ[A] M)
    (x : X') (m : M') :
    letI : Module A (X' ⊗[R] M') :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    tensorCoefficientMap f g (x ⊗ₜ[R] m) = f x ⊗ₜ[R] g m := rfl

/-- Precomposition and postcomposition intertwine the complete antipode Hom action. -/
theorem homMap_intertwines (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (a : A) (h : M →ₗ[R] N) :
    (g.restrictScalars R).comp
        ((homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N) a h).comp
          (f.restrictScalars R)) =
      homRepresentation (Algebra.lsmul R R M') (Algebra.lsmul R R N') a
        ((g.restrictScalars R).comp (h.comp (f.restrictScalars R))) := by
  classical
  apply LinearMap.ext
  intro m
  change g (homRepresentation (Algebra.lsmul R R M) (Algebra.lsmul R R N) a h (f m)) =
    homRepresentation (Algebra.lsmul R R M') (Algebra.lsmul R R N') a
      ((g.restrictScalars R).comp (h.comp (f.restrictScalars R))) m
  rw [homRepresentation_repr (Algebra.lsmul R R M) (Algebra.lsmul R R N) (ℛ R a),
    homRepresentation_repr (Algebra.lsmul R R M') (Algebra.lsmul R R N') (ℛ R a)]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_sum,
    Algebra.lsmul_apply, f.map_smul, g.map_smul]

/-- Contravariant and covariant Hom coefficient transport is Hopf-linear. -/
def homCoefficientMap (f : M' →ₗ[A] M) (g : N →ₗ[A] N') :
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A (M' →ₗ[R] N') :=
      homModule
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
        (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
    (M →ₗ[R] N) →ₗ[A] M' →ₗ[R] N' := by
  letI : Module A (M →ₗ[R] N) :=
    homModule
      (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
      (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
  letI : Module A (M' →ₗ[R] N') :=
    homModule
      (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
      (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
  let p : (M →ₗ[R] N) →ₗ[R] M' →ₗ[R] N' :=
    (LinearMap.compRight R (g.restrictScalars R)).comp
      ((LinearMap.llcomp R M' M N).flip (f.restrictScalars R))
  exact
    { toFun := p
      map_add' := p.map_add
      map_smul' := homMap_intertwines f g }

/-- Hom coefficient transport keeps actual precomposition and postcomposition values. -/
theorem homCoefficientMap_apply (f : M' →ₗ[A] M) (g : N →ₗ[A] N')
    (h : M →ₗ[R] N) (m : M') :
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A (M' →ₗ[R] N') :=
      homModule
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
        (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
    homCoefficientMap f g h m = g (h (f m)) := rfl

/-- Currying is jointly natural in the first factor, second factor and target coefficients. -/
theorem tensorHomEquiv_naturality :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : IsScalarTower R A (X ⊗[R] M) :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (X' ⊗[R] M') :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
    letI : IsScalarTower R A (X' ⊗[R] M') :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : IsScalarTower R A (M →ₗ[R] N) :=
      homModuleScalarTower
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A (M' →ₗ[R] N') :=
      homModule
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
        (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
    letI : IsScalarTower R A (M' →ₗ[R] N') :=
      homModuleScalarTower
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
        (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
    ∀ (f : X' →ₗ[A] X) (g : M' →ₗ[A] M) (k : N →ₗ[A] N')
      (b : X ⊗[R] M →ₗ[A] N),
      tensorHomEquiv (A := A) (k.comp (b.comp (tensorCoefficientMap f g))) =
        (homCoefficientMap g k).comp ((tensorHomEquiv (A := A) b).comp f) := by
  dsimp only
  intro f g k b
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro m
  rfl

/-- Uncurrying satisfies the inverse joint coefficient naturality square. -/
theorem tensorHomEquiv_symm_naturality :
    letI : Module A (X ⊗[R] M) :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : IsScalarTower R A (X ⊗[R] M) :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X : A →ₐ[R] Module.End R X)
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
    letI : Module A (X' ⊗[R] M') :=
      Bialgebra.tensorModule
        (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
    letI : IsScalarTower R A (X' ⊗[R] M') :=
      Bialgebra.tensorModuleScalarTower
        (Algebra.lsmul R R X' : A →ₐ[R] Module.End R X')
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
    letI : Module A (M →ₗ[R] N) :=
      homModule
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : IsScalarTower R A (M →ₗ[R] N) :=
      homModuleScalarTower
        (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)
        (Algebra.lsmul R R N : A →ₐ[R] Module.End R N)
    letI : Module A (M' →ₗ[R] N') :=
      homModule
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
        (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
    letI : IsScalarTower R A (M' →ₗ[R] N') :=
      homModuleScalarTower
        (Algebra.lsmul R R M' : A →ₐ[R] Module.End R M')
        (Algebra.lsmul R R N' : A →ₐ[R] Module.End R N')
    ∀ (f : X' →ₗ[A] X) (g : M' →ₗ[A] M) (k : N →ₗ[A] N')
      (b : X →ₗ[A] M →ₗ[R] N),
      (tensorHomEquiv (A := A)).symm
          ((homCoefficientMap g k).comp (b.comp f)) =
        k.comp (((tensorHomEquiv (A := A)).symm b).comp (tensorCoefficientMap f g)) := by
  dsimp only
  intro f g k b
  apply LinearMap.restrictScalars_injective R
  apply TensorProduct.ext'
  intro x m
  rfl

end CoefficientMaps

end HopfAlgebra

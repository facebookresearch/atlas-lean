/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/
module

public import Mathlib.LinearAlgebra.TensorPower.Basic
public import MathlibExt.LinearAlgebra.TensorProduct.DirectLimit.Finite
public import MathlibExt.LinearAlgebra.TensorPower.Cons

/-!
# Positive native tensor powers and directed limits

Over a commutative semiring, the native tensor power with `n + 1` factors commutes with a
module direct limit indexed by a directed preorder. Its transitions apply the original
linear map in each factor. Scalar, stage and carrier universes are independent. No nonempty
index, injectivity, flatness or additive-inverse assumption is required.

The comparison uses the finite-family tensor comparison and the existing native first-factor
cons splitting. It does not introduce another tensor-power carrier or recursive map encoding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct
open Module Module.DirectLimit

universe u v w

namespace TensorPower

variable {R : Type u} [CommSemiring R] {ι : Type v} [Preorder ι] [DecidableEq ι]
  {G : ι → Type w} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j)

/-- Let `R` be a commutative semiring, `ι` a preorder, and `G i` an `R`-semimodule
with an additive commutative monoid structure for each `i`. Given an `R`-linear map
`f i j hij` for each `hij : i ≤ j`, this transition applies that map to every factor
of the native positive tensor power. -/
def directedTransition (n : ℕ) (i j : ι) (h : i ≤ j) :
    TensorPower R (n + 1) (G i) →ₗ[R] TensorPower R (n + 1) (G j) :=
  PiTensorProduct.map (fun _ : Fin (n + 1) => f i j h)

variable [DirectedSystem G (f · · ·)]

instance directedSystem (n : ℕ) :
    DirectedSystem (fun i => TensorPower R (n + 1) (G i)) (directedTransition f n · · ·) where
  map_self {i} x := by
    have h : (fun _ : Fin (n + 1) => f i i le_rfl) =
        (fun _ => (LinearMap.id : G i →ₗ[R] G i)) := by
      funext j
      apply LinearMap.ext
      intro z
      exact DirectedSystem.map_self' f z
    rw [directedTransition, h, PiTensorProduct.map_id]
    rfl
  map_map {k j i} hij hjk x := by
    have h : (fun _ : Fin (n + 1) => (f j k hjk).comp (f i j hij)) =
        (fun _ => f i k (hij.trans hjk)) := by
      funext a
      apply LinearMap.ext
      intro z
      exact DirectedSystem.map_map' f hij hjk z
    rw [directedTransition, directedTransition, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp, h]
    rfl

variable [IsDirectedOrder ι]

/-- Let `R` be a commutative semiring and `ι` a directed preorder with decidable
equality. Suppose the `R`-semimodules `G i` have additive commutative monoid structures,
and their `R`-linear transition maps `f i j hij` satisfy identity and composition.
Then the native positive tensor power of their direct limit is `R`-linearly equivalent
to the direct limit of their positive tensor powers. -/
def directLimit (n : ℕ) :
    TensorPower R (n + 1) (Module.DirectLimit G f) ≃ₗ[R]
      Module.DirectLimit (fun i => TensorPower R (n + 1) (G i)) (directedTransition f n) :=
  (consEquiv R (Module.DirectLimit G f) n).symm ≪≫ₗ
    TensorProduct.directLimitFinite f (fun _ : Fin n => f) ≪≫ₗ
      Module.DirectLimit.congr (fun i => consEquiv R (G i) n)
        (fun i j h => consEquiv_naturality (f i j h) n)

/-- Let `R` be a commutative semiring and `ι` a directed preorder with decidable
equality. Suppose the `R`-semimodules `G i` have additive commutative monoid structures,
and their `R`-linear transition maps satisfy identity and composition. On the class
of a pure tensor in the positive tensor power of `G i`, the inverse comparison is
the pure tensor of its factor classes in the direct limit. -/
@[simp]
theorem directLimit_symm_of_tprod (n : ℕ) (i : ι) (x : Fin (n + 1) → G i) :
    (directLimit f n).symm
        (Module.DirectLimit.of R ι (fun j => TensorPower R (n + 1) (G j))
          (directedTransition f n) i (PiTensorProduct.tprod R x)) =
      PiTensorProduct.tprod R (fun a => Module.DirectLimit.of R ι G f i (x a)) := by
  apply (consEquiv R (Module.DirectLimit G f) n).symm.injective
  simp only [directLimit, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, consEquiv_symm_tprod]
  have h := Module.DirectLimit.congr_symm_apply_of
    (f := TensorProduct.finiteDiagonalTransition f (fun _ : Fin n => f))
    (f' := directedTransition f n)
    (fun j => consEquiv R (G j) n)
    (fun i j h => consEquiv_naturality (f i j h) n)
    (PiTensorProduct.tprod R x)
  rw [h, consEquiv_symm_tprod, TensorProduct.directLimitFinite_symm_of_tprod]
  rfl

/-- Let `R` be a commutative semiring and `ι` a directed preorder with decidable
equality. Suppose the `R`-semimodules `G i` have additive commutative monoid structures,
and their `R`-linear transition maps satisfy identity and composition. The comparison
sends a pure tensor of classes represented at the same stage `i` to the class of the
corresponding pure tensor in the positive tensor power of `G i`. -/
@[simp]
theorem directLimit_tprod_of (n : ℕ) (i : ι) (x : Fin (n + 1) → G i) :
    directLimit f n (PiTensorProduct.tprod R (fun a => Module.DirectLimit.of R ι G f i (x a))) =
      Module.DirectLimit.of R ι (fun j => TensorPower R (n + 1) (G j))
        (directedTransition f n) i (PiTensorProduct.tprod R x) := by
  rw [← directLimit_symm_of_tprod f n i x, LinearEquiv.apply_symm_apply]

/-- Let `R` be a commutative semiring and `ι` a directed preorder with decidable
equality. Suppose the `R`-semimodules `G i` have additive commutative monoid structures,
and their `R`-linear transition maps satisfy identity and composition. If a tensor
`x` in the positive tensor power of the stage semimodule `G i` becomes zero when each
factor is mapped to the direct limit, some transition `i ≤ j` sends `x` to zero in
the positive tensor power of `G j`. -/
theorem exists_eq_zero_of_map_to_directLimit_eq_zero (n : ℕ) {i : ι}
    (x : TensorPower R (n + 1) (G i))
    (hx : PiTensorProduct.map (fun _ : Fin (n + 1) => Module.DirectLimit.of R ι G f i) x = 0) :
    ∃ j : ι, ∃ hij : i ≤ j, directedTransition f n i j hij x = 0 := by
  have hmap : (directLimit f n).symm.toLinearMap.comp
      (Module.DirectLimit.of R ι (fun j => TensorPower R (n + 1) (G j))
        (directedTransition f n) i) =
      PiTensorProduct.map (fun _ : Fin (n + 1) => Module.DirectLimit.of R ι G f i) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod]
    exact directLimit_symm_of_tprod f n i y
  have hz : Module.DirectLimit.of R ι (fun j => TensorPower R (n + 1) (G j))
      (directedTransition f n) i x = 0 := by
    apply (directLimit f n).symm.injective
    have hvalue := LinearMap.congr_fun hmap x
    simp only [LinearMap.comp_apply] at hvalue
    change (directLimit f n).symm
      (Module.DirectLimit.of R ι (fun j => TensorPower R (n + 1) (G j))
        (directedTransition f n) i x) =
      PiTensorProduct.map (fun _ : Fin (n + 1) => Module.DirectLimit.of R ι G f i) x at hvalue
    rw [map_zero]
    exact hvalue.trans hx
  exact Module.DirectLimit.of.zero_exact hz

end TensorPower

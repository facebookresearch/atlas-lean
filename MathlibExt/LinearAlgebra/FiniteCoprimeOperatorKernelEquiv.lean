/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorKernel

/-!
# Canonical finite primary projections and their recursive Bezout formula

Let $\rho:S\to\operatorname{End}_R(M)$ represent a commutative ring on an
$R$-module, where $R$ may be noncommutative. For finitely many pairwise-coprime
labels, invert original addition to obtain the canonical primary projections.
Every Bezout identity between the first label and the tail product computes
these projections recursively. Both round trips retain the original elements.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **Canonical finite primary decomposition.** For a representation $\rho$
and pairwise-coprime labels $p_i$, invert original addition to identify
$\ker\rho(\prod_i p_i)$ with $\prod_i\ker\rho(p_i)$ as $R$-modules.

Source: derived here.
-/
def finiteKernelEquiv {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    kernel ρ (∏ i, p i) ≃ₗ[R] ((i : Fin n) → kernel ρ (p i)) :=
  (LinearEquiv.ofBijective (finiteKernelJoin ρ p)
    ⟨finiteKernelJoin_injective ρ p h, finiteKernelJoin_surjective ρ p h⟩).symm

/-- **The inverse of finite primary decomposition is original addition.**
For a representation $\rho$ and pairwise-coprime labels, the inverse sends
the original primary components $(x_i)_i$ to their sum in $M$.

Source: derived here.
-/
@[simp] theorem finiteKernelEquiv_symm_apply {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ξ : (i : Fin n) → kernel ρ (p i)) :
    (finiteKernelEquiv ρ p h).symm ξ = finiteKernelJoin ρ p ξ := rfl

/-- **Adding canonical finite primary components recovers the original input.**
For a representation $\rho$ and pairwise-coprime labels, primary projection
followed by original addition is the identity on the product kernel.

Source: derived here.
-/
@[simp] theorem finiteKernelJoin_equiv {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ξ : kernel ρ (∏ i, p i)) :
    finiteKernelJoin ρ p (finiteKernelEquiv ρ p h ξ) = ξ :=
  (finiteKernelEquiv ρ p h).symm_apply_apply ξ

/-- **Projection of an original finite sum recovers every component.**
For a representation $\rho$ and pairwise-coprime labels, original addition
followed by canonical primary projection is the identity on the finite product.

Source: derived here.
-/
@[simp] theorem finiteKernelEquiv_join {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ξ : (i : Fin n) → kernel ρ (p i)) :
    finiteKernelEquiv ρ p h (finiteKernelJoin ρ p ξ) = ξ :=
  (finiteKernelEquiv ρ p h).apply_symm_apply ξ

/-- **The successor product kernel is the same original kernel.** For a
representation $\rho$ and labels on $\operatorname{Fin}(n+1)$, the native
finite-product identity gives the linear map to
$\ker\rho(p_0\prod_j p_{j+1})$ without changing the underlying element of $M$.

Source: derived here.
-/
def successorKernelInput {n : ℕ} (p : Fin (n + 1) → S) :
    kernel ρ (∏ i, p i) →ₗ[R] kernel ρ (p 0 * ∏ j : Fin n, p j.succ) where
  toFun ξ := ⟨ξ, by simpa only [Fin.prod_univ_succ p] using ξ.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **A recursive finite primary projection from actual Bezout coefficients.**
For a representation $\rho$ and pairwise-coprime labels, put
$q=\prod_j p_{j+1}$. Coefficients $u,v$ define the first component
$\rho(vq)x$ and the tail projections of $\rho(up_0)x$. The map is linear
before any Bezout equation is imposed.

Source: derived here.
-/
def finiteKernelStep {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S) :
    kernel ρ (∏ i, p i) →ₗ[R] ((i : Fin (n + 1)) → kernel ρ (p i)) where
  toFun ξ := Fin.cons
    (primaryLeft ρ (p 0) (∏ j : Fin n, p j.succ) v (successorKernelInput ρ p ξ))
    (finiteKernelEquiv ρ (fun j : Fin n => p j.succ) (pairwise_tail p h)
      (primaryRight ρ (p 0) (∏ j : Fin n, p j.succ) u (successorKernelInput ρ p ξ)))
  map_add' ξ η := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, map_add, Pi.add_apply]
    · simp only [Fin.cons_succ, map_add, Pi.add_apply]
  map_smul' a ξ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, map_smul, Pi.smul_apply]
    · simp only [Fin.cons_succ, map_smul, Pi.smul_apply]

/-- **The first recursive primary component is the original Bezout projection.**
For a representation $\rho$, pairwise-coprime labels and coefficients $u,v$,
the first component of the recursive map is $\rho(vq)x$, where
$q=\prod_j p_{j+1}$.

Source: derived here.
-/
@[simp] theorem finiteKernelStep_zero {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (ξ : kernel ρ (∏ i, p i)) :
    finiteKernelStep ρ p h u v ξ 0 =
      primaryLeft ρ (p 0) (∏ j : Fin n, p j.succ) v (successorKernelInput ρ p ξ) := rfl

/-- **The recursive tail consists of the original tail primary projections.**
For a representation $\rho$, pairwise-coprime labels and coefficients $u,v$,
the successor components are the canonical tail projections of $\rho(up_0)x$.

Source: derived here.
-/
@[simp] theorem finiteKernelStep_succ {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (ξ : kernel ρ (∏ i, p i)) (j : Fin n) :
    finiteKernelStep ρ p h u v ξ j.succ =
      finiteKernelEquiv ρ (fun k : Fin n => p k.succ) (pairwise_tail p h)
        (primaryRight ρ (p 0) (∏ k : Fin n, p k.succ) u
          (successorKernelInput ρ p ξ)) j := rfl

/-- **Recursive Bezout primary projection followed by addition is the identity.**
For a representation $\rho$, pairwise-coprime labels and $up_0+vq=1$, where
$q=\prod_j p_{j+1}$, adding the computed finite components returns the original
product-kernel element.

Source: derived here.
-/
theorem finiteKernelJoin_step {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (huv : u * p 0 + v * (∏ j : Fin n, p j.succ) = 1)
    (ξ : kernel ρ (∏ i, p i)) :
    finiteKernelJoin ρ p (finiteKernelStep ρ p h u v ξ) = ξ := by
  apply Subtype.ext
  rw [finiteKernelJoin_succ_val]
  simp only [finiteKernelStep_zero, finiteKernelStep_succ, finiteKernelJoin_equiv]
  have hval := congrArg
    (fun z : kernel ρ (p 0 * ∏ j : Fin n, p j.succ) => (z : M))
    (kernelJoin_kernelMap ρ (p 0) (∏ j : Fin n, p j.succ) u v huv
      (successorKernelInput ρ p ξ))
  exact hval

/-- **Recursive projection recovers the original finite primary components.**
For a representation $\rho$, pairwise-coprime labels and a Bezout identity
between the first label and the tail product, projecting an original finite
sum returns every original summand.

Source: derived here.
-/
theorem finiteKernelStep_join {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (huv : u * p 0 + v * (∏ j : Fin n, p j.succ) = 1)
    (ξ : (i : Fin (n + 1)) → kernel ρ (p i)) :
    finiteKernelStep ρ p h u v (finiteKernelJoin ρ p ξ) = ξ := by
  apply finiteKernelJoin_injective ρ p h
  exact finiteKernelJoin_step ρ p h u v huv (finiteKernelJoin ρ p ξ)

/-- **Every recursive Bezout formula computes the canonical finite projections.**
For a representation $\rho$, pairwise-coprime labels and $up_0+vq=1$, the
canonical finite primary equivalence equals the computed recursive map.
Thus the finite decomposition is independent of these Bezout coefficients.

Source: derived here.
-/
theorem finiteKernelEquiv_step {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (huv : u * p 0 + v * (∏ j : Fin n, p j.succ) = 1)
    (ξ : kernel ρ (∏ i, p i)) :
    finiteKernelEquiv ρ p h ξ = finiteKernelStep ρ p h u v ξ := by
  apply finiteKernelJoin_injective ρ p h
  rw [finiteKernelJoin_equiv, finiteKernelJoin_step ρ p h u v huv]

end LinearMap.CoprimeOperators

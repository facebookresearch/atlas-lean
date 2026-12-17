/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorKernel
public import Mathlib.LinearAlgebra.Prod

/-!
# Actual linear equivalences between coprime primary kernels

For a module $M$ over a possibly noncommutative ring $R$ and a commutative-ring
representation $\rho:S\to\operatorname{End}_R(M)$, a Bezout identity $up+vq=1$
gives computed maps between $K_{pq}$ and $K_p\times K_q$. The inverse is the
original addition of kernel elements, and both round trips hold. The canonical
equivalence is therefore independent of the chosen Bezout identity.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The first actual primary projection.** For an original representation
$\rho$ and $v\in S$, the formula $x\mapsto\rho(v)\rho(q)x$ gives an $R$-linear
map $K_{pq}\to K_p$. Membership follows from the original product-kernel law.

Source: derived here.
-/
def primaryLeft (p q v : S) : kernel ρ (p * q) →ₗ[R] kernel ρ p where
  toFun ξ := ⟨ρ v (ρ q ξ), bezout_left_mem_kernel ρ p q 0 v ξ ξ.property⟩
  map_add' ξ η := by
    apply Subtype.ext
    change ρ v (ρ q ((ξ : M) + (η : M))) = ρ v (ρ q ξ) + ρ v (ρ q η)
    simp only [map_add]
  map_smul' a ξ := by
    apply Subtype.ext
    change ρ v (ρ q (a • (ξ : M))) = a • ρ v (ρ q ξ)
    simp only [map_smul]

/-- **The second actual primary projection.** For an original representation
$\rho$ and $u\in S$, the formula $x\mapsto\rho(u)\rho(p)x$ gives an $R$-linear
map $K_{pq}\to K_q$.

Source: derived here.
-/
def primaryRight (p q u : S) : kernel ρ (p * q) →ₗ[R] kernel ρ q where
  toFun ξ := ⟨ρ u (ρ p ξ), bezout_right_mem_kernel ρ p q u 0 ξ ξ.property⟩
  map_add' ξ η := by
    apply Subtype.ext
    change ρ u (ρ p ((ξ : M) + (η : M))) = ρ u (ρ p ξ) + ρ u (ρ p η)
    simp only [map_add]
  map_smul' a ξ := by
    apply Subtype.ext
    change ρ u (ρ p (a • (ξ : M))) = a • ρ u (ρ p ξ)
    simp only [map_smul]

/-- **The computed pair of primary projections.** For a representation $\rho$
and coefficients $u,v\in S$, the two original projections define the linear
map $x\mapsto(\rho(vq)x,\rho(up)x)$ from $K_{pq}$ to $K_p\times K_q$.

Source: derived here.
-/
def kernelMap (p q u v : S) : kernel ρ (p * q) →ₗ[R] kernel ρ p × kernel ρ q :=
  (primaryLeft ρ p q v).prod (primaryRight ρ p q u)

/-- **The original addition of two primary kernel elements.** For a
representation $\rho$ of a commutative ring, $K_p\times K_q\to K_{pq}$ is the
$R$-linear map $(x,y)\mapsto x+y$.

Source: derived here.
-/
def kernelJoin (p q : S) : kernel ρ p × kernel ρ q →ₗ[R] kernel ρ (p * q) where
  toFun ξ := ⟨(ξ.1 : M) + (ξ.2 : M), by
    have hp : ρ (p * q) (ξ.1 : M) = 0 := kernel_le_mul_left ρ p q ξ.1.property
    have hq : ρ (p * q) (ξ.2 : M) = 0 := by
      rw [mul_comm p q]
      exact kernel_le_mul_left ρ q p ξ.2.property
    change ρ (p * q) ((ξ.1 : M) + (ξ.2 : M)) = 0
    rw [map_add, hp, hq, zero_add]⟩
  map_add' ξ η := by
    apply Subtype.ext
    change ((ξ.1 : M) + (η.1 : M)) + ((ξ.2 : M) + (η.2 : M)) =
      ((ξ.1 : M) + (ξ.2 : M)) + ((η.1 : M) + (η.2 : M))
    exact add_add_add_comm _ _ _ _
  map_smul' a ξ := by
    apply Subtype.ext
    change a • (ξ.1 : M) + a • (ξ.2 : M) = a • ((ξ.1 : M) + (ξ.2 : M))
    exact (smul_add _ _ _).symm

/-- **Adding the two computed primary components returns the original
product-kernel element.** For a representation $\rho$ and $up+vq=1$, addition
after the computed projection pair is the identity on $K_{pq}$.

Source: derived here.
-/
theorem kernelJoin_kernelMap (p q u v : S) (h : u * p + v * q = 1)
    (ξ : kernel ρ (p * q)) : kernelJoin ρ p q (kernelMap ρ p q u v ξ) = ξ := by
  apply Subtype.ext
  change ρ v (ρ q (ξ : M)) + ρ u (ρ p ξ) = (ξ : M)
  simpa only [add_comm] using bezout_eval ρ p q u v h (ξ : M)

/-- **Projecting a sum returns both original primary kernel elements.** For
an original representation $\rho$ and $up+vq=1$, the computed pair of primary
projections after addition is the identity on $K_p\times K_q$.

Source: derived here.
-/
theorem kernelMap_kernelJoin (p q u v : S) (h : u * p + v * q = 1)
    (ξ : kernel ρ p × kernel ρ q) : kernelMap ρ p q u v (kernelJoin ρ p q ξ) = ξ := by
  apply Prod.ext
  · apply Subtype.ext
    change ρ v (ρ q ((ξ.1 : M) + (ξ.2 : M))) = (ξ.1 : M)
    have hp : ρ p (ξ.1 : M) = 0 := ξ.1.property
    have hq : ρ q (ξ.2 : M) = 0 := ξ.2.property
    have hid := bezout_eval ρ p q u v h (ξ.1 : M)
    rw [hp, map_zero, zero_add] at hid
    simp only [map_add, hq, map_zero, hid, add_zero]
  · apply Subtype.ext
    change ρ u (ρ p ((ξ.1 : M) + (ξ.2 : M))) = (ξ.2 : M)
    have hp : ρ p (ξ.1 : M) = 0 := ξ.1.property
    have hq : ρ q (ξ.2 : M) = 0 := ξ.2.property
    have hid := bezout_eval ρ p q u v h (ξ.2 : M)
    rw [hq, map_zero, add_zero] at hid
    simp only [map_add, hp, map_zero, hid, zero_add]

/-- **The actual primary-kernel equivalence from a given Bezout identity.**
For a representation $\rho$ and $up+vq=1$, the computed projections and the
original addition map form $K_{pq}\simeq K_p\times K_q$ as $R$-modules.

Source: derived here.
-/
def kernelEquivOfBezout (p q u v : S) (h : u * p + v * q = 1) :
    kernel ρ (p * q) ≃ₗ[R] kernel ρ p × kernel ρ q where
  toLinearMap := kernelMap ρ p q u v
  invFun := kernelJoin ρ p q
  left_inv := kernelJoin_kernelMap ρ p q u v h
  right_inv := kernelMap_kernelJoin ρ p q u v h

/-- **Addition of coprime primary kernels is bijective.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ and coprime $p,q$, the actual addition map
$K_p\times K_q\to K_{pq}$ is bijective, by the computed Bezout projections.

Source: derived here.
-/
theorem kernelJoin_bijective (p q : S) (h : IsCoprime p q) :
    Function.Bijective (kernelJoin ρ p q) := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨(kernelEquivOfBezout ρ p q u v huv).symm.injective,
    (kernelEquivOfBezout ρ p q u v huv).symm.surjective⟩

/-- **The canonical primary-kernel equivalence.** For a representation $\rho$
and coprime $p,q$, invert the actual bijective addition map. The resulting
$R$-linear equivalence is independent of any chosen Bezout coefficients.

Source: derived here.
-/
def kernelEquiv (p q : S) (h : IsCoprime p q) :
    kernel ρ (p * q) ≃ₗ[R] kernel ρ p × kernel ρ q :=
  (LinearEquiv.ofBijective (kernelJoin ρ p q) (kernelJoin_bijective ρ p q h)).symm

/-- **The inverse remains the original addition.** For a representation
$\rho$ and coprime $p,q$, the inverse of the canonical primary-kernel
equivalence is exactly $(x,y)\mapsto x+y$.

Source: derived here.
-/
@[simp] theorem kernelEquiv_symm_apply (p q : S) (h : IsCoprime p q)
    (ξ : kernel ρ p × kernel ρ q) : (kernelEquiv ρ p q h).symm ξ = kernelJoin ρ p q ξ :=
  rfl

/-- **Every Bezout identity computes the canonical primary projections.**
For a representation $\rho$, coprime $p,q$ and any $up+vq=1$, the canonical
primary-kernel equivalence has the computed original projection pair.

Source: derived here.
-/
theorem kernelEquiv_apply (p q : S) (h : IsCoprime p q) (u v : S)
    (huv : u * p + v * q = 1) (ξ : kernel ρ (p * q)) :
    kernelEquiv ρ p q h ξ = kernelMap ρ p q u v ξ := by
  apply (kernelEquiv ρ p q h).symm.injective
  rw [LinearEquiv.symm_apply_apply, kernelEquiv_symm_apply]
  exact (kernelJoin_kernelMap ρ p q u v huv ξ).symm

end LinearMap.CoprimeOperators

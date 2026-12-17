/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorNaturality
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Primary-power cutoffs of coefficient-linear operators

For an $R$-module $M$ and a commutative-ring representation
$\rho:S\to\operatorname{End}_R(M)$, increasing a power decreases its image and
increases its kernel. The original quotient projections and kernel inclusions
therefore compare all primary-power cutoffs. Chinese remainder and
primary-kernel decompositions commute with these actual cutoff maps.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The original quotient map between two power cutoffs.** For a
representation $\rho:S\to\operatorname{End}_R(M)$, $p\in S$ and $a,d\in\mathbb N$,
the identity on $M$ induces $Q_{p^{a+d}}\to Q_{p^a}$.

Source: derived here.
-/
def powerQuotientMap (p : S) (a d : ℕ) :
    quotient ρ (p ^ (a + d)) →ₗ[R] quotient ρ (p ^ a) :=
  (image ρ (p ^ (a + d))).mapQ (image ρ (p ^ a)) LinearMap.id (by
    simpa only [pow_add] using image_mul_le_left ρ (p ^ a) (p ^ d))

/-- **The original inclusion between two power kernels.** For a
representation $\rho:S\to\operatorname{End}_R(M)$, the identity on $M$ gives
$K_{p^a}\hookrightarrow K_{p^{a+d}}$ for every $a,d\in\mathbb N$.

Source: derived here.
-/
def powerKernelInclusion (p : S) (a d : ℕ) :
    kernel ρ (p ^ a) →ₗ[R] kernel ρ (p ^ (a + d)) :=
  Submodule.inclusion (by
    simpa only [pow_add] using kernel_le_mul_left ρ (p ^ a) (p ^ d))

/-- **The original quotient map between two product-power cutoffs.** For an
$R$-module $M$ and a commutative-ring representation $\rho$, increasing both
powers gives $Q_{p^{a+d}q^{b+e}}\to Q_{p^a q^b}$ by the identity on $M$.

Source: derived here.
-/
def productPowerQuotientMap (p q : S) (a b d e : ℕ) :
    quotient ρ (p ^ (a + d) * q ^ (b + e)) →ₗ[R] quotient ρ (p ^ a * q ^ b) :=
  (image ρ (p ^ (a + d) * q ^ (b + e))).mapQ
    (image ρ (p ^ a * q ^ b)) LinearMap.id (by
      have hmul : p ^ (a + d) * q ^ (b + e) = (p ^ a * q ^ b) * (p ^ d * q ^ e) := by
        rw [pow_add, pow_add]
        ring
      rw [hmul]
      exact image_mul_le_left ρ (p ^ a * q ^ b) (p ^ d * q ^ e))

/-- **The original inclusion between product-power kernels.** For a
representation $\rho:S\to\operatorname{End}_R(M)$ of a commutative ring,
$K_{p^a q^b}\hookrightarrow K_{p^{a+d}q^{b+e}}$ is the original identity on $M$.

Source: derived here.
-/
def productPowerKernelInclusion (p q : S) (a b d e : ℕ) :
    kernel ρ (p ^ a * q ^ b) →ₗ[R] kernel ρ (p ^ (a + d) * q ^ (b + e)) :=
  Submodule.inclusion (by
    have hmul : p ^ (a + d) * q ^ (b + e) = (p ^ a * q ^ b) * (p ^ d * q ^ e) := by
      rw [pow_add, pow_add]
      ring
    rw [hmul]
    exact kernel_le_mul_left ρ (p ^ a * q ^ b) (p ^ d * q ^ e))

/-- **Every primary-power quotient decomposition retains lower cutoffs.**
For a representation $\rho$, coprime $p,q$ and arbitrary natural-number powers,
the Chinese remainder equivalences commute with the actual quotient maps
from powers $a+d,b+e$ to powers $a,b$.

Source: derived here.
-/
theorem quotientEquiv_power_cutoff (p q : S) (h : IsCoprime p q)
    (a b d e : ℕ) (ξ : quotient ρ (p ^ (a + d) * q ^ (b + e))) :
    quotientEquiv ρ (p ^ a) (q ^ b) h.pow (productPowerQuotientMap ρ p q a b d e ξ) =
      (powerQuotientMap ρ p a d (quotientEquiv ρ (p ^ (a + d)) (q ^ (b + e)) h.pow ξ).1,
        powerQuotientMap ρ q b e (quotientEquiv ρ (p ^ (a + d)) (q ^ (b + e)) h.pow ξ).2) := by
  obtain ⟨x, rfl⟩ := (image ρ (p ^ (a + d) * q ^ (b + e))).mkQ_surjective ξ
  rfl

/-- **Every primary-power kernel decomposition retains larger cutoffs.**
For a representation $\rho$, coprime $p,q$ and arbitrary powers, the canonical
primary-kernel equivalences commute with the actual inclusions obtained by
increasing the powers of both factors.

Source: derived here.
-/
theorem kernelEquiv_power_cutoff (p q : S) (h : IsCoprime p q)
    (a b d e : ℕ) (ξ : kernel ρ (p ^ a * q ^ b)) :
    kernelEquiv ρ (p ^ (a + d)) (q ^ (b + e)) h.pow
        (productPowerKernelInclusion ρ p q a b d e ξ) =
      (powerKernelInclusion ρ p a d (kernelEquiv ρ (p ^ a) (q ^ b) h.pow ξ).1,
        powerKernelInclusion ρ q b e (kernelEquiv ρ (p ^ a) (q ^ b) h.pow ξ).2) := by
  apply (kernelEquiv ρ (p ^ (a + d)) (q ^ (b + e)) h.pow).symm.injective
  rw [LinearEquiv.symm_apply_apply, kernelEquiv_symm_apply]
  apply Subtype.ext
  change (ξ : M) = ((kernelEquiv ρ (p ^ a) (q ^ b) h.pow ξ).1 : M) +
    ((kernelEquiv ρ (p ^ a) (q ^ b) h.pow ξ).2 : M)
  have hh := congrArg Subtype.val
    ((kernelEquiv ρ (p ^ a) (q ^ b) h.pow).symm_apply_apply ξ)
  simpa only [kernelEquiv_symm_apply] using hh.symm

end LinearMap.CoprimeOperators

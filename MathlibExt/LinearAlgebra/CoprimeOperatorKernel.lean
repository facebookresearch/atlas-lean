/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorImage

/-!
# Primary kernels of coprime coefficient-linear operators

For a module $M$ over a possibly noncommutative ring $R$ and a commutative-ring
representation $\rho:S\to\operatorname{End}_R(M)$, a Bezout identity for $p,q$
splits the kernel of $\rho(pq)$ into the two original operator kernels. Its
components are computed from the given representation and add back to the
original element.

Source: derived here.
-/

@[expose] public section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The original kernel of an operator.** For an $R$-module $M$, a
representation $\rho:S\to\operatorname{End}_R(M)$ and $p\in S$, put
$K_p=\ker\rho(p)$.

Source: derived here.
-/
def kernel (p : S) : Submodule R M := LinearMap.ker (ρ p)

/-- **The first factor kernel lies in the product kernel.** For a
representation $\rho:S\to\operatorname{End}_R(M)$ of a commutative ring,
$K_p\subseteq K_{pq}$, since the original operators commute.

Source: derived here.
-/
theorem kernel_le_mul_left (p q : S) : kernel ρ p ≤ kernel ρ (p * q) := by
  intro x hx
  change ρ (p * q) x = 0
  change ρ p x = 0 at hx
  rw [eval_mul, eval_comm ρ p q x, hx, map_zero]

/-- **Both factor kernels lie in the product kernel.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ of a commutative ring,
$K_p+K_q\subseteq K_{pq}$.

Source: derived here.
-/
theorem kernel_sup_le_mul (p q : S) : kernel ρ p ⊔ kernel ρ q ≤ kernel ρ (p * q) := by
  refine sup_le (kernel_le_mul_left ρ p q) ?_
  simpa only [mul_comm p q] using kernel_le_mul_left ρ q p

/-- **Coprime operator kernels have zero intersection.** For an $R$-module
$M$, a representation $\rho:S\to\operatorname{End}_R(M)$ of a commutative ring
and coprime $p,q\in S$, $K_p\cap K_q=0$. The same Bezout identity annihilates an
element killed by both factors.

Source: derived here.
-/
theorem kernel_inf_eq_bot (p q : S) (h : IsCoprime p q) :
    kernel ρ p ⊓ kernel ρ q = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rcases h with ⟨u, v, huv⟩
  have hp : ρ p x = 0 := hx.1
  have hq : ρ q x = 0 := hx.2
  have hx' := bezout_eval ρ p q u v huv x
  rw [hp, hq, map_zero, map_zero, zero_add] at hx'
  exact Submodule.mem_bot.2 hx'.symm

/-- **A computed first primary component.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ and $up+vq=1$, if $\rho(pq)x=0$ then
$\rho(v)\rho(q)x\in K_p$.

Source: derived here.
-/
theorem bezout_left_mem_kernel (p q u v : S) (x : M)
    (hx : ρ (p * q) x = 0) : ρ v (ρ q x) ∈ kernel ρ p := by
  change ρ p (ρ v (ρ q x)) = 0
  rw [eval_comm ρ p v (ρ q x), ← eval_mul ρ p q x, hx, map_zero]

/-- **A computed second primary component.** For a representation
$\rho:S\to\operatorname{End}_R(M)$ and $up+vq=1$, if $\rho(pq)x=0$ then
$\rho(u)\rho(p)x\in K_q$.

Source: derived here.
-/
theorem bezout_right_mem_kernel (p q u v : S) (x : M)
    (hx : ρ (p * q) x = 0) : ρ u (ρ p x) ∈ kernel ρ q := by
  change ρ q (ρ u (ρ p x)) = 0
  rw [eval_comm ρ q u (ρ p x), ← eval_mul ρ q p x, mul_comm q p, hx, map_zero]

/-- **The product kernel is the sum of the original primary kernels.** For
an $R$-module $M$ and a representation $\rho:S\to\operatorname{End}_R(M)$ of a
commutative ring, coprime $p,q$ satisfy $K_{pq}=K_p+K_q$. A Bezout identity gives
the summands $\rho(vq)x$ and $\rho(up)x$ for each original $x\in K_{pq}$.

Source: derived here.
-/
theorem kernel_mul_eq_sup (p q : S) (h : IsCoprime p q) :
    kernel ρ (p * q) = kernel ρ p ⊔ kernel ρ q := by
  refine le_antisymm ?_ (kernel_sup_le_mul ρ p q)
  intro x hx
  rcases h with ⟨u, v, huv⟩
  have hx' : ρ (p * q) x = 0 := hx
  refine Submodule.mem_sup.2 ⟨ρ v (ρ q x), bezout_left_mem_kernel ρ p q u v x hx',
    ρ u (ρ p x), bezout_right_mem_kernel ρ p q u v x hx', ?_⟩
  simpa only [add_comm] using bezout_eval ρ p q u v huv x

end LinearMap.CoprimeOperators

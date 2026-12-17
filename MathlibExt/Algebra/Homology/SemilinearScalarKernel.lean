/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Actual semilinear maps on additive scalar kernels

For rings $R,S$ and $\sigma:R\to S$, a semilinear coefficient map
$f:M\to_\sigma N$ sends the additive scalar kernel
$\ker(a\cdot-)$ to $\ker(\sigma(a)\cdot-)$. Scalar multiplication is
the native additive endomorphism $\operatorname{smulAddHom}$, so no
centrality or module structure on its kernel is required.

The actual kernel map retains the original coefficient and has identity
and ordered composition laws. Injectivity or bijectivity is proved only
from the corresponding concrete coefficient-map conditions. No target
scalar regularity, Tor comparison, or expected kernel isomorphism is input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uT v w z

namespace SemilinearScalar

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable (σ : R →+* S) (ρ : S →+* T)
variable {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module S N]
  {P : Type z} [AddCommGroup P] [Module T P]

local instance : RingHomCompTriple σ ρ (ρ.comp σ) := ⟨rfl⟩

/-- **Actual additive scalar kernel of an original coefficient module.**

The group $K_a(M)$ is the native kernel of the actual additive scalar
endomorphism $m\mapsto am$. It is an additive subgroup for arbitrary
rings; no centrality hypothesis is needed.

Source: derived here. -/
abbrev kernel (a : R) : AddSubgroup M := (smulAddHom R M a).ker

/-- **Original coefficient criterion for the additive scalar kernel.**

An original coefficient $m$ belongs to $K_a(M)$ exactly when $am=0$.
This is the actual native additive-kernel membership equation.

Source: derived here. -/
@[simp]
theorem mem_kernel (a : R) (m : M) : m ∈ kernel (M := M) a ↔ a • m = 0 := Iff.rfl

/-- **Actual semilinear coefficient map on the original additive scalar kernels.**

The map $K_a(M)\to K_{\sigma(a)}(N)$ sends a coefficient $m$ to
$f(m)$. Membership follows from the original semilinear scalar equation
$f(am)=\sigma(a)f(m)$ and the actual source kernel condition.

Source: derived here. -/
def kernelMap (a : R) (f : M →ₛₗ[σ] N) :
    kernel (M := M) a →+ kernel (M := N) (σ a) where
  toFun m := ⟨f m.val, by
    have hm : a • m.val = 0 := m.property
    change σ a • f m.val = 0
    rw [← f.map_smulₛₗ, hm, map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero f
  map_add' m n := by apply Subtype.ext; exact map_add f m.val n.val

/-- **Original coefficient readout of the actual kernel map.**

The underlying coefficient of the actual kernel image is exactly $f(m)$.
The scalar and ring map only determine its proved target membership.

Source: derived here. -/
@[simp]
theorem kernelMap_val (a : R) (f : M →ₛₗ[σ] N) (m : kernel (M := M) a) :
    (kernelMap σ a f m : N) = f m.val := rfl

/-- **Identity law for the actual original scalar-kernel map.**

For the identity ring and coefficient maps, the native scalar-kernel map
is the identity on the same original additive kernel.

Source: derived here. -/
theorem kernelMap_id (a : R) :
    kernelMap (RingHom.id R) a (LinearMap.id : M →ₗ[R] M) = AddMonoidHom.id _ := by
  ext m
  rfl

/-- **Ordered composition law over the actual composed ring homomorphism.**

For $f:M\to_\sigma N$ and $g:N\to_\rho P$, the actual kernel map
of $g\circ f$ is the ordered composite of the two original kernel maps.
The target scalar is the original $\rho(\sigma(a))$.

Source: derived here. -/
theorem kernelMap_comp (a : R) (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) :
    kernelMap (ρ.comp σ) a (g.comp f) =
      (kernelMap ρ (σ a) g).comp (kernelMap σ a f) := by
  ext m
  rfl

/-- **Concrete coefficient injectivity implies actual kernel-map injectivity.**

If $f$ is injective on the original coefficients, its actual scalar-kernel
map is injective. No ring-map injectivity or target scalar regularity is used.

Source: derived here. -/
theorem kernelMap_injective (a : R) (f : M →ₛₗ[σ] N) (hf : Function.Injective f) :
    Function.Injective (kernelMap σ a f) := by
  intro m n h
  apply Subtype.ext
  exact hf (congrArg Subtype.val h)

/-- **Bijective coefficients give every actual target scalar-kernel preimage.**

If $f$ is bijective, choose a coefficient preimage of a target kernel
element. Injectivity and the semilinear scalar equation prove that this
preimage lies in the original source kernel.

Source: derived here. -/
theorem kernelMap_surjective_of_bijective (a : R) (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) : Function.Surjective (kernelMap σ a f) := by
  intro n
  obtain ⟨m, hm⟩ := hf.2 n.val
  have hz : a • m = 0 := hf.1 (by
    rw [f.map_smulₛₗ, hm]
    exact n.property.trans (map_zero f).symm)
  refine ⟨⟨m, hz⟩, ?_⟩
  apply Subtype.ext
  exact hm

/-- **Earned additive-kernel equivalence under bijective semilinear coefficients.**

The actual map $K_a(M)\to K_{\sigma(a)}(N)$ is an additive
isomorphism when the original coefficient map is bijective. Its forward
map is the same kernel map, with both inverse properties proved above.

Source: derived here. -/
def kernelEquivOfBijective (a : R) (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    kernel (M := M) a ≃+ kernel (M := N) (σ a) :=
  AddEquiv.ofBijective (kernelMap σ a f)
    ⟨kernelMap_injective σ a f hf.1, kernelMap_surjective_of_bijective σ a f hf⟩

/-- **Actual nonzero kernel coefficients remain nonzero under injective transport.**

For an original kernel element $m\ne0$ and injective $f$, the actual
transported kernel element is nonzero. This is a statement about the
original kernel map, not a presumed Tor isomorphism.

Source: derived here. -/
theorem kernelMap_ne_zero_of_injective (a : R) (f : M →ₛₗ[σ] N)
    (hf : Function.Injective f) (m : kernel (M := M) a) (hm : m ≠ 0) :
    kernelMap σ a f m ≠ 0 := by
  intro h
  exact hm (kernelMap_injective σ a f hf (h.trans (map_zero _).symm))

end SemilinearScalar

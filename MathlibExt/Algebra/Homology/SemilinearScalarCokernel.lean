/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SemilinearScalarKernel
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Actual semilinear maps on additive scalar cokernels

For rings $R,S$ and $\sigma:R\to S$, the actual semilinear coefficient
map $f:M\to_\sigma N$ carries $aM$ into $\sigma(a)N$. The native
quotient construction gives an actual additive map
$M/aM\to N/\sigma(a)N$, with its original representative readout.

Identity and ordered composition follow on actual quotient representatives.
The exact injectivity criterion is the original image-preimage condition,
not a presumed cokernel isomorphism. Bijective coefficient maps earn the
kernel and cokernel comparisons; no ring-map surjectivity is an input.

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

/-- **Actual additive image of the original scalar endomorphism.**

The subgroup $aM$ is the native additive range of $m\mapsto am$.
It is valid for arbitrary rings, with no centrality requirement.

Source: derived here. -/
abbrev range (a : R) : AddSubgroup M := (smulAddHom R M a).range

/-- **Actual additive cokernel of the original scalar action.**

The group $C_a(M)$ is the native quotient $M/aM$. Its relation uses
the actual original scalar image, not a chosen quotient model.

Source: derived here. -/
abbrev cokernel (a : R) := M ⧸ range (M := M) a

/-- **Original coefficient projection to the actual scalar cokernel.**

The native projection sends $m$ to its original class in $M/aM$.

Source: derived here. -/
def cokernelMk (a : R) : M →+ cokernel (M := M) a :=
  QuotientAddGroup.mk' (range (M := M) a)

/-- **Actual semilinear coefficient maps preserve original scalar images.**

For an actual semilinear $f$, every coefficient in $aM$ maps into
$\sigma(a)N$ through the original semilinear multiplication equation.

Source: derived here. -/
theorem range_le_comap (a : R) (f : M →ₛₗ[σ] N) :
    range (M := M) a ≤ (range (M := N) (σ a)).comap f.toAddMonoidHom := by
  rintro y ⟨x, hx⟩
  change f y ∈ (smulAddHom S N (σ a)).range
  refine ⟨f x, ?_⟩
  change σ a • f x = f y
  rw [← f.map_smulₛₗ]
  exact congrArg f hx

/-- **Actual native semilinear map on original additive scalar cokernels.**

The native quotient map $C_a(M)\to C_{\sigma(a)}(N)$ is induced by
$f$ and the proved original scalar-image inclusion.

Source: derived here. -/
def cokernelMap (a : R) (f : M →ₛₗ[σ] N) :
    cokernel (M := M) a →+ cokernel (M := N) (σ a) :=
  QuotientAddGroup.map (range (M := M) a) (range (M := N) (σ a))
    f.toAddMonoidHom (range_le_comap σ a f)

/-- **Original representative readout of the actual scalar-cokernel map.**

The actual quotient map sends the original class of $m$ to the original
class of $f(m)$. No transported representative is chosen separately.

Source: derived here. -/
@[simp]
theorem cokernelMap_mk (a : R) (f : M →ₛₗ[σ] N) (m : M) :
    cokernelMap σ a f (cokernelMk a m) = cokernelMk (σ a) (f m) := rfl

/-- **Identity law of the actual scalar-cokernel map.**

For identity ring and coefficient maps, the actual native quotient map
is the identity on the same original cokernel.

Source: derived here. -/
theorem cokernelMap_id (a : R) :
    cokernelMap (RingHom.id R) a (LinearMap.id : M →ₗ[R] M) = AddMonoidHom.id _ := by
  ext x
  refine Quotient.inductionOn x ?_
  intro m
  rfl

/-- **Ordered composition over the actual composed ring map.**

The native cokernel map of $g\circ f$ is the ordered composite of the
two original quotient maps, with target scalar $\rho(\sigma(a))$.

Source: derived here. -/
theorem cokernelMap_comp (a : R) (f : M →ₛₗ[σ] N) (g : N →ₛₗ[ρ] P) :
    cokernelMap (ρ.comp σ) a (g.comp f) =
      (cokernelMap ρ (σ a) g).comp (cokernelMap σ a f) := by
  ext x
  refine Quotient.inductionOn x ?_
  intro m
  rfl

/-- **Exact native injectivity criterion for scalar-cokernel transport.**

The actual cokernel map is injective exactly when every original source
coefficient mapped into $\sigma(a)N$ already lies in $aM$. This is the
native quotient-map image-preimage criterion.

Source: derived here. -/
theorem cokernelMap_injective_iff (a : R) (f : M →ₛₗ[σ] N) :
    Function.Injective (cokernelMap σ a f) ↔
      (range (M := N) (σ a)).comap f.toAddMonoidHom ≤ range (M := M) a :=
  QuotientAddGroup.map_injective_iff (range (M := M) a) (range (M := N) (σ a))
    f.toAddMonoidHom (range_le_comap σ a f)

/-- **Surjective original coefficients give actual cokernel-map surjectivity.**

If $f$ is surjective, every original target quotient class has a
coefficient preimage and hence an actual source quotient preimage.

Source: derived here. -/
theorem cokernelMap_surjective (a : R) (f : M →ₛₗ[σ] N) (hf : Function.Surjective f) :
    Function.Surjective (cokernelMap σ a f) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro n
  obtain ⟨m, hm⟩ := hf n
  exact ⟨cokernelMk a m, by rw [cokernelMap_mk, hm]⟩

/-- **Bijective original coefficients earn actual cokernel injectivity.**

For bijective $f$, an original target scalar-image witness lifts to a
source coefficient; injectivity recovers the original scalar relation.
This proves the exact native cokernel injectivity criterion.

Source: derived here. -/
theorem cokernelMap_injective_of_bijective (a : R) (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) : Function.Injective (cokernelMap σ a f) := by
  apply (cokernelMap_injective_iff σ a f).2
  rintro m ⟨n, hn⟩
  obtain ⟨x, hx⟩ := hf.2 n
  refine ⟨x, ?_⟩
  apply hf.1
  change f (a • x) = f m
  rw [f.map_smulₛₗ, hx]
  exact hn

/-- **Earned native cokernel equivalence under bijective semilinear coefficients.**

The actual scalar-cokernel map is an additive isomorphism for bijective
$f$. Its forward map is the original native quotient map, with both
injectivity and surjectivity proved from concrete coefficient properties.

Source: derived here. -/
def cokernelEquivOfBijective (a : R) (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    cokernel (M := M) a ≃+ cokernel (M := N) (σ a) :=
  AddEquiv.ofBijective (cokernelMap σ a f)
    ⟨cokernelMap_injective_of_bijective σ a f hf, cokernelMap_surjective σ a f hf.2⟩

end SemilinearScalar

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.RawMilnorObstructions
meta import Lean.Elab.Tactic.Omega

/-!
# Exactness between the two raw negative-cyclic comparison kernels

For original mixed cochains over an Abelian category with countable products, let
$g_n:H^n(N_p)\to\varprojlim H^n(P_N)$ be the original homology-cone map and
$\chi_n:H^n(\prod P_N)\to\prod H^n(P_N)$ the native product comparison.
The original completed inclusion gives $r_n:\ker(g_n)\to\ker(\chi_n)$.

The raw Roos cokernel $C_n=\operatorname{coker}(H^n(\Delta))$ maps monomorphically
to $\ker(g_{n+1})$. The sequence
$0\to C_n\to\ker(g_{n+1})\xrightarrow{r_{n+1}}\ker(\chi_{n+1})$ is exact.
It preserves both possible comparison obstructions; no epimorphy of the last map,
exact countable products, or vanishing of the native Roos term is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "T" => negativePrefixFunctor K ε p hc hs
local notation "c" => negativePrefixCone K ε p hc hs
local notation "L" => negativePrefixOriginalToProduct K ε p hc hs
local notation "D" => negativePrefixDifference K ε p hc hs
local notation "κ" n => negativePrefixRawConnecting K ε p hc hs n
local notation "κbar" n => negativePrefixRawCokernelToCohomology K ε p hc hs n
local notation "u" n => negativePrefixRawCokernelToKernel K ε p hc hs n
local notation "r" n => negativePrefixRawKernelComparison K ε p hc hs n
local notation "χ" n => negativePrefixRawHomologyComparison K ε p hc hs n
local notation "g" n => HomologicalComplex.sequentialCochainConeHomologyLimitMap T c n

local instance rawKernelExactnessHomologyLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

private theorem rawDesc_comp_inclusion_zero (n : ℤ) :
    κbar n ≫ HomologicalComplex.homologyMap L (n + 1) = 0 := by
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap D n))).1
  rw [CategoryTheory.Limits.comp_zero, ← Category.assoc,
    negativePrefixRawCokernelToCohomology_π, negativePrefixRawConnecting_comp_inclusion]

private def rawDescSequence (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (κbar n) (HomologicalComplex.homologyMap L (n + 1))
    (rawDesc_comp_inclusion_zero K ε p hc hs n)

private theorem rawDescSequence_exact (n : ℤ) : (rawDescSequence K ε p hc hs n).Exact := by
  let S := ShortComplex.mk (κ n) (HomologicalComplex.homologyMap L (n + 1))
    (negativePrefixRawConnecting_comp_inclusion K ε p hc hs n)
  let U := rawDescSequence K ε p hc hs n
  have hS : S.Exact := negativePrefixRawConnecting_inclusion_exact K ε p hc hs n
  let a := kernel.lift S.g S.f S.zero
  let b := kernel.lift U.g U.f U.zero
  haveI : Epi a := (S.exact_iff_epi_kernel_lift).1 hS
  have hπ : cokernel.π (HomologicalComplex.homologyMap D n) ≫ b = a := by
    apply (cancel_mono (kernel.ι S.g)).1
    simp only [a, b, U, rawDescSequence, Category.assoc, kernel.lift_ι,
      negativePrefixRawCokernelToCohomology_π]
  haveI : Epi b := by
    constructor
    intro X f h hfh
    apply (cancel_epi a).1
    calc
      a ≫ f = cokernel.π (HomologicalComplex.homologyMap D n) ≫ (b ≫ f) := by
        rw [← hπ, Category.assoc]
      _ = cokernel.π (HomologicalComplex.homologyMap D n) ≫ (b ≫ h) :=
        congrArg (fun z => cokernel.π (HomologicalComplex.homologyMap D n) ≫ z) hfh
      _ = a ≫ h := by rw [← hπ, Category.assoc]
  exact (U.exact_iff_epi_kernel_lift).2 (inferInstance : Epi b)

/-- **Monicity of the actual raw-cokernel map into the original limit-map kernel.**

For the original raw cokernel, $u_n:C_n\to\ker(g_{n+1})$ is monic because its
composite with the native kernel inclusion is the monic descended connecting map.
No comparison-map invertibility is needed.

Source: derived here. -/
theorem negativePrefixRawCokernelToKernel_mono (n : ℤ) : Mono (u n) := by
  letI := negativePrefixRawCokernelToCohomology_mono K ε p hc hs n
  dsimp only [negativePrefixRawCokernelToKernel]
  infer_instance

/-- **The actual raw cokernel is killed by the second comparison obstruction.**

For $u_n:C_n\to\ker(g_{n+1})$ and
$r_{n+1}:\ker(g_{n+1})\to\ker(\chi_{n+1})$, the original composite is zero.
This follows from the original raw connecting relation $H^{n+1}(L)\bar\partial_n=0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawCokernel_kernelComparison_zero (n : ℤ) : u n ≫ r (n + 1) = 0 := by
  apply (cancel_mono (kernel.ι (χ (n + 1)))).1
  rw [CategoryTheory.Limits.zero_comp, Category.assoc, negativePrefixRawKernelComparison_ι,
    ← Category.assoc, negativePrefixRawCokernelToKernel_ι,
    rawDesc_comp_inclusion_zero]

/-- **Actual short complex of the two original comparison obstructions.**

For the original raw Roos cokernel and comparison kernels, the maps form
$C_n\xrightarrow{u_n}\ker(g_{n+1})\xrightarrow{r_{n+1}}\ker(\chi_{n+1})$.
All objects and maps are the native kernels and original connecting maps.

Source: derived here. -/
def negativePrefixRawKernelSequence (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (u n) (r (n + 1))
    (negativePrefixRawCokernel_kernelComparison_zero K ε p hc hs n)

/-- **The original raw cokernel is the kernel of the second comparison map.**

For the actual kernel sequence, the native kernel fork of $r_{n+1}$ with inclusion
$u_n$ is limiting. Thus a class in $\ker(g_{n+1})$ whose original product-comparison
obstruction vanishes has a unique lift to the raw Roos cokernel.

Source: derived here. -/
def negativePrefixRawKernelSequence_fIsKernel (n : ℤ) :
    IsLimit (KernelFork.ofι (u n)
      (negativePrefixRawCokernel_kernelComparison_zero K ε p hc hs n)) := by
  letI := negativePrefixRawCokernelToKernel_mono K ε p hc hs n
  let U := rawDescSequence K ε p hc hs n
  have hU : U.Exact := rawDescSequence_exact K ε p hc hs n
  letI : Mono U.f := negativePrefixRawCokernelToCohomology_mono K ε p hc hs n
  refine KernelFork.IsLimit.ofι' (u n)
    (negativePrefixRawCokernel_kernelComparison_zero K ε p hc hs n) ?_
  intro X x hx
  have hz : (x ≫ kernel.ι (g (n + 1))) ≫ HomologicalComplex.homologyMap L (n + 1) = 0 := by
    have h := congrArg (fun f => f ≫ kernel.ι (χ (n + 1))) hx
    simpa only [Category.assoc, negativePrefixRawKernelComparison_ι,
      CategoryTheory.Limits.zero_comp] using h
  let y := hU.lift (x ≫ kernel.ι (g (n + 1))) hz
  refine ⟨y, ?_⟩
  apply (cancel_mono (kernel.ι (g (n + 1)))).1
  rw [Category.assoc, negativePrefixRawCokernelToKernel_ι]
  exact hU.lift_f _ _

/-- **Exactness of the original raw-cokernel and comparison-kernel sequence.**

For the original mixed cochains, the sequence
$0\to C_n\to\ker(g_{n+1})\to\ker(\chi_{n+1})$ is exact. The last map is not
asserted to be epic, and neither comparison kernel is assumed to vanish.

Source: derived here. -/
theorem negativePrefixRawKernelSequence_exact (n : ℤ) :
    (negativePrefixRawKernelSequence K ε p hc hs n).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (negativePrefixRawKernelSequence_fIsKernel K ε p hc hs n)

end CochainComplex.NegativeCyclic

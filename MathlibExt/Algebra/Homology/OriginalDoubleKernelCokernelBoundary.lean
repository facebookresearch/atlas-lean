/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleShortExactCoefficientDiagram
public import MathlibExt.Algebra.Homology.DoubleOriginalArrowKernelCokernelReadout
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# Actual native kernel-to-cokernel boundary of original coefficient rows

Two original short exact rows and their actual coefficient diagram
produce a native short exact row of integer doubles. Its native
degree-zero/one connecting map, transported through the constructed
kernel/cokernel charts, gives an actual boundary
ker(f₃) → coker(f₁). The original outer maps annihilate it,
and native long exactness gives exactness at the kernel endpoint.
No expected connecting map or outcome square is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ : ShortComplex C}

/-- **Actual kernel-to-cokernel boundary of original short exact coefficient rows.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix abelian $C$, original short complexes $S_0,S_1$, an actual morphism
$\psi:S_0\to S_1$, and short exactness proofs $h_0,h_1$ for the two rows.
Let $f_i=\psi.\tau_i$ be their original component arrows.
The actual native double-row connecting map gives
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$
through the constructed native degree-zero and degree-one homology charts.

Source: derived here.
-/
def originalDoubleKernelCokernelBoundary (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) : kernel ψ.τ₃ ⟶ cokernel ψ.τ₁ :=
  (doubleHomologyZeroKernel ψ.τ₃).inv ≫
    (originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁).δ (0 : ℤ) 1
      (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ≫
    (doubleHomologyOneCokernel ψ.τ₁).hom

/-- **The actual boundary retains its native homology connecting-map characteristic.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,\psi,h_0,h_1,f_i$ as above, with $\zeta_i^0,\zeta_i^1$ the native charts.
Then $\zeta_3^0;\partial_\psi=\delta_{\operatorname{doubleRow}\psi}^{0,1};\zeta_1^1$,
with the original chosen kernel and cokernel objects retained.

Source: derived here.
-/
@[reassoc]
theorem originalDoubleKernelCokernelBoundary_chart (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    (doubleHomologyZeroKernel ψ.τ₃).hom ≫ originalDoubleKernelCokernelBoundary ψ h₀ h₁ =
      (originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁).δ (0 : ℤ) 1
          (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ≫
        (doubleHomologyOneCokernel ψ.τ₁).hom := by
  simp only [originalDoubleKernelCokernelBoundary, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The original kernel map preceding the actual boundary has zero composite.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,\psi,h_0,h_1,f_i$ as above. The original native map
$K(g_0,g_1):\operatorname{ker}f_2\to\operatorname{ker}f_3$
satisfies $K(g_0,g_1);\partial_\psi=0$ by actual native connecting-map exactness.

Source: derived here.
-/
theorem originalKernelMap_comp_doubleBoundary (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃ ≫
      originalDoubleKernelCokernelBoundary ψ h₀ h₁ = 0 := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  have hg := doubleHomologyZeroKernel_naturality
    (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃)
  rw [doubleOriginalArrowMap_read_kernel] at hg
  apply (cancel_epi (doubleHomologyZeroKernel ψ.τ₂).hom).1
  rw [Category.comp_zero]
  calc
    _ = (homologyMap S.g 0 ≫ (doubleHomologyZeroKernel ψ.τ₃).hom) ≫
        originalDoubleKernelCokernelBoundary ψ h₀ h₁ := by
      simpa only [S, originalDoubleShortComplexOfHom, Category.assoc] using
        congrArg (fun q => q ≫ originalDoubleKernelCokernelBoundary ψ h₀ h₁) hg.symm
    _ = homologyMap S.g 0 ≫ (hS.δ (0 : ℤ) 1
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ≫
          (doubleHomologyOneCokernel ψ.τ₁).hom) := by
      rw [Category.assoc, originalDoubleKernelCokernelBoundary_chart]
    _ = 0 := by
      rw [← Category.assoc, hS.comp_δ, zero_comp]

/-- **The original cokernel map following the actual boundary has zero composite.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,\psi,h_0,h_1,f_i$ as above. The original native map
$L(f_0,f_1):\operatorname{coker}f_1\to\operatorname{coker}f_2$
satisfies $\partial_\psi;L(f_0,f_1)=0$ by actual native connecting-map exactness.

Source: derived here.
-/
theorem originalDoubleBoundary_comp_cokernelMap (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    originalDoubleKernelCokernelBoundary ψ h₀ h₁ ≫
      cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂ = 0 := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  have hf := doubleHomologyOneCokernel_naturality
    (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂)
  rw [doubleOriginalArrowMap_read_cokernel] at hf
  calc
    _ = (doubleHomologyZeroKernel ψ.τ₃).inv ≫
        hS.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ≫
        homologyMap S.f 1 ≫ (doubleHomologyOneCokernel ψ.τ₂).hom := by
      simpa only [S, originalDoubleShortComplexOfHom, originalDoubleKernelCokernelBoundary,
        Category.assoc] using congrArg
          (fun q => (doubleHomologyZeroKernel ψ.τ₃).inv ≫
            hS.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ≫ q) hf.symm
    _ = 0 := by
      simp only [Category.assoc, hS.δ_comp_assoc, comp_zero]

/-- **Actual exactness at the original kernel endpoint of the kernel-to-cokernel boundary.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,\psi,h_0,h_1,f_i$ as above. The original sequence
$\operatorname{ker}f_2\to\operatorname{ker}f_3\to\operatorname{coker}f_1$
is exact, with outer native kernel map and the constructed actual double-row boundary.
It is transported from native long exactness through the actual kernel/cokernel charts.

Source: derived here.
-/
theorem originalKernelDoubleBoundary_exact (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    (ShortComplex.mk (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃)
      (originalDoubleKernelCokernelBoundary ψ h₀ h₁)
      (originalKernelMap_comp_doubleBoundary ψ h₀ h₁)).Exact := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  have hg := doubleHomologyZeroKernel_naturality
    (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃)
  rw [doubleOriginalArrowMap_read_kernel] at hg
  let e :
      ShortComplex.mk (homologyMap S.g 0)
          (hS.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
          (hS.comp_δ 0 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≅
        ShortComplex.mk (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃)
          (originalDoubleKernelCokernelBoundary ψ h₀ h₁)
          (originalKernelMap_comp_doubleBoundary ψ h₀ h₁) :=
    ShortComplex.isoMk (doubleHomologyZeroKernel ψ.τ₂) (doubleHomologyZeroKernel ψ.τ₃)
      (doubleHomologyOneCokernel ψ.τ₁)
      (by simpa only [S, originalDoubleShortComplexOfHom] using hg.symm)
      (originalDoubleKernelCokernelBoundary_chart ψ h₀ h₁)
  exact ShortComplex.exact_of_iso e
    (hS.homology_exact₃ 0 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))

/-- **Actual exactness at the original cokernel endpoint of the kernel-to-cokernel boundary.**
Local data: $C$ is abelian, $S_0,S_1$ are original short complexes and $\psi:S_0\to S_1$.
Put $f_i=\psi.\tau_i$; native double-row exactness and the actual charts give
$\partial_\psi:\operatorname{ker}f_3\to\operatorname{coker}f_1$ from native degree-$0,1$ connecting.
All outer maps are native original row maps; $h_0,h_1$ are short exactness proofs only when
supplied.

Fix $C,\psi,h_0,h_1,f_i$ as above. The original native sequence
$\operatorname{ker}f_3\to\operatorname{coker}f_1\to\operatorname{coker}f_2$
is exact, with the actual double-row boundary and original native cokernel map.
Native long exactness and the actual degree-zero/one charts earn this result.

Source: derived here.
-/
theorem originalDoubleBoundaryCokernel_exact (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    (ShortComplex.mk (originalDoubleKernelCokernelBoundary ψ h₀ h₁)
      (cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂)
      (originalDoubleBoundary_comp_cokernelMap ψ h₀ h₁)).Exact := by
  let S := originalDoubleShortComplexOfHom ψ
  let hS := originalDoubleShortComplexOfHom_shortExact ψ h₀ h₁
  have hf := doubleHomologyOneCokernel_naturality
    (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂)
  rw [doubleOriginalArrowMap_read_cokernel] at hf
  let e :
      ShortComplex.mk
          (hS.δ (0 : ℤ) 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
          (homologyMap S.f 1)
          (hS.δ_comp 0 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≅
        ShortComplex.mk (originalDoubleKernelCokernelBoundary ψ h₀ h₁)
          (cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂)
          (originalDoubleBoundary_comp_cokernelMap ψ h₀ h₁) :=
    ShortComplex.isoMk (doubleHomologyZeroKernel ψ.τ₃)
      (doubleHomologyOneCokernel ψ.τ₁) (doubleHomologyOneCokernel ψ.τ₂)
      (originalDoubleKernelCokernelBoundary_chart ψ h₀ h₁)
      (by simpa only [S, originalDoubleShortComplexOfHom] using hf.symm)
  exact ShortComplex.exact_of_iso e
    (hS.homology_exact₁ 0 1 (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))

end HomologicalComplex

/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.OriginalArrowKernelCokernelFunctorComparisons
public import MathlibExtTest.Algebra.Homology.DoubleModTwoTensorHomotopyControls
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalModTwoCoefficientControl
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Actual nonflat native original-arrow kernel comparison failure

For the original injective integer doubling morphism, mod-two native
tensor-left has zero image differential. The native kernel comparison
therefore maps a zero source object to a kernel containing a genuine
nonzero tensor word. Its image in the original target tensor module is
zero while that word is nonzero, proving non-surjectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OriginalArrowTensorKernelComparisonFailure

open DoubleIntegerThreeHomotopyControls (Z twice)
open DoubleModTwoTensorHomotopyControls (T T_twice_zero)
open CofinalModTwoCoefficientControl (tensorWord tensorWord_nonzero)

/-- **The actual original integer doubling map is monic.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $d=2:\mathbb Z\to\mathbb Z$.
The actual native map is monic by the original integer cancellation law.

Source: derived here.
-/
instance twice_mono : Mono twice := by
  rw [ConcreteCategory.mono_iff_injective]
  intro x y h
  simp only [DoubleIntegerThreeHomotopyControls.twice, ModuleCat.hom_nsmul,
    ModuleCat.hom_id, LinearMap.nsmul_apply, LinearMap.id_apply] at h
  omega

/-- **The actual original doubling kernel is zero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

Fix $C,Z,d$ as above. Since the original doubling map is monic,
the actual native object $\operatorname{ker}(d)$ is zero.

Source: derived here.
-/
theorem twice_kernel_isZero : IsZero (kernel twice) := isZero_kernel_of_mono twice

/-- **The actual native tensor image of the original kernel inclusion is zero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

Fix $C,Z,d$ as above and the native tensor functor $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$.
The actual original kernel inclusion is zero, and so $T(\iota_d)=0$.

Source: derived here.
-/
theorem T_original_kernel_inclusion_zero : T.map (kernel.ι twice) = 0 := by
  have h : kernel.ι twice = 0 := twice_kernel_isZero.eq_of_src _ _
  rw [h, T.map_zero]

/-- **The actual mapped doubling kernel has its native zero-kernel Iso.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

Fix the actual mod-two tensor functor $T$ and original doubling map $d$.
The proved equality $T(d)=0$ and native zero-kernel Iso construct
$\operatorname{ker}(T(d))\cong T(\mathbb Z)$ with no expected comparison Iso premise.

Source: derived here.
-/
def mappedKernelIso : kernel (T.map twice) ≅ T.obj Z :=
  kernelIsoOfEq T_twice_zero ≪≫ kernelZeroIsoSource

/-- **The actual mapped doubling kernel Iso has the original native inclusion.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

For the constructed $e:\operatorname{ker}(T(d))\cong T(\mathbb Z)$,
the actual forward map is $\iota_{T(d)}$ by native transport and zero-kernel characteristics.

Source: derived here.
-/
theorem mappedKernelIso_hom : mappedKernelIso.hom = kernel.ι (T.map twice) := by
  rw [mappedKernelIso, Iso.trans_hom, kernelZeroIsoSource_hom,
    kernelIsoOfEq_hom_comp_ι]

/-- **The genuine original tensor word lifts to the native mapped doubling kernel.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

Fix the actual tensor functor $T$, original $d=2$, and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
The constructed word is $e^{-1}(w)$ in $\operatorname{ker}(T(d))$.

Source: derived here.
-/
def mappedKernelWord : kernel (T.map twice) := mappedKernelIso.inv.hom tensorWord

/-- **The actual mapped kernel word has the original nonzero tensor inclusion.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

For the original tensor word $w$ and constructed kernel word $z$,
the native inclusion satisfies $\iota_{T(d)}(z)=w$.

Source: derived here.
-/
theorem mappedKernelWord_inclusion :
    (kernel.ι (T.map twice)).hom mappedKernelWord = tensorWord := by
  have h := congrArg (fun q => q.hom tensorWord) mappedKernelIso.inv_hom_id
  simpa only [mappedKernelWord, ModuleCat.hom_comp, LinearMap.comp_apply,
    mappedKernelIso_hom, ModuleCat.hom_id, LinearMap.id_apply] using h

/-- **The actual native tensor kernel comparison is not surjective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $Z=\mathbb Z$ and $d=2$.
The native tensor functor is $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$, with $T(d)=0$ proved,
and $w=\overline1\otimes1\ne0$ is the original tensor word in $T(Z)$.

Fix $C,Z,d,T,w,z$ as above. The original native comparison
$\kappa:\,T(\operatorname{ker}d)\to\operatorname{ker}(T(d))$ is not surjective:
every included image is $T(\iota_d)=0$, while $z$ includes to the genuine nonzero word $w$.
No assumed failure or exactness hypothesis is used.

Source: derived here.
-/
theorem actual_kernel_comparison_not_surjective :
    ¬ Function.Surjective (kernelComparison twice T).hom := by
  intro hs
  obtain ⟨x, hx⟩ := hs mappedKernelWord
  have h := congrArg (fun q => q.hom x) (kernelComparison_comp_ι twice T)
  have hz : (kernel.ι (T.map twice)).hom ((kernelComparison twice T).hom x) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      T_original_kernel_inclusion_zero, ModuleCat.hom_zero, LinearMap.zero_apply] using h
  rw [hx, mappedKernelWord_inclusion] at hz
  exact tensorWord_nonzero hz

end OriginalArrowTensorKernelComparisonFailure

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyKernelComparison
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The connecting obstruction to homology of a kernel

For an epimorphism f : K ⟶ L of complexes, the sequence
0 ⟶ ker f ⟶ K ⟶ L ⟶ 0 is short exact. Its long exact homology sequence
shows that Hⁿ(ker f) ⟶ ker(Hⁿ f) is epimorphic. For adjacent degrees m
and n, the image of Hᵐ(L) ⟶ Hⁿ(ker f) is the kernel of this comparison.
Thus the comparison is invertible precisely when that connecting
morphism is zero. Exactness of the homology functor is not required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.KernelConnectingObstruction

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type*} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- The kernel sequence ker f ⟶ K ⟶ L of a complex map. -/
def sequence (f : K ⟶ L) : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (kernel.ι f) f (kernel.condition f)

/-- An epimorphic complex map gives a short exact kernel sequence. -/
def shortExact (f : K ⟶ L) [Epi f] : (sequence f).ShortExact where
  mono_f := inferInstance
  epi_g := inferInstance
  exact := (sequence f).exact_of_f_is_kernel (kernelIsKernel f)

/-- Degreewise epimorphy implies epimorphy of a complex map. -/
theorem epi_of_degreewise (f : K ⟶ L) (hf : ∀ i, Epi (f.f i)) : Epi f := epi_of_epi_f f hf

variable (f : K ⟶ L) [Epi f]

/-- The connecting morphism from homology of L to homology of ker f for the short exact kernel
sequence. -/
def connecting (m n : I) (hmn : c.Rel m n) : L.homology m ⟶ (kernel f).homology n :=
  (shortExact f).δ m n hmn

/-- Long exactness makes Hⁿ(ker f) ⟶ ker(Hⁿ f) epimorphic. -/
instance comparison_epi (n : I) : Epi (homologyKernelComparison f n) :=
  ((shortExact f).homology_exact₂ n).epi_kernelLift

/-- Every connecting class lies in the kernel of the kernel comparison. -/
@[reassoc (attr := simp)]
theorem connecting_comp_comparison (m n : I) (hmn : c.Rel m n) :
    connecting f m n hmn ≫ homologyKernelComparison f n = 0 := by
  apply (cancel_mono (kernel.ι (homologyMap f n))).mp
  rw [zero_comp, Category.assoc, homologyKernelComparison_ι]
  exact (shortExact f).δ_comp m n hmn

/-- The connecting morphism followed by the canonical kernel comparison. -/
def obstructionSequence (m n : I) (hmn : c.Rel m n) : ShortComplex C :=
  ShortComplex.mk (connecting f m n hmn) (homologyKernelComparison f n)
    (connecting_comp_comparison f m n hmn)

/-- The connecting image is exactly the kernel of comparison. -/
theorem obstruction_exact (m n : I) (hmn : c.Rel m n) :
    (obstructionSequence f m n hmn).Exact := by
  let S₂ : ShortComplex C := ShortComplex.mk
    (connecting f m n hmn) (homologyMap (kernel.ι f) n) ((shortExact f).δ_comp m n hmn)
  let φ : obstructionSequence f m n hmn ⟶ S₂ := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := kernel.ι (homologyMap f n)
    comm₁₂ := by simp
    comm₂₃ := by simpa only [Category.id_comp] using (homologyKernelComparison_ι f n).symm }
  letI : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  letI : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  letI : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  apply (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
  exact (shortExact f).homology_exact₁ m n hmn

/-- Injectivity of comparison is equivalent to vanishing of the connecting obstruction. -/
theorem comparison_mono_iff (m n : I) (hmn : c.Rel m n) :
    Mono (homologyKernelComparison f n) ↔ connecting f m n hmn = 0 :=
  (obstruction_exact f m n hmn).mono_g_iff

/-- Vanishing of the connecting morphism makes the kernel comparison an isomorphism. -/
theorem comparison_isIso_of_connecting_zero (m n : I) (hmn : c.Rel m n)
    (hδ : connecting f m n hmn = 0) : IsIso (homologyKernelComparison f n) := by
  letI : Mono (homologyKernelComparison f n) := (comparison_mono_iff f m n hmn).mpr hδ
  exact isIso_of_mono_of_epi (homologyKernelComparison f n)

/-- The obstruction vanishes whenever the comparison is invertible. -/
theorem connecting_zero_of_comparison_isIso (m n : I) (hmn : c.Rel m n)
    [IsIso (homologyKernelComparison f n)] : connecting f m n hmn = 0 :=
  (comparison_mono_iff f m n hmn).mp inferInstance

/-- Squares of epimorphic complex maps induce the kernel-sequence map. -/
def sequenceMap {K' L' : HomologicalComplex C c} (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g) : sequence f ⟶ sequence g := {
  τ₁ := kernel.map f g a b w
  τ₂ := a
  τ₃ := b
  comm₁₂ := by simpa only [sequence] using (kernel.lift_ι _ _ _)
  comm₂₃ := w.symm }

/-- The connecting obstruction is natural for maps of the kernel sequences. -/
@[reassoc]
theorem connecting_naturality {K' L' : HomologicalComplex C c} (g : K' ⟶ L') [Epi g]
    (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g)
    (m n : I) (hmn : c.Rel m n) :
    connecting f m n hmn ≫ homologyMap (kernel.map f g a b w) n =
      homologyMap b m ≫ connecting g m n hmn :=
  HomologicalComplex.HomologySequence.δ_naturality (sequenceMap f g a b w)
    (shortExact f) (shortExact g) m n hmn

end HomologicalComplex.KernelConnectingObstruction

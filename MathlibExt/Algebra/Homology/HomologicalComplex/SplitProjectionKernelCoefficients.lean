/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitNativeHomologyCoefficients
public import MathlibExt.Algebra.Homology.ShortComplex.SplitPairCoefficientPreservation

/-!
# The actual splitting-projection kernel under additive coefficients

Let \(K\) have splitting \(s\) in abelian \(C\), and let
\(p_s:K\to H^0K\) be the existing native homology projection. Its original
section \(j_s\) splits the native kernel sequence of \(p_s\). The actual
kernel retraction is the lift of \(1-j_sp_s\).

For additive \(F:C\to D\), the native preservation comparison followed
by the kernel map of \((1,\kappa_{F,s})\) gives
\(F(\ker p_s)\cong\ker p_{F(s)}\). The original kernel inclusions and
coefficient transformations characterize this isomorphism. All kernels here
are kernels in the native category of complexes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K : HomologicalComplex C c}

/-- **The original splitting section splits the actual projection-kernel sequence.**
For abelian \(C\), arbitrary-shape \(K\), and native splitting \(s\), the
kernel lift of \(1-j_sp_s\), together with \(j_s\), splits the original
native sequence \(\ker p_s\to K\xrightarrow{p_s}H^0K\).

Source: derived here. -/
def nativeProjectionKernelSequenceSplitting (s : Splitting K) :
    (ShortComplex.kernelSequence s.homologyProjection).Splitting where
  r := kernel.lift s.homologyProjection (𝟙 K - s.homologyProjection ≫ s.homologyInclusion)
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
      homologyInclusion_homologyProjection, Category.comp_id, sub_self])
  s := s.homologyInclusion
  f_r := by
    apply (cancel_mono (kernel.ι s.homologyProjection)).mp
    rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, kernel.condition, zero_comp, sub_zero, Category.id_comp]
  s_g := s.homologyInclusion_homologyProjection
  id := by
    change kernel.lift s.homologyProjection _ _ ≫ kernel.ι s.homologyProjection +
      s.homologyProjection ≫ s.homologyInclusion = 𝟙 K
    rw [kernel.lift_ι, sub_add_cancel]

/-- **Additive coefficients preserve the individual native projection kernel.**
For abelian \(C,D\), arbitrary \(K,s\), and additive \(F:C\to D\), the
induced native complex functor preserves the actual kernel diagram of
\(p_s\). The original splitting section earns the certificate.

Source: derived here. -/
theorem preservesKernel_nativeProjection (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    PreservesLimit (parallelPair s.homologyProjection 0) (F.mapHomologicalComplex c) :=
  s.nativeProjectionKernelSequenceSplitting.preservesKernel_of_splitPair _

private theorem nativeProjectionCoefficient_square (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (F.mapHomologicalComplex c).map s.homologyProjection ≫
        (s.nativeHomologyCoefficientComplexIso F).hom =
      (𝟙 ((F.mapHomologicalComplex c).obj K)) ≫ (s.map F).homologyProjection := by
  rw [Category.id_comp, nativeHomologyCoefficientComplexIso_projection]

/-- **The actual projection kernel has its native additive coefficient iso.**
Let \(C,D\) be abelian, \(K\) have arbitrary shape and splitting \(s\),
and let \(F:C\to D\) be additive. Native kernel preservation and the
actual square \((1,\kappa_{F,s})\) give
\(F(\ker p_s)\cong\ker p_{F(s)}\), without a global exactness premise.

Source: derived here. -/
def nativeProjectionKernelCoefficientIso (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).obj (kernel s.homologyProjection) ≅
      kernel (s.map F).homologyProjection := by
  letI := s.preservesKernel_nativeProjection F
  exact PreservesKernel.iso (F.mapHomologicalComplex c) s.homologyProjection ≪≫
    asIso (kernel.map ((F.mapHomologicalComplex c).map s.homologyProjection)
      (s.map F).homologyProjection (𝟙 _) (s.nativeHomologyCoefficientComplexIso F).hom
      (nativeProjectionCoefficient_square s F))

/-- **The forward coefficient iso preserves the original native kernel inclusion.**
For actual \(K,s,F\) in abelian \(C,D\),
\(\iota_{p_{F(s)}}\theta_{F,s}=F(\iota_{p_s})\). Both sides are maps
of the original native complexes; no substitute kernel is used.

Source: derived here. -/
@[reassoc]
theorem nativeProjectionKernelCoefficientIso_ι (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (s.nativeProjectionKernelCoefficientIso F).hom ≫ kernel.ι (s.map F).homologyProjection =
      (F.mapHomologicalComplex c).map (kernel.ι s.homologyProjection) := by
  letI := s.preservesKernel_nativeProjection F
  rw [nativeProjectionKernelCoefficientIso, Iso.trans_hom, asIso_hom, Category.assoc,
    kernel.lift_ι, ← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
    Category.comp_id]

/-- **The inverse coefficient iso preserves the same native inclusion.**
For arbitrary \(K,s\) and additive \(F\) between abelian categories,
\(F(\iota_{p_s})\theta_{F,s}^{-1}=\iota_{p_{F(s)}}\).

Source: derived here. -/
@[reassoc]
theorem nativeProjectionKernelCoefficientIso_inv_ι (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (s.nativeProjectionKernelCoefficientIso F).inv ≫
        (F.mapHomologicalComplex c).map (kernel.ι s.homologyProjection) =
      kernel.ι (s.map F).homologyProjection := by
  rw [← nativeProjectionKernelCoefficientIso_ι s F, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **Arbitrary coefficients preserve the actual projection-kernel chart.**
For abelian \(C,D\), arbitrary \(K,s\), additive \(F,G:C\to D\), and
any \(\tau:F\to G\), the original native map \(\tau_K\) and its native
homology map induce the actual kernel map. It commutes with
\(\theta_{F,s},\theta_{G,s}\) and the native coefficient map on \(\ker p_s\).

Source: derived here. -/
theorem nativeProjectionKernelCoefficientIso_coefficient_naturality
    (s : Splitting K) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (s.nativeProjectionKernelCoefficientIso F).hom ≫
        kernel.map (s.map F).homologyProjection (s.map G).homologyProjection
          ((NatTrans.mapHomologicalComplex τ c).app K)
          (homologyZeroComplexMap ((NatTrans.mapHomologicalComplex τ c).app K))
          (nativeHomologyProjection_coefficient_naturality s F G τ) =
      (NatTrans.mapHomologicalComplex τ c).app (kernel s.homologyProjection) ≫
        (s.nativeProjectionKernelCoefficientIso G).hom := by
  apply (cancel_mono (kernel.ι (s.map G).homologyProjection)).mp
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc, nativeProjectionKernelCoefficientIso_ι,
    Category.assoc, nativeProjectionKernelCoefficientIso_ι]
  exact NatTrans.mapHomologicalComplex_naturality τ (kernel.ι s.homologyProjection)

/-- **The inverse projection-kernel charts retain the coefficient square.**
With the same actual \(K,s\), additive \(F,G\), and arbitrary \(\tau\),
the native kernel map and the coefficient map of \(\ker p_s\) commute with
\(\theta_{F,s}^{-1},\theta_{G,s}^{-1}\).

Source: derived here. -/
theorem nativeProjectionKernelCoefficientIso_coefficient_inv_naturality
    (s : Splitting K) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    kernel.map (s.map F).homologyProjection (s.map G).homologyProjection
        ((NatTrans.mapHomologicalComplex τ c).app K)
        (homologyZeroComplexMap ((NatTrans.mapHomologicalComplex τ c).app K))
        (nativeHomologyProjection_coefficient_naturality s F G τ) ≫
          (s.nativeProjectionKernelCoefficientIso G).inv =
      (s.nativeProjectionKernelCoefficientIso F).inv ≫
        (NatTrans.mapHomologicalComplex τ c).app (kernel s.homologyProjection) := by
  apply (cancel_epi (s.nativeProjectionKernelCoefficientIso F).hom).mp
  rw [← Category.assoc, nativeProjectionKernelCoefficientIso_coefficient_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

end HomologicalComplex.Splitting

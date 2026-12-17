/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectionKernelCoefficients
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The original complementary image is the splitting-projection kernel

For a complex \(K\) with actual splitting \(s\), use the original native
projection \(p_s\) and inclusion \(j_s\). The complementary chain map
\(b_s=1-j_sp_s\) satisfies \(p_sb_s=0\). Its image is canonically the
chosen kernel of the original projection.

The kernel sequence's actual retraction makes the boundary lift epic, hence
the complementary pair is exact. For additive coefficients, the existing
projection-kernel comparison transports this actual image. The construction
does not assert that the functor preserves every categorical image.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K : HomologicalComplex C c}

/-- **The original complementary chain map.** For abelian \(C\), arbitrary
shape \(c\), \(K\), and native splitting \(s\), define
\(b_s=1_K-j_s\circ p_s\) from the existing native homology projection and inclusion.

Source: derived here. -/
abbrev nativeProjectionComplement (s : Splitting K) : K ⟶ K :=
  𝟙 K - s.homologyProjection ≫ s.homologyInclusion

/-- **The original homology projection kills its complementary chain map.**
For actual \(K,s\) in abelian \(C\), \(p_s\circ b_s=0\) follows from
the original section identity \(p_s\circ j_s=1\).

Source: derived here. -/
@[reassoc]
theorem nativeProjectionComplement_projection (s : Splitting K) :
    s.nativeProjectionComplement ≫ s.homologyProjection = 0 := by
  rw [nativeProjectionComplement, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, homologyInclusion_homologyProjection, Category.comp_id, sub_self]

/-- **The original complementary pair is exact.** For a shape-\(c\) complex
\(K\) in abelian \(C\) with actual splitting \(s\), the native pair
\(K\xrightarrow{b_s}K\xrightarrow{p_s}H^0K\) is exact. Its kernel lift
is the original retraction from the actual splitting-projection kernel sequence.

Source: derived here. -/
theorem nativeProjectionComplement_exact (s : Splitting K) :
    (ShortComplex.mk s.nativeProjectionComplement s.homologyProjection
      s.nativeProjectionComplement_projection).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  let t := s.nativeProjectionKernelSequenceSplitting
  letI : IsSplitEpi t.r := IsSplitEpi.mk' (kernel.ι s.homologyProjection) t.f_r
  change Epi t.r
  infer_instance

/-- **The actual complementary image is the chosen projection kernel.** For
abelian \(C\), arbitrary \(K,s\), the native limiting image fork of
\((b_s,p_s)\) gives \(\operatorname{im}b_s\cong\ker p_s\). Both objects
are the original categorical image and chosen kernel in the native complex category.

Source: derived here. -/
def nativeProjectionComplementImageKernelIso (s : Splitting K) :
    image s.nativeProjectionComplement ≅ kernel s.homologyProjection :=
  s.nativeProjectionComplement_exact.isLimitImage'.conePointUniqueUpToIso
    (kernelIsKernel s.homologyProjection)

/-- **The complementary-image iso preserves the original inclusion.** For
actual \(K,s\), its forward map composes with \(\iota_{p_s}\) to the
native image inclusion of \(b_s\).

Source: derived here. -/
@[reassoc]
theorem nativeProjectionComplementImageKernelIso_hom_ι (s : Splitting K) :
    s.nativeProjectionComplementImageKernelIso.hom ≫ kernel.ι s.homologyProjection =
      image.ι s.nativeProjectionComplement :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- **The inverse complementary-image iso preserves the same inclusion.**
Under the original abelian-category and splitting hypotheses, the inverse
map composes with the native image inclusion to \(\iota_{p_s}\).

Source: derived here. -/
@[reassoc]
theorem nativeProjectionComplementImageKernelIso_inv_ι (s : Splitting K) :
    s.nativeProjectionComplementImageKernelIso.inv ≫ image.ι s.nativeProjectionComplement =
      kernel.ι s.homologyProjection :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- **Additive coefficients preserve the original complementary chain map.**
For abelian \(C,D\), actual \(K,s\), and additive \(F:C\to D\), the
mapped complementary map equals \(b_{F(s)}\). The original projection and
inclusion coefficient squares prove the identity.

Source: derived here. -/
theorem nativeProjectionComplement_map (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map s.nativeProjectionComplement =
      (s.map F).nativeProjectionComplement := by
  rw [nativeProjectionComplement, nativeProjectionComplement, Functor.map_sub,
    Functor.map_id, nativeHomologyProjectionInclusion_projector,
    nativeHomologyProjectionInclusion_projector, normalizedHomologyProjector_map]

/-- **The original complementary image has an earned additive coefficient iso.**
Let \(C,D\) be abelian, \(K\) have shape \(c\) with actual splitting \(s\),
and let \(F:C\to D\) be additive. The constructed kernel comparison gives
\(F(\operatorname{im}b_s)\cong\operatorname{im}b_{F(s)}\), preserving the
original images without an assumption that \(F\) preserves all images.

Source: derived here. -/
def nativeProjectionComplementCoefficientIso (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (F.mapHomologicalComplex c).obj (image s.nativeProjectionComplement) ≅
      image (s.map F).nativeProjectionComplement :=
  (F.mapHomologicalComplex c).mapIso s.nativeProjectionComplementImageKernelIso ≪≫
    (s.nativeProjectionKernelCoefficientIso F ≪≫
      (s.map F).nativeProjectionComplementImageKernelIso.symm)

/-- **The complementary coefficient iso retains the original image inclusion.**
For actual \(K,s,F\) in abelian \(C,D\), the constructed forward map
composes with \(m_{b_{F(s)}}\) to \(F(m_{b_s})\).

Source: derived here. -/
@[reassoc]
theorem nativeProjectionComplementCoefficientIso_hom_ι (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (s.nativeProjectionComplementCoefficientIso F).hom ≫
        image.ι (s.map F).nativeProjectionComplement =
      (F.mapHomologicalComplex c).map (image.ι s.nativeProjectionComplement) := by
  change ((F.mapHomologicalComplex c).map s.nativeProjectionComplementImageKernelIso.hom ≫
      ((s.nativeProjectionKernelCoefficientIso F).hom ≫
        (s.map F).nativeProjectionComplementImageKernelIso.inv)) ≫ image.ι _ = _
  rw [Category.assoc, Category.assoc, nativeProjectionComplementImageKernelIso_inv_ι,
    nativeProjectionKernelCoefficientIso_ι, ← Functor.map_comp,
    nativeProjectionComplementImageKernelIso_hom_ι]

/-- **The inverse complementary coefficient iso has the same original inclusion.**
For arbitrary \(K,s\) and additive \(F\) between abelian categories, the
inverse comparison composes with \(F(m_{b_s})\) to \(m_{b_{F(s)}}\).

Source: derived here. -/
@[reassoc]
theorem nativeProjectionComplementCoefficientIso_inv_ι (s : Splitting K) (F : C ⥤ D)
    [F.Additive] :
    (s.nativeProjectionComplementCoefficientIso F).inv ≫
        (F.mapHomologicalComplex c).map (image.ι s.nativeProjectionComplement) =
      image.ι (s.map F).nativeProjectionComplement := by
  rw [← nativeProjectionComplementCoefficientIso_hom_ι s F, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end HomologicalComplex.Splitting

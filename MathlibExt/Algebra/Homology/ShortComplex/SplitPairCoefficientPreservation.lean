/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Individual kernel and cokernel preservation from an actual split pair

Let \(S=(A\xrightarrow fB\xrightarrow gH)\) be a short complex in an
abelian category with a given native splitting. For additive \(F:C\to D\)
between abelian categories, its native mapped splitting makes the mapped
\(f\) a kernel of \(F(g)\), and the mapped \(g\) a cokernel of \(F(f)\).

The two actual universal maps identify the native kernel and cokernel
comparisons as isomorphisms. This earns preservation of the individual
kernel and cokernel diagrams. It assumes neither exactness of \(F\) on all
short complexes nor a preservation certificate as an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] {S : ShortComplex C}

/-- **The original split pair makes the native kernel comparison invertible.**
For abelian \(C,D\), a native splitting \(s\) of \(S=(f,g)\), and additive
\(F:C\to D\), the actual comparison
\(F(\ker g)\to\ker(Fg)\) is invertible. Its proof uses the original
kernel leg \(f\) and the native mapped splitting.

Source: derived here. -/
theorem kernelComparison_isIso_of_splitPair (s : S.Splitting) (F : C ⥤ D)
    [F.Additive] : IsIso (kernelComparison S.g F) := by
  let e : S.X₁ ≅ kernel S.g := s.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)
  let eF : F.obj S.X₁ ≅ kernel (F.map S.g) :=
    (s.map F).fIsKernel.conePointUniqueUpToIso (kernelIsKernel (F.map S.g))
  have he : e.hom ≫ kernel.ι S.g = S.f :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have heF : eF.hom ≫ kernel.ι (F.map S.g) = F.map S.f :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have h : F.map e.hom ≫ kernelComparison S.g F = eF.hom := by
    apply (cancel_mono (kernel.ι (F.map S.g))).mp
    rw [Category.assoc, kernelComparison_comp_ι, ← F.map_comp, he]
    exact heF.symm
  have hf : kernelComparison S.g F = F.map e.inv ≫ eF.hom := by
    calc
      _ = (F.map e.inv ≫ F.map e.hom) ≫ kernelComparison S.g F := by
        rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
      _ = F.map e.inv ≫ eF.hom := by rw [Category.assoc, h]
  rw [hf]
  infer_instance

/-- **The original split pair earns its individual kernel preservation.**
For native \(s:S.\mathrm{Splitting}\) and additive \(F\) between abelian
categories, \(F\) preserves the actual diagram \((g,0)\). This is the
native certificate obtained from the constructed comparison at the original \(g\).

Source: derived here. -/
theorem preservesKernel_of_splitPair (s : S.Splitting) (F : C ⥤ D) [F.Additive] :
    PreservesLimit (parallelPair S.g 0) F := by
  letI := kernelComparison_isIso_of_splitPair s F
  exact PreservesKernel.of_iso_comparison (G := F) (f := S.g)

/-- **The original split pair makes the native cokernel comparison invertible.**
For native \(s\) splitting \(S=(f,g)\) in abelian \(C\), and additive
\(F:C\to D\) with abelian \(D\), the actual map
\(\operatorname{coker}(Ff)\to F(\operatorname{coker}f)\) is invertible.
The two colimiting coforks retain the original leg \(g\).

Source: derived here. -/
theorem cokernelComparison_isIso_of_splitPair (s : S.Splitting) (F : C ⥤ D)
    [F.Additive] : IsIso (cokernelComparison S.f F) := by
  let e : cokernel S.f ≅ S.X₃ :=
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso s.gIsCokernel
  let eF : cokernel (F.map S.f) ≅ F.obj S.X₃ :=
    (cokernelIsCokernel (F.map S.f)).coconePointUniqueUpToIso (s.map F).gIsCokernel
  have he : cokernel.π S.f ≫ e.hom = S.g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one
  have heF : cokernel.π (F.map S.f) ≫ eF.hom = F.map S.g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one
  have h : cokernelComparison S.f F ≫ F.map e.hom = eF.hom := by
    apply (cancel_epi (cokernel.π (F.map S.f))).mp
    rw [← Category.assoc, π_comp_cokernelComparison, ← F.map_comp, he]
    exact heF.symm
  have hf : cokernelComparison S.f F = eF.hom ≫ F.map e.inv := by
    calc
      _ = (cokernelComparison S.f F ≫ F.map e.hom) ≫ F.map e.inv := by
        rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
      _ = eF.hom ≫ F.map e.inv := by rw [h]
  rw [hf]
  infer_instance

/-- **The original split pair earns its individual cokernel preservation.**
For additive \(F:C\to D\) between abelian categories and an actual native
splitting of \(S=(f,g)\), \(F\) preserves the diagram \((f,0)\).
The certificate is obtained from the original mapped cokernel comparison.

Source: derived here. -/
theorem preservesCokernel_of_splitPair (s : S.Splitting) (F : C ⥤ D) [F.Additive] :
    PreservesColimit (parallelPair S.f 0) F := by
  letI := cokernelComparison_isIso_of_splitPair s F
  exact PreservesCokernel.of_iso_comparison (G := F) (f := S.f)

end CategoryTheory.ShortComplex.Splitting

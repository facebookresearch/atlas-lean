/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.DualRightDerivedOneObstructionSequence
public import MathlibExt.Algebra.Homology.ShortComplex.MappedCoefficientDefectNaturality

/-!
# Mapped exactness defects as genuine first-derived obstructions

For an exact original short complex \(S=(f,g)\), its native kernel lift
\(r:X_1\to\ker g\) is epic. The canonical short exact kernel sequence of \(r\)
has first object \(\ker r\). A left-exact additive \(F\) identifies
\(H(FS)\cong\operatorname{coker}(Fr)\), so the actual first-derived obstruction
sequence embeds \(H(FS)\) into \(R^1F(\ker r)\).
The native \(\ker r\cong\ker f\) comparison also gives the original first-arrow
kernel as target.

Dually, the original cokernel descent \(e:\operatorname{coker}f\to X_3\)
is monic. Its canonical short exact cokernel sequence and a right-exact
coefficient functor give the actual opposite-first-derived projection onto
the mapped homology defect \(H(FS)\cong\ker(Fe)\).
All first-derived maps come from those canonical original short exact sequences.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

def sourceLiftKernelSequence (S : ShortComplex C) :
    ShortComplex C :=
  ShortComplex.kernelSequence (ShortComplex.coefficientSourceLift S)

private theorem sourceLiftKernelSequence_shortExact (S : ShortComplex C) (hS : S.Exact) :
    (sourceLiftKernelSequence S).ShortExact := by
  letI : Epi (ShortComplex.coefficientSourceLift S) := hS.epi_kernelLift
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
    inferInstance inferInstance

/-- **The original lift kernel is the original first-arrow kernel.**
For any original \(S=(f,g)\), the actual factorization
\(r\circ\iota_g=f\) and monicity of \(\iota_g\) give the native isomorphism
\(\ker r\cong\ker f\). Its first-object map is the identity of \(S.X_1\).

Source: derived here. -/
def sourceLiftKernelIso (S : ShortComplex C) :
    kernel (ShortComplex.coefficientSourceLift S) ≅ kernel S.f :=
  asIso (kernel.map (ShortComplex.coefficientSourceLift S) S.f (𝟙 _) (kernel.ι S.g)
    (by rw [Category.id_comp]; exact kernel.lift_ι _ _ _))

/-- **The original lift-kernel isomorphism preserves the first-arrow inclusion.**
For the same original \(S\), its forward map followed by \(\iota_f\) equals
the original kernel inclusion of \(r\).

Source: derived here. -/
@[reassoc]
theorem sourceLiftKernelIso_ι (S : ShortComplex C) :
    (sourceLiftKernelIso S).hom ≫ kernel.ι S.f =
      kernel.ι (ShortComplex.coefficientSourceLift S) := by
  change kernel.map _ _ (𝟙 _) (kernel.ι S.g) _ ≫ kernel.ι _ = _
  rw [kernel.lift_ι, Category.comp_id]

section LeftExact

variable [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The actual mapped homology defect has its genuine first-derived comparison.**
For exact original \(S\), native kernel preservation gives
\(H(FS)\cong\operatorname{coker}(Fr)\). The actual short exact kernel sequence
of the original epic \(r\) gives a monomorphism
\(H(FS)\to R^1F(\ker r)\).

Source: derived here. -/
def mappedHomologyRightDerivedOneComparison (S : ShortComplex C) (hS : S.Exact) :
    (S.map F).homology ⟶
      (F.rightDerived 1).obj (kernel (ShortComplex.coefficientSourceLift S)) :=
  (ShortComplex.mappedHomologyCokernelDefectIso S F).hom ≫
    F.rightDerivedOneObstructionInclusion (sourceLiftKernelSequence S)
      (by exact sourceLiftKernelSequence_shortExact S hS)

/-- **The actual mapped homology comparison is monic.** Its first factor
is the native coefficient homology-defect isomorphism and its second factor
is the actual first-derived obstruction inclusion of the canonical original sequence.

Source: derived here. -/
instance mappedHomologyRightDerivedOneComparison_mono (S : ShortComplex C) (hS : S.Exact) :
    Mono (F.mappedHomologyRightDerivedOneComparison S hS) := by
  unfold mappedHomologyRightDerivedOneComparison
  infer_instance

/-- **The comparison can target the original first-arrow kernel.**
The actual native \(\ker r\cong\ker f\) isomorphism gives
\(H(FS)\to R^1F(\ker f)\), retaining the same original \(S\) and actual
first-derived functor map.

Source: derived here. -/
def mappedHomologyRightDerivedOneKernelComparison (S : ShortComplex C) (hS : S.Exact) :
    (S.map F).homology ⟶ (F.rightDerived 1).obj (kernel S.f) :=
  F.mappedHomologyRightDerivedOneComparison S hS ≫
    (F.rightDerived 1).map (sourceLiftKernelIso S).hom

/-- **The mapped homology comparison to the original kernel remains monic.**
Its last factor is \(R^1F\) of the actual original kernel isomorphism.

Source: derived here. -/
instance mappedHomologyRightDerivedOneKernelComparison_mono
    (S : ShortComplex C) (hS : S.Exact) :
    Mono (F.mappedHomologyRightDerivedOneKernelComparison S hS) := by
  unfold mappedHomologyRightDerivedOneKernelComparison
  infer_instance

/-- **The actual mapped homology is a first-derived kernel.** For exact
\(S\) and left-exact additive \(F\), the canonical original short exact kernel
sequence of \(r\) identifies
\(H(FS)\cong\ker(R^1F(\iota_r))\).

Source: derived here. -/
def mappedHomologyRightDerivedOneKernelIso (S : ShortComplex C) (hS : S.Exact) :
    (S.map F).homology ≅
      kernel ((F.rightDerived 1).map (kernel.ι (ShortComplex.coefficientSourceLift S))) :=
  ShortComplex.mappedHomologyCokernelDefectIso S F ≪≫
    F.rightDerivedOneObstructionKernelIso (sourceLiftKernelSequence S)
      (by exact sourceLiftKernelSequence_shortExact S hS)

/-- **The mapped homology has a genuine first-derived short exact sequence.**
For the same exact original \(S\), its actual comparison and residual-image
projection give
\(0\to H(FS)\to R^1F(\ker r)\to\operatorname{im}(R^1F(\iota_r))\to0\).

Source: derived here. -/
def mappedHomologyRightDerivedOneSequence (S : ShortComplex C) (hS : S.Exact) :
    ShortComplex D :=
  ShortComplex.mk (F.mappedHomologyRightDerivedOneComparison S hS)
    (factorThruImage ((F.rightDerived 1).map (kernel.ι (ShortComplex.coefficientSourceLift S))))
    (by
      change ((ShortComplex.mappedHomologyCokernelDefectIso S F).hom ≫
        F.rightDerivedOneObstructionInclusion (sourceLiftKernelSequence S)
          (sourceLiftKernelSequence_shortExact S hS)) ≫ _ = 0
      rw [Category.assoc, (F.rightDerivedOneObstructionSequence (sourceLiftKernelSequence S)
        (sourceLiftKernelSequence_shortExact S hS)).zero, comp_zero])

/-- **The genuine mapped-homology first-derived sequence is short exact.**
The native mapped-homology isomorphism transports the original obstruction
short exact sequence, so all three maps and their actual exactness are earned.

Source: derived here. -/
theorem mappedHomologyRightDerivedOneSequence_shortExact (S : ShortComplex C) (hS : S.Exact) :
    (F.mappedHomologyRightDerivedOneSequence S hS).ShortExact := by
  let e : F.mappedHomologyRightDerivedOneSequence S hS ≅
      F.rightDerivedOneObstructionSequence (sourceLiftKernelSequence S)
        (sourceLiftKernelSequence_shortExact S hS) :=
    ShortComplex.isoMk (ShortComplex.mappedHomologyCokernelDefectIso S F)
      (Iso.refl _) (Iso.refl _) (by simp [mappedHomologyRightDerivedOneComparison]) (by simp)
  exact (ShortComplex.shortExact_iff_of_iso e).mpr
    (F.rightDerivedOneObstructionSequence_shortExact (sourceLiftKernelSequence S)
      (sourceLiftKernelSequence_shortExact S hS))

/-- **Actual mapped exactness is detected by the first-derived kernel inclusion.**
For exact original \(S\) and left-exact additive \(F\),
\(FS\) is exact precisely when \(R^1F(\iota_r)\) is monic.
This follows from the native coefficient defect criterion and the original
short exact sequence of the actual epic kernel lift \(r\).

Source: derived here. -/
theorem mapped_exact_iff_mono_rightDerivedOne_liftKernel
    (S : ShortComplex C) (hS : S.Exact) :
    (S.map F).Exact ↔
      Mono ((F.rightDerived 1).map (kernel.ι (ShortComplex.coefficientSourceLift S))) :=
  (ShortComplex.mapped_exact_iff_epi_sourceLift S F).trans
    (F.epi_map_iff_mono_rightDerivedOne (sourceLiftKernelSequence S)
      (sourceLiftKernelSequence_shortExact S hS))

/-- **The genuine mapped-homology first-derived comparison is coefficient-natural.**
For the same exact original \(S\), left-exact additive \(F,G\), and an actual
\(\alpha:F\to G\), the native mapped homology map and
\(R^1\alpha_{\ker r}\) commute with the two genuine comparison maps.
The original kernel lift \(r\) is retained.

Source: derived here. -/
theorem mappedHomologyRightDerivedOneComparison_coefficient_naturality
    {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]
    (α : F ⟶ G) (S : ShortComplex C) (hS : S.Exact) :
    ShortComplex.homologyMap (S.mapNatTrans α) ≫
        G.mappedHomologyRightDerivedOneComparison S hS =
      F.mappedHomologyRightDerivedOneComparison S hS ≫
        (NatTrans.rightDerived α 1).app (kernel (ShortComplex.coefficientSourceLift S)) := by
  change ShortComplex.homologyMap (S.mapNatTrans α) ≫
      ((ShortComplex.mappedHomologyCokernelDefectIso S G).hom ≫
        G.rightDerivedOneObstructionInclusion (sourceLiftKernelSequence S)
          (sourceLiftKernelSequence_shortExact S hS)) =
    ((ShortComplex.mappedHomologyCokernelDefectIso S F).hom ≫
      F.rightDerivedOneObstructionInclusion (sourceLiftKernelSequence S)
        (sourceLiftKernelSequence_shortExact S hS)) ≫ _
  rw [← Category.assoc, ShortComplex.mappedHomologyCokernelDefectIso_hom_naturality,
    Category.assoc]
  change (ShortComplex.mappedHomologyCokernelDefectIso S F).hom ≫
      (nativeInjectiveCokernelCoefficient α (sourceLiftKernelSequence S) ≫
        G.rightDerivedOneObstructionInclusion (sourceLiftKernelSequence S)
          (sourceLiftKernelSequence_shortExact S hS)) = _
  rw [nativeInjectiveCokernelComparison_coefficient, ← Category.assoc]

end LeftExact

def sourceDescentCokernelSequence (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.cokernelSequence (ShortComplex.coefficientSourceDescent S)

private theorem sourceDescentCokernelSequence_shortExact (S : ShortComplex C) (hS : S.Exact) :
    (sourceDescentCokernelSequence S).ShortExact := by
  letI : Mono (ShortComplex.coefficientSourceDescent S) := hS.mono_cokernelDesc
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    inferInstance inferInstance

/-- **The original descent cokernel is the original second-arrow cokernel.**
For any original \(S\), the actual epic projection \(\pi_f\) and
\(\pi_f\circ e=g\) give the native isomorphism
\(\operatorname{coker}g\cong\operatorname{coker}e\).

Source: derived here. -/
def sourceDescentCokernelIso (S : ShortComplex C) :
    cokernel S.g ≅ cokernel (ShortComplex.coefficientSourceDescent S) :=
  asIso (cokernel.map S.g (ShortComplex.coefficientSourceDescent S)
    (cokernel.π S.f) (𝟙 _) (by rw [Category.comp_id]; exact (cokernel.π_desc _ _ _).symm))

section RightExact

variable [HasInjectiveResolutions Cᵒᵖ] [EnoughInjectives Cᵒᵖ]
  [HasDerivedCategory Cᵒᵖ] [HasDerivedCategory Dᵒᵖ]
  (F : C ⥤ D) [F.Additive] [F.op.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F.op]

/-- **The actual right-exact mapped homology has a dual first-derived projection.**
For exact original \(S\), the canonical short exact cokernel sequence of its
original monic descent \(e\) gives the native opposite first-derived projection
onto \(\ker(Fe)\). The native mapped-homology comparison identifies this
target with \(H(FS)\).

Source: derived here. -/
def mappedHomologyDualRightDerivedOneProjection (S : ShortComplex C) (hS : S.Exact) :
    F.dualRightDerivedOneObstructionObject (sourceDescentCokernelSequence S) ⟶
      (S.map F).homology :=
  F.dualRightDerivedOneObstructionProjection (sourceDescentCokernelSequence S)
      (by exact sourceDescentCokernelSequence_shortExact S hS) ≫
    (ShortComplex.mappedHomologyKernelDefectIso S F).inv

/-- **The genuine dual first-derived projection onto mapped homology is epic.**
For the same exact original \(S\), its first factor is the native epic
opposite obstruction projection and its second factor is the actual mapped
homology isomorphism.

Source: derived here. -/
instance mappedHomologyDualRightDerivedOneProjection_epi
    (S : ShortComplex C) (hS : S.Exact) :
    Epi (F.mappedHomologyDualRightDerivedOneProjection S hS) := by
  unfold mappedHomologyDualRightDerivedOneProjection
  infer_instance

end RightExact

end CategoryTheory.Functor

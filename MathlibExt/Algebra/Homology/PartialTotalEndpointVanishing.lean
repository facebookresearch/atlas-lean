/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoordinates
public import MathlibExt.Algebra.Homology.PartialTotalNegativeVanishing
public import MathlibExt.Algebra.Homology.PartialTotalHasSpectralSequence
public import MathlibExt.Algebra.Homology.SpectralObject.EndpointStabilizationCore
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Endpoint-stable pages of a first-quadrant partial total
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

A finite partial-total stage agrees with the full total in degrees below
its cutoff. Consequently the omitted upper interval has zero homology in
those degrees. The omitted lower interval is zero when its cutoff is
negative.

These degreewise statements identify stable page coordinates with the
successive image quotients in total homology. They impose no global bound
on the bicomplex or its resolution direction.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CochainComplex.mappingCone

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cone of a monomorphism is zero in homology where its component is epic. -/
lemma isZero_homology_of_mono_of_epi_f {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [Mono f] (n : ℤ) [Epi (f.f n)] :
    IsZero ((CochainComplex.mappingCone f).homology n) := by
  let S : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  let g := CochainComplex.mappingCone.descShortComplex S
  letI : HomologicalComplex.QuasiIso g :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have hz : IsZero ((cokernel f).X n) :=
    IsZero.of_iso (isZero_cokernel_of_epi (f.f n))
      (PreservesCokernel.iso (HomologicalComplex.eval C (.up ℤ) n) f)
  exact (HomologicalComplex.ExactAt.of_isZero hz).isZero_homology.of_iso
    (HomologicalComplex.isoOfQuasiIsoAt g n)

end CochainComplex.mappingCone

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

/-- The extended inclusion of a partial total is a monomorphism. -/
lemma partialTotalExtendedInclusion_mono (p : ℕ) :
    Mono (HomologicalComplex.extendMap (B.partialTotalι p) ComplexShape.embeddingDownNat) := by
  apply HomologicalComplex.mono_of_mono_f
  intro z
  by_cases hz : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = z
  · obtain ⟨n, hn⟩ := hz
    rw [HomologicalComplex.extendMap_f (B.partialTotalι p) ComplexShape.embeddingDownNat hn]
    infer_instance
  · have hs := (B.partialTotal p).isZero_extend_X ComplexShape.embeddingDownNat z
      (fun n hn => hz ⟨n, hn⟩)
    exact { left_cancellation := fun g k _ => hs.eq_of_tgt g k }

/-- The map from a finite filtration stage to the full total is monic. -/
lemma partialTotalStageToTop_mono (p : ℕ) :
    Mono (B.partialTotalCochainFiltration.map
      (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))) := by
  letI := partialTotalExtendedInclusion_mono B p
  rw [B.partialTotalCochainFiltrationStageMap_eq p]
  infer_instance

/-- In degree `-n`, the stage-to-total map is an isomorphism when `n ≤ p`. -/
lemma partialTotalStageToTop_f_isIso (p n : ℕ) (h : n ≤ p) :
    IsIso ((B.partialTotalCochainFiltration.map
      (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))).f (-(n : ℤ))) := by
  letI := B.partialTotalι_f_isIso_of_le p n h
  rw [B.partialTotalCochainFiltrationStageMap_eq p, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f (B.partialTotalι p) ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) from rfl)]
  infer_instance

/-- The upper omitted interval has zero homology below its first contributing row. -/
lemma isZero_partialTotalSpectralObjectHObj_toTop_of_le (p n : ℕ) (h : n ≤ p) :
    IsZero ((B.partialTotalSpectralObject.H (-(n : ℤ))).obj
      (mk₁ (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top)))) := by
  let f := B.partialTotalCochainFiltration.map
    (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
  letI : Mono f := partialTotalStageToTop_mono B p
  letI : IsIso (f.f (-(n : ℤ))) := partialTotalStageToTop_f_isIso B p n h
  exact (CochainComplex.mappingCone.isZero_homology_of_mono_of_epi_f f (-(n : ℤ))).of_iso
    (B.partialTotalSpectralObjectHObjIso (-(n : ℤ)) le_top)

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- A stable page coordinate is the quotient of its two images in total homology.
The bounds are on this coordinate and total degree, not on the whole bicomplex. -/
def partialTotalStablePageImageCokernelIso (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hleft : (p : ℤ) < r) (hright : (q : ℤ) + 2 ≤ r) :
    ((B.partialTotalSpectralObject.spectralSequence core).page r hr).X (p, q) ≅
      cokernel (B.partialTotalSpectralObject.stableIntervalImageMap
        (-(p : ℤ) - (q : ℤ)) (core.le₁₂ (p, q))) := by
  let X := B.partialTotalSpectralObject
  let n : ℤ := -(p : ℤ) - (q : ℤ)
  let i₀ : EInt := ((p : ℤ) - r : ℤ)
  let i₁ : EInt := ((p : ℤ) - 1 : ℤ)
  let i₂ : EInt := (p : ℤ)
  let i₃ : EInt := ((p : ℤ) + r - 1 : ℤ)
  have hL : IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ i₀)))) :=
    B.isZero_partialTotalSpectralObjectHObj_bot_to_neg (n + 1) ((p : ℤ) - r) (by omega)
  let s := ((p : ℤ) + r - 1).toNat
  have hs : (s : ℤ) = (p : ℤ) + r - 1 := Int.toNat_of_nonneg (by omega)
  have hbound : p + q + 1 ≤ s := by omega
  have hR₀ := B.isZero_partialTotalSpectralObjectHObj_toTop_of_le s (p + q + 1) hbound
  have hdegree : -((p + q + 1 : ℕ) : ℤ) = n - 1 := by
    dsimp only [n]
    push_cast
    omega
  have hR₁ : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((s : ℤ) : EInt) ≤ ⊤)))) :=
    Eq.mp (congrArg (fun d : ℤ => IsZero ((X.H d).obj
      (mk₁ (homOfLE (le_top : ((s : ℤ) : EInt) ≤ ⊤))))) hdegree) hR₀
  have hindex : ((s : ℤ) : EInt) = i₃ := congrArg (fun z : ℤ => (z : EInt)) hs
  have hR : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ ⊤)))) :=
    Eq.mp (congrArg (fun i : EInt => IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : i ≤ ⊤))))) hindex) hR₁
  exact X.spectralSequencePageXIso core r hr (p, q)
      i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) (by omega) ≪≫
    X.finiteIntervalImageCokernelIso n (core.le₀₁ r (p, q) hr)
      (core.le₁₂ (p, q)) (core.le₂₃ r (p, q) hr) hL hR

end HomologicalComplex₂

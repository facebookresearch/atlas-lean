/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodProjectionNormCriteria
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Native kernel and cokernel transport for reverse period projections

The actual forward refinement and chosen-limit chart give a square of
isomorphisms between the reverse kernel projection and its original limit
norm. Native kernel and cokernel functoriality therefore compares their
actual obstructions. The same maps identify both native exact short rows;
their short exactness is detected by the derived norm criteria.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]
  (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
  (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
  (hw : ∀ i, u ≫ w i = w i ≫ t)

/-- **The actual reverse projection and chosen-limit norm have the earned Iso square.**
For a positive word over a ring, respecting operators, `k > 0` and
actual zero left limit, let `I_k` be forward refinement and `E` the native
limit/kernel chart. Then
\[
 P_kE^{-1}=(I_k^{-1}E^{-1})N_{d,k}(L\theta).
\]
Both vertical arrows are actual constructed isomorphisms; the square
follows from the original projection formula and is not a hypothesis.

Source: refinementKernelProjection_eq_limitNorm and the native Iso equations. -/
theorem refinementProjection_to_limit_norm_square (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    refinementKernelProjection M N t u d hd w hw k ≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).inv =
      ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).symm).hom ≫
          normMap (wordLimitEnd M N t u d hd w hw) d k := by
  rw [refinementKernelProjection_eq_limitNorm M N t u d hd w hw k hk hleft]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.trans_hom, Iso.symm_hom]

/-- **The reverse projection kernel is the actual chosen-limit norm kernel.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit, native kernel functoriality gives
\[
 \ker P_k\cong\ker N_{d,k}(L\theta).
\]
The defining map uses source chart `I_k^{-1}E^{-1}` and target chart
`E^{-1}` on the earned original square, rather than an expected kernel model.

Source: native kernel.mapIso on refinementProjection_to_limit_norm_square. -/
def refinementProjectionKernelLimitNormIso (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    kernel (refinementKernelProjection M N t u d hd w hw k) ≅
      kernel (normMap (wordLimitEnd M N t u d hd w hw) d k) :=
  kernel.mapIso _ _
    ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
      (finiteLimitNativeKernelIso M N t d hd w hleft).symm)
    (finiteLimitNativeKernelIso M N t d hd w hleft).symm
    (refinementProjection_to_limit_norm_square M N t u d hd w hw k hk hleft)

/-- **The kernel comparison retains its actual native inclusion.**
For the preceding word, respecting operators, positive repetition and
actual zero left limit, with native kernel comparison `K_k`,
\[
 K_k\iota_N=\iota_P I_k^{-1}E^{-1}.
\]
The right side maps the original projection kernel into the original
chosen limit through the constructed source charts.

Source: the native kernel map lift characteristic. -/
@[reassoc] theorem refinementProjectionKernelLimitNormIso_hom_ι
    (k : ℕ) (hk : 0 < k) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (refinementProjectionKernelLimitNormIso M N t u d hd w hw k hk hleft).hom ≫
        kernel.ι (normMap (wordLimitEnd M N t u d hd w hw) d k) =
      kernel.ι (refinementKernelProjection M N t u d hd w hw k) ≫
        (refinementKernelIso M N t d hd w k hk hleft).inv ≫
          (finiteLimitNativeKernelIso M N t d hd w hleft).inv := by
  simp only [refinementProjectionKernelLimitNormIso, kernel.mapIso, kernel.map,
    kernel.lift_ι, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- **The inverse kernel comparison retains its original inclusion.**
For the preceding actual word data and earned charts,
\[
 K_k^{-1}\iota_P=\iota_N E I_k.
\]
This is an equality of native maps into the actual refined word kernel;
it supplies inverse transport of a concrete norm-kernel witness.

Source: the native inverse kernel map and Iso inverse fields. -/
@[reassoc] theorem refinementProjectionKernelLimitNormIso_inv_ι
    (k : ℕ) (hk : 0 < k) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (refinementProjectionKernelLimitNormIso M N t u d hd w hw k hk hleft).inv ≫
        kernel.ι (refinementKernelProjection M N t u d hd w hw k) =
      kernel.ι (normMap (wordLimitEnd M N t u d hd w hw) d k) ≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
          (refinementKernelIso M N t d hd w k hk hleft).hom := by
  simp only [refinementProjectionKernelLimitNormIso, kernel.mapIso, kernel.map,
    kernel.lift_ι, Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- **The reverse projection cokernel is the actual chosen-limit norm cokernel.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit, native cokernel functoriality gives
\[
 \operatorname{coker}P_k\cong\operatorname{coker}N_{d,k}(L\theta).
\]
It uses the same earned source and target Iso square as the kernel
comparison and keeps both original quotient objects.

Source: native cokernel.mapIso on the actual projection/norm square. -/
def refinementProjectionCokernelLimitNormIso (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    cokernel (refinementKernelProjection M N t u d hd w hw k) ≅
      cokernel (normMap (wordLimitEnd M N t u d hd w hw) d k) :=
  cokernel.mapIso _ _
    ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
      (finiteLimitNativeKernelIso M N t d hd w hleft).symm)
    (finiteLimitNativeKernelIso M N t d hd w hleft).symm
    (refinementProjection_to_limit_norm_square M N t u d hd w hw k hk hleft)

/-- **The cokernel comparison retains its actual quotient projection.**
For the preceding word, respecting operators, positive repetition and
actual zero left limit, with native cokernel comparison `Q_k`,
\[
 \pi_P Q_k=E^{-1}\pi_N.
\]
The quotient map therefore retains the original target chart, independently
of any representative choice in either cokernel.

Source: the native cokernel map descent characteristic. -/
@[reassoc] theorem refinementProjectionCokernelLimitNormIso_π_hom
    (k : ℕ) (hk : 0 < k) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    cokernel.π (refinementKernelProjection M N t u d hd w hw k) ≫
        (refinementProjectionCokernelLimitNormIso M N t u d hd w hw k hk hleft).hom =
      (finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
        cokernel.π (normMap (wordLimitEnd M N t u d hd w hw) d k) := by
  simp only [refinementProjectionCokernelLimitNormIso, cokernel.mapIso,
    cokernel.map, cokernel.π_desc, Iso.symm_hom]

/-- **The inverse cokernel comparison retains the native quotient projection.**
For the preceding actual word data and earned charts,
\[
 \pi_N Q_k^{-1}=E\pi_P.
\]
This gives inverse transport of an actual limit-norm quotient class to
the original reverse-projection cokernel.

Source: the native inverse cokernel map descent characteristic. -/
@[reassoc] theorem refinementProjectionCokernelLimitNormIso_π_inv
    (k : ℕ) (hk : 0 < k) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    cokernel.π (normMap (wordLimitEnd M N t u d hd w hw) d k) ≫
        (refinementProjectionCokernelLimitNormIso M N t u d hd w hw k hk hleft).inv =
      (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
        cokernel.π (refinementKernelProjection M N t u d hd w hw k) := by
  simp only [refinementProjectionCokernelLimitNormIso, cokernel.mapIso,
    cokernel.map, cokernel.π_desc, Iso.symm_inv]

/-- **The native exact kernel rows are isomorphic through the actual norm charts.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit, the rows
\[
 \ker P_k\to\ker\rho_{dk}\xrightarrow{P_k}\ker\rho_d,
 \qquad \ker N_{d,k}(L\theta)\to\lim A\xrightarrow{N_{d,k}(L\theta)}\lim A
\]
are isomorphic as native short complexes. Their three maps are the kernel
comparison and the two earned source/target charts.

Source: native ShortComplex.isoMk and the actual inclusion/square laws. -/
def refinementProjectionKernelSequenceLimitNormIso (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    ShortComplex.kernelSequence (refinementKernelProjection M N t u d hd w hw k) ≅
      ShortComplex.kernelSequence (normMap (wordLimitEnd M N t u d hd w hw) d k) :=
  ShortComplex.isoMk
    (refinementProjectionKernelLimitNormIso M N t u d hd w hw k hk hleft)
    ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
      (finiteLimitNativeKernelIso M N t d hd w hleft).symm)
    (finiteLimitNativeKernelIso M N t d hd w hleft).symm
    (by exact refinementProjectionKernelLimitNormIso_hom_ι M N t u d hd w hw k hk hleft)
    (by exact (refinementProjection_to_limit_norm_square M N t u d hd w hw k hk hleft).symm)

/-- **The native exact cokernel rows retain the same norm charts.**
For the preceding positive word over a ring, respecting operators,
positive repetition and actual zero left limit, the native rows
\[
 \ker\rho_{dk}\xrightarrow{P_k}\ker\rho_d\to\operatorname{coker}P_k,
 \qquad \lim A\xrightarrow{N_{d,k}(L\theta)}\lim A\to\operatorname{coker}N_{d,k}(L\theta)
\]
are isomorphic by the original source chart, target chart and cokernel
comparison. The maps follow from the earned square and projection equation.

Source: native ShortComplex.isoMk on the actual cokernel data. -/
def refinementProjectionCokernelSequenceLimitNormIso (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    ShortComplex.cokernelSequence (refinementKernelProjection M N t u d hd w hw k) ≅
      ShortComplex.cokernelSequence (normMap (wordLimitEnd M N t u d hd w hw) d k) :=
  ShortComplex.isoMk
    ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
      (finiteLimitNativeKernelIso M N t d hd w hleft).symm)
    (finiteLimitNativeKernelIso M N t d hd w hleft).symm
    (refinementProjectionCokernelLimitNormIso M N t u d hd w hw k hk hleft)
    (by exact (refinementProjection_to_limit_norm_square M N t u d hd w hw k hk hleft).symm)
    (by exact (refinementProjectionCokernelLimitNormIso_π_hom M N t u d hd w hw k hk hleft).symm)

/-- **The actual projection kernel row is short exact precisely for an epic limit norm.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit,
\[
 \operatorname{ShortExact}(\ker P_k\to\ker\rho_{dk}\to\ker\rho_d)
 \iff \operatorname{Epi}(N_{d,k}(L\theta)).
\]
The kernel inclusion and row exactness are native; the remaining epimorphism
condition is the derived projection/norm criterion.

Source: native kernelSequence_exact and the earned epimorphism equivalence. -/
theorem refinementProjectionKernelSequence_shortExact_iff_limitNorm
    (k : ℕ) (hk : 0 < k) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (ShortComplex.kernelSequence (refinementKernelProjection M N t u d hd w hw k)).ShortExact ↔
      Epi (normMap (wordLimitEnd M N t u d hd w hw) d k) := by
  constructor
  · intro h
    exact (refinementKernelProjection_epi_iff_limitNorm M N t u d hd w hw k hk hleft).1 h.epi_g
  · intro h
    letI : Epi (refinementKernelProjection M N t u d hd w hw k) :=
      (refinementKernelProjection_epi_iff_limitNorm M N t u d hd w hw k hk hleft).2 h
    exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
      inferInstance inferInstance

/-- **The actual projection cokernel row is short exact precisely for a monic limit norm.**
For the preceding positive word over a ring, respecting operators,
positive repetition and actual zero left limit,
\[
 \operatorname{ShortExact}(\ker\rho_{dk}\to\ker\rho_d\to\operatorname{coker}P_k)
 \iff \operatorname{Mono}(N_{d,k}(L\theta)).
\]
Native cokernel exactness and projection epimorphy leave exactly the earned
monomorphism criterion on the original chosen limit.

Source: native cokernelSequence_exact and the actual monomorphism equivalence. -/
theorem refinementProjectionCokernelSequence_shortExact_iff_limitNorm
    (k : ℕ) (hk : 0 < k) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (ShortComplex.cokernelSequence (refinementKernelProjection M N t u d hd w hw k)).ShortExact ↔
      Mono (normMap (wordLimitEnd M N t u d hd w hw) d k) := by
  constructor
  · intro h
    exact (refinementKernelProjection_mono_iff_limitNorm M N t u d hd w hw k hk hleft).1 h.mono_f
  · intro h
    letI : Mono (refinementKernelProjection M N t u d hd w hw k) :=
      (refinementKernelProjection_mono_iff_limitNorm M N t u d hd w hw k hk hleft).2 h
    exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      inferInstance inferInstance

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement

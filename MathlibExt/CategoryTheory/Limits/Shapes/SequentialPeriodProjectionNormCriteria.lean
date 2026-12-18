/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialWordKernelNormChart

/-!
# Reverse period projections and actual chosen-limit norms

When the original left tower has zero limit and the repetition is positive,
the forward refinement is the already earned kernel Iso. The reverse kernel
projection is its inverse followed by the actual kernel norm. The native
limit chart then expresses that projection through the actual chosen-limit
norm. Monomorphism, epimorphism, isomorphism and zero conditions follow by
these genuine isomorphism factors, without assuming the projection outcome.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]
  (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
  (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
  (hw : ∀ i, u ≫ w i = w i ≫ t)

/-- **The actual reverse projection is inverse refinement followed by the kernel norm.**
For a positive finite word over a ring, respecting endpoint operators,
`k > 0`, and actual zero limit of the original left tower, let `I_k` be
the already earned forward kernel Iso. Then
\[
 P_k=I_k^{-1}N_{d,k}(K\theta).
\]
This derives the reverse projection formula from the actual two kernel
characteristics; no isomorphism of `P_k` is assumed.

Source: refinementKernelMap_projection_norm and the actual forward kernel Iso. -/
theorem refinementKernelProjection_eq_inverse_kernelNorm (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    refinementKernelProjection M N t u d hd w hw k =
      (refinementKernelIso M N t d hd w k hk hleft).inv ≫
        normMap (wordKernelEnd M N t u d hd w hw) d k := by
  apply (cancel_epi (refinementKernelIso M N t d hd w k hk hleft).hom).1
  rw [Iso.hom_inv_id_assoc, refinementKernelIso_hom]
  exact refinementKernelMap_projection_norm M N t u d hd w hw k

/-- **The actual reverse projection factors through the original chosen-limit norm.**
For the preceding positive word, respecting operators, positive repetition
and actual zero left limit, let `E : limit A ≅ ker ρ_d` be the native chart.
Then
\[
 P_k=I_k^{-1}E^{-1}N_{d,k}(L\theta)E.
\]
Every inverse is a field of an already constructed comparison, and the
middle norm acts on the actual original chosen limit.

Source: the inverse-refinement formula and the earned native norm chart. -/
theorem refinementKernelProjection_eq_limitNorm (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    refinementKernelProjection M N t u d hd w hw k =
      (refinementKernelIso M N t d hd w k hk hleft).inv ≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
          normMap (wordLimitEnd M N t u d hd w hw) d k ≫
            (finiteLimitNativeKernelIso M N t d hd w hleft).hom := by
  rw [refinementKernelProjection_eq_inverse_kernelNorm M N t u d hd w hw k hk hleft,
    wordKernelNorm_eq_limit_conjugate M N t u d hd w hw hleft d k]

/-- **The actual limit norm factors through forward and reverse kernel refinement.**
For a positive finite word over a ring, respecting operators and actual
zero left limit, every `k : ℕ` satisfies
\[
 N_{d,k}(L\theta)=E I_kP_kE^{-1}.
\]
This formula also includes repetition zero and uses the actual original
kernel arrows, even when the forward arrow is not an Iso.

Source: the two-kernel norm identity and the actual limit norm conjugation. -/
theorem wordLimitNorm_eq_forward_projection
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (k : ℕ) :
    normMap (wordLimitEnd M N t u d hd w hw) d k =
      (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
        refinementKernelMap M N t d hd w k ≫
          refinementKernelProjection M N t u d hd w hw k ≫
            (finiteLimitNativeKernelIso M N t d hd w hleft).inv := by
  have h := wordLimitNorm_eq_kernel_conjugate M N t u d hd w hw hleft d k
  rw [← refinementKernelMap_projection_norm M N t u d hd w hw k] at h
  simpa only [Category.assoc] using h

/-- **Reverse period projection is invertible exactly when the actual limit norm is.**
For a positive word over a ring, respecting operators, `k > 0` and
actual zero left limit,
\[
 \operatorname{IsIso}(P_k)\ \Longleftrightarrow\
 \operatorname{IsIso}(N_{d,k}(L\theta)).
\]
This is a derived criterion on the original chosen limit, not an
isomorphism premise used to construct the projection or its chart.

Source: the actual Iso factors in both norm/projection formulas. -/
theorem refinementKernelProjection_isIso_iff_limitNorm (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    IsIso (refinementKernelProjection M N t u d hd w hw k) ↔
      IsIso (normMap (wordLimitEnd M N t u d hd w hw) d k) := by
  constructor
  · intro h
    letI : IsIso (refinementKernelProjection M N t u d hd w hw k) := h
    letI : IsIso (refinementKernelMap M N t d hd w k) :=
      refinementKernelMap_isIso M N t d hd w k hk hleft
    rw [wordLimitNorm_eq_forward_projection M N t u d hd w hw hleft k]
    infer_instance
  · intro h
    letI : IsIso (normMap (wordLimitEnd M N t u d hd w hw) d k) := h
    rw [refinementKernelProjection_eq_limitNorm M N t u d hd w hw k hk hleft]
    infer_instance

/-- **Monomorphism of the reverse projection is detected by the actual limit norm.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit,
\[
 \operatorname{Mono}(P_k)\ \Longleftrightarrow\
 \operatorname{Mono}(N_{d,k}(L\theta)).
\]
The identity is transported only through the earned forward and limit Isos.

Source: native composition of monos and the two actual Iso factorizations. -/
theorem refinementKernelProjection_mono_iff_limitNorm (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    Mono (refinementKernelProjection M N t u d hd w hw k) ↔
      Mono (normMap (wordLimitEnd M N t u d hd w hw) d k) := by
  constructor
  · intro h
    letI : Mono (refinementKernelProjection M N t u d hd w hw k) := h
    letI : IsIso (refinementKernelMap M N t d hd w k) :=
      refinementKernelMap_isIso M N t d hd w k hk hleft
    rw [wordLimitNorm_eq_forward_projection M N t u d hd w hw hleft k]
    infer_instance
  · intro h
    letI : Mono (normMap (wordLimitEnd M N t u d hd w hw) d k) := h
    rw [refinementKernelProjection_eq_limitNorm M N t u d hd w hw k hk hleft]
    infer_instance

/-- **Epimorphism of the reverse projection is detected by the actual limit norm.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit,
\[
 \operatorname{Epi}(P_k)\ \Longleftrightarrow\
 \operatorname{Epi}(N_{d,k}(L\theta)).
\]
The result retains the original limit and the actual reverse kernel map.

Source: native composition of epis and the earned Iso factorizations. -/
theorem refinementKernelProjection_epi_iff_limitNorm (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    Epi (refinementKernelProjection M N t u d hd w hw k) ↔
      Epi (normMap (wordLimitEnd M N t u d hd w hw) d k) := by
  constructor
  · intro h
    letI : Epi (refinementKernelProjection M N t u d hd w hw k) := h
    letI : IsIso (refinementKernelMap M N t d hd w k) :=
      refinementKernelMap_isIso M N t d hd w k hk hleft
    rw [wordLimitNorm_eq_forward_projection M N t u d hd w hw hleft k]
    infer_instance
  · intro h
    letI : Epi (normMap (wordLimitEnd M N t u d hd w hw) d k) := h
    rw [refinementKernelProjection_eq_limitNorm M N t u d hd w hw k hk hleft]
    infer_instance

/-- **Vanishing of the reverse projection is exactly vanishing of the limit norm.**
For a positive word over a ring, respecting operators, positive repetition
and actual zero left limit,
\[
 P_k=0\ \Longleftrightarrow\ N_{d,k}(L\theta)=0.
\]
This concerns the actual maps and assigns no artificial failure degree or
derived-limit boundary to an object with zero norm.

Source: the actual forward and inverse Iso factorizations. -/
theorem refinementKernelProjection_zero_iff_limitNorm (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    refinementKernelProjection M N t u d hd w hw k = 0 ↔
      normMap (wordLimitEnd M N t u d hd w hw) d k = 0 := by
  constructor
  · intro h
    rw [wordLimitNorm_eq_forward_projection M N t u d hd w hw hleft k]
    simp only [h, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]
  · intro h
    rw [refinementKernelProjection_eq_limitNorm M N t u d hd w hw k hk hleft]
    simp only [h, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement

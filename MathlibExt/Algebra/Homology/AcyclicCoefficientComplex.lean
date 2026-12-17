/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AcyclicShortExactTransport
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic

/-!
# Bounded-below acyclic complexes of acyclic coefficient objects

Let `G` be an additive left-exact functor. A bounded-below acyclic complex of
`G`-acyclic objects remains acyclic after applying `G`. The kernels of consecutive
differentials form short exact sequences. Their acyclicity follows by induction from
the lowest zero kernel, and `G` preserves each of these short exact sequences.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ u₂ v₁ v₂

namespace CochainComplex

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasInjectiveResolutions D]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E]

private def kernelStep (K : CochainComplex D ℤ) (i : ℤ) : ShortComplex D :=
  ShortComplex.mk (kernel.ι (K.d i (i + 1)))
    (kernel.lift (K.d (i + 1) ((i + 1) + 1)) (K.d i (i + 1))
      (K.d_comp_d i (i + 1) ((i + 1) + 1))) (by
        apply (cancel_mono (kernel.ι (K.d (i + 1) ((i + 1) + 1)))).1
        simp only [Category.assoc, kernel.lift_ι, kernel.condition, zero_comp])

private theorem kernelStep_shortExact (K : CochainComplex D ℤ) (i : ℤ)
    (hK : K.ExactAt (i + 1)) : (kernelStep K i).ShortExact := by
  let T := ShortComplex.kernelSequence (K.d i (i + 1))
  let φ : kernelStep K i ⟶ T :=
    ShortComplex.Hom.mk (𝟙 _) (𝟙 _)
      (kernel.ι (K.d (i + 1) ((i + 1) + 1)))
      (by simp [kernelStep, T, ShortComplex.kernelSequence])
      (by simp [kernelStep, T, ShortComplex.kernelSequence])
  haveI : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  haveI : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  haveI : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  have hex : (kernelStep K i).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
      (ShortComplex.kernelSequence_exact (K.d i (i + 1)))
  have hs : (K.sc' i (i + 1) ((i + 1) + 1)).Exact :=
    (HomologicalComplex.exactAt_iff' K i (i + 1) ((i + 1) + 1)
      ((ComplexShape.up ℤ).prev_eq' rfl)
      ((ComplexShape.up ℤ).next_eq' rfl)).1 hK
  haveI : Epi (kernelStep K i).g := by
    dsimp [kernelStep]
    exact hs.epi_kernelLift
  exact ShortComplex.ShortExact.mk' hex (by dsimp [kernelStep]; infer_instance) inferInstance

/-- **Acyclic differential kernels.**

In a bounded-below acyclic complex of `G`-acyclic terms, every original
kernel of a differential is `G`-acyclic.

Source: derived here. -/
theorem rightDerived_isZero_kernel_of_acyclic_terms
    (G : D ⥤ E) [G.Additive]
    (K : CochainComplex D ℤ) (b : ℤ) [K.IsStrictlyGE b]
    (hK : K.Acyclic)
    (hT : ∀ (i : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.X i)))
    (i : ℤ) (p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj (kernel (K.d i (i + 1)))) := by
  have hbase : IsZero (kernel (K.d b (b + 1))) := by
    have hs := kernelStep_shortExact K (b - 1) (by simpa using hK b)
    haveI : Epi (kernel.lift (K.d b (b + 1)) (K.d (b - 1) b)
        (K.d_comp_d (b - 1) b (b + 1))) := by
      simpa [kernelStep] using hs.epi_g
    exact IsZero.of_epi
      (kernel.lift (K.d b (b + 1)) (K.d (b - 1) b)
        (K.d_comp_d (b - 1) b (b + 1)))
      (K.isZero_of_isStrictlyGE b (b - 1) (by omega))
  have hforward : ∀ (n : ℕ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj
      (kernel (K.d (b + (n : ℤ)) (b + (n : ℤ) + 1)))) := by
    intro n
    induction n with
    | zero =>
        intro p
        simpa using (G.rightDerived (p + 1)).map_isZero hbase
    | succ n ih =>
        intro p
        have hs := kernelStep_shortExact K (b + (n : ℤ)) (hK _)
        have h := G.rightDerived_isZero_cokernel_of_shortExact
          (kernelStep K (b + (n : ℤ))) hs ih (hT (b + (n : ℤ))) p
        simpa [kernelStep, Nat.succ_eq_add_one, Nat.cast_add, add_assoc] using h
  by_cases hi : i < b
  · exact (G.rightDerived (p + 1)).map_isZero
      (IsZero.of_mono (kernel.ι (K.d i (i + 1))) (K.isZero_of_isStrictlyGE b i hi))
  · let n : ℕ := (i - b).toNat
    have heq : b + (n : ℤ) = i := by dsimp [n]; omega
    simpa only [heq] using hforward n p

/-- **Mapping an acyclic complex by \(G\).**

An additive left-exact functor preserves an acyclic bounded-below complex
whose original terms are acyclic coefficient objects.

Source: derived here. -/
theorem acyclic_map_of_termwise_acyclic
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (K : CochainComplex D ℤ) (b : ℤ) [K.IsStrictlyGE b]
    (hK : K.Acyclic)
    (hT : ∀ (i : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.X i))) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have hZ := rightDerived_isZero_kernel_of_acyclic_terms G K b hK hT
  have hS (i : ℤ) : ((kernelStep K i).map G).ShortExact :=
    G.shortExact_map_of_isZero_rightDerived_one (kernelStep K i)
      (kernelStep_shortExact K i (hK _)) (hZ i 0)
  have hsucc (i : ℤ) :
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt (i + 1) := by
    let T := ShortComplex.mk (G.map (kernel.ι (K.d (i + 1) ((i + 1) + 1))))
      (G.map (K.d (i + 1) ((i + 1) + 1))) (by
        rw [← G.map_comp, kernel.condition, G.map_zero])
    let φ : (kernelStep K (i + 1)).map G ⟶ T :=
      ShortComplex.Hom.mk (𝟙 _) (𝟙 _)
        (G.map (kernel.ι (K.d ((i + 1) + 1) (((i + 1) + 1) + 1))))
        (by simp [kernelStep, T])
        (by simp [kernelStep, T, ← G.map_comp])
    haveI : Epi φ.τ₁ := by dsimp [φ]; infer_instance
    haveI : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
    haveI : Mono φ.τ₃ := by dsimp [φ]; infer_instance
    have hTex : T.Exact :=
      (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (hS (i + 1)).exact
    let O := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).sc'
      i (i + 1) ((i + 1) + 1)
    let ψ : O ⟶ T := ShortComplex.Hom.mk
      (G.map (kernel.lift (K.d (i + 1) ((i + 1) + 1)) (K.d i (i + 1))
        (K.d_comp_d i (i + 1) ((i + 1) + 1)))) (𝟙 _) (𝟙 _)
      (by simp [O, T, ← G.map_comp]) (by simp [O, T])
    haveI : Epi ψ.τ₁ := by dsimp [ψ]; exact (hS i).epi_g
    haveI : IsIso ψ.τ₂ := by dsimp [ψ]; infer_instance
    haveI : Mono ψ.τ₃ := by dsimp [ψ]; infer_instance
    have hO : O.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hTex
    exact (HomologicalComplex.exactAt_iff'
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      i (i + 1) ((i + 1) + 1)
      ((ComplexShape.up ℤ).prev_eq' rfl)
      ((ComplexShape.up ℤ).next_eq' rfl)).2 hO
  intro i
  simpa using hsucc (i - 1)

end CochainComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex

/-!
# The pure cycles-complex exact sequence

The canonical cycles complex and outgoing-image complex both have zero
differentials. For a nonnegative complex with flat terms and flat homology,
their actual terms are flat. The native cycles--complex--outgoing-image
short exact sequence consequently remains short exact under every fixed
coefficient tensor. Its degree-zero outgoing image is the image of the
zero differential, rather than an extra boundary hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The actual image of a zero module map is a flat zero module. -/
theorem flat_image_zero (M N : ModuleCat.{v} R) :
    Module.Flat R (Abelian.image (0 : M ⟶ N)) := by
  let f : M ⟶ Abelian.image (0 : M ⟶ N) := Abelian.factorThruImage (0 : M ⟶ N)
  have hf : f = 0 := by
    apply (cancel_mono (Abelian.image.ι (0 : M ⟶ N))).mp
    simp only [f, Abelian.image.fac, zero_comp]
  have hs : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp inferInstance
  letI : Subsingleton (Abelian.image (0 : M ⟶ N)) := ⟨fun x y => by
    obtain ⟨a, ha⟩ := hs x
    obtain ⟨b, hb⟩ := hs y
    rw [← ha, ← hb, hf]
    rfl⟩
  infer_instance

end ModuleCat

namespace HomologicalComplex

variable {R : Type u} [CommRing R]
  (K : ChainComplex (ModuleCat.{v} R) ℕ)

/-- The canonical zero-differential cycles complex has flat actual terms. -/
theorem cyclesZeroComplex_terms_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R ((cyclesZeroComplex K).X n) := cycles_flat K hX hH n

/-- The canonical outgoing-image complex has flat actual terms, including degree zero. -/
theorem outgoingImageZeroComplex_terms_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R ((outgoingImageZeroComplex K).X n) := by
  cases n with
  | zero =>
      change Module.Flat R (Abelian.image (K.d 0 0))
      rw [K.shape 0 0 (by simp [ComplexShape.down_Rel])]
      exact ModuleCat.flat_image_zero (K.X 0) (K.X 0)
  | succ n =>
      exact boundaries_flat K hX hH n

/-- The actual canonical complex sequence is pure under an arbitrary fixed coefficient tensor. -/
theorem cyclesComplexSequence_map_coefficient_shortExact
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) :
    ((cyclesComplexSequence K).map
      ((ModuleCat.originalCoefficientTensorFunctor.{u, v, w} R M).mapHomologicalComplex
        (ComplexShape.down ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change ((cyclesImageSequence K n ((ComplexShape.down ℕ).next n)).map
    ((ModuleCat.tensorBifunctorAt R).obj M)).ShortExact
  letI : Module.Flat R (Abelian.image (K.d n ((ComplexShape.down ℕ).next n))) :=
    outgoingImageZeroComplex_terms_flat K hX hH n
  have hSeq := cyclesImageSequence_shortExact K n ((ComplexShape.down ℕ).next n) rfl
  exact hSeq.moduleCat_map_tensor M

end HomologicalComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FlatShortExact
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesImage
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Flat.Basic

/-!
# Flat cycles and boundaries of nonnegative complexes

For a nonnegative chain complex with flat terms and flat homology, all
native cycle and boundary objects are flat. Starting in degree zero,
the cycles--term--image sequence and the boundaries--cycles--homology
sequence alternate the flat-kernel theorem. Consequently both sequences
remain short exact after tensoring with an arbitrary coefficient module.

The projective-term specialization uses the category of modules in the
maximum of the scalar and carrier universes. It retains flat homology;
no projectivity of homology or splitting of the complex is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {R : Type u} [CommRing R]
  (K : ChainComplex (ModuleCat.{v} R) ℕ)

/-- Flat terms and flat homology earn the actual cycle and incoming-boundary flatness. -/
theorem cycles_and_boundaries_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R (K.cycles n) ∧
      Module.Flat R (Abelian.image (K.d (n + 1) n)) := by
  induction n with
  | zero =>
      letI : Module.Flat R (K.X 0) := hX 0
      have hz : K.d 0 0 = 0 := K.shape 0 0 (by simp [ComplexShape.down_Rel])
      let e : K.cycles 0 ≅ K.X 0 := K.iCyclesIso 0 0 rfl hz
      have hC : Module.Flat R (K.cycles 0) :=
        Module.Flat.of_linearEquiv e.toLinearEquiv.symm
      letI : Module.Flat R (K.cycles 0) := hC
      letI : Module.Flat R (K.homology 0) := hH 0
      have hB : Module.Flat R (Abelian.image (K.d 1 0)) :=
        (boundariesCyclesHomologySequence_shortExact K 1 0 rfl).moduleCat_flat_first
      exact ⟨hC, hB⟩
  | succ n ih =>
      letI : Module.Flat R (K.X (n + 1)) := hX (n + 1)
      letI : Module.Flat R (Abelian.image (K.d (n + 1) n)) := ih.2
      have hC : Module.Flat R (K.cycles (n + 1)) :=
        (cyclesImageSequence_shortExact K (n + 1) n rfl).moduleCat_flat_first
      letI : Module.Flat R (K.cycles (n + 1)) := hC
      letI : Module.Flat R (K.homology (n + 1)) := hH (n + 1)
      have hSeq := boundariesCyclesHomologySequence_shortExact K (n + 2) (n + 1) rfl
      have hB : Module.Flat R (Abelian.image (K.d (n + 2) (n + 1))) :=
        hSeq.moduleCat_flat_first
      exact ⟨hC, hB⟩

/-- Every native cycle object is flat under the term and homology hypotheses. -/
theorem cycles_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R (K.cycles n) := (cycles_and_boundaries_flat K hX hH n).1

/-- Every native incoming differential image is flat under the same hypotheses. -/
theorem boundaries_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R (Abelian.image (K.d (n + 1) n)) :=
  (cycles_and_boundaries_flat K hX hH n).2

/-- Tensoring the positive-degree cycles--term--image sequence preserves short exactness. -/
theorem cyclesImageSequence_map_tensor_shortExact
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) (n : ℕ) :
    ((cyclesImageSequence K (n + 1) n).map
      ((ModuleCat.tensorBifunctorAt R).obj M)).ShortExact := by
  letI : Module.Flat R (Abelian.image (K.d (n + 1) n)) := boundaries_flat K hX hH n
  exact (cyclesImageSequence_shortExact K (n + 1) n rfl).moduleCat_map_tensor M

/-- Flat homology alone makes the incoming boundary--cycle--homology sequence pure. -/
theorem boundariesCyclesHomologySequence_map_tensor_shortExact
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) (n : ℕ) :
    ((boundariesCyclesHomologySequence K (n + 1) n).map
      ((ModuleCat.tensorBifunctorAt R).obj M)).ShortExact := by
  letI : Module.Flat R (K.homology n) := hH n
  exact (boundariesCyclesHomologySequence_shortExact K (n + 1) n rfl).moduleCat_map_tensor M

/-- Every native cycle inclusion remains monic after an arbitrary coefficient tensor. -/
theorem iCycles_map_tensor_mono
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) (n : ℕ) :
    Mono (((ModuleCat.tensorBifunctorAt R).obj M).map (K.iCycles n)) := by
  cases n with
  | zero =>
      have hz : K.d 0 0 = 0 := K.shape 0 0 (by simp [ComplexShape.down_Rel])
      letI : IsIso (K.iCycles 0) := by
        change IsIso (K.iCyclesIso 0 0 rfl hz).hom
        infer_instance
      infer_instance
  | succ n =>
      exact (cyclesImageSequence_map_tensor_shortExact K hX hH M n).mono_f

/-- The native boundary inclusion remains monic after every coefficient tensor. -/
theorem boundaryCyclesMap_map_tensor_mono
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) (n : ℕ) :
    Mono (((ModuleCat.tensorBifunctorAt R).obj M).map (boundaryCyclesMap K (n + 1) n)) :=
  (boundariesCyclesHomologySequence_map_tensor_shortExact K hH M n).mono_f

/-- The actual incoming image inclusion remains monic by its cycle factorization. -/
theorem image_ι_map_tensor_mono
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) (n : ℕ) :
    Mono (((ModuleCat.tensorBifunctorAt R).obj M).map
      (Abelian.image.ι (K.d (n + 1) n))) := by
  let F := (ModuleCat.tensorBifunctorAt R).obj M
  letI : Mono (F.map (K.iCycles n)) := iCycles_map_tensor_mono K hX hH M n
  letI : Mono (F.map (boundaryCyclesMap K (n + 1) n)) :=
    boundaryCyclesMap_map_tensor_mono K hH M n
  have h : F.map (Abelian.image.ι (K.d (n + 1) n)) =
      F.map (boundaryCyclesMap K (n + 1) n) ≫ F.map (K.iCycles n) := by
    rw [← F.map_comp, boundaryCyclesMap_i]
  rw [h]
  infer_instance

section ProjectiveTerms

variable (Q : ChainComplex (ModuleCat.{max u v} R) ℕ)

/-- Categorical projectivity of the actual terms supplies their module flatness. -/
theorem terms_flat_of_projective (hQ : ∀ n : ℕ, Projective (Q.X n)) (n : ℕ) :
    Module.Flat R (Q.X n) := by
  letI : Projective (Q.X n) := hQ n
  infer_instance

/-- The projective-term specialization retains only flat homology in the induction. -/
theorem cycles_and_boundaries_flat_of_projective
    (hQ : ∀ n : ℕ, Projective (Q.X n))
    (hH : ∀ n : ℕ, Module.Flat R (Q.homology n)) (n : ℕ) :
    Module.Flat R (Q.cycles n) ∧
      Module.Flat R (Abelian.image (Q.d (n + 1) n)) :=
  cycles_and_boundaries_flat Q (terms_flat_of_projective Q hQ) hH n

end ProjectiveTerms

end HomologicalComplex

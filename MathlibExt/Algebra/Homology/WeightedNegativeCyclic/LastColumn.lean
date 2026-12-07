/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteExtensions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Pi

/-!
# The actual new weight in an adjacent finite-column extension

Passing from width k to width k+1 adds the original weight p+k in
degree n-2k. Its complex has the original internal differential. Its
last-column injection is a chain map because the incoming mixed term
has zero predecessor and its outgoing mixed term lies outside the
retained width. The native finite bonding kernel is therefore genuinely
isomorphic to this degree-reindexed weight complex.

The short exact sequence and kernel comparison are earned from the
actual single-coordinate injection and finite projection. No associated
graded homology outcome or splitting of the cochain extension is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.LastColumn

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ) (k : ℕ)

/-- The original new weight cell in the actual negative-column degree convention. -/
abbrev cell : ModuleCat.{u} R := (G.weight (p + (k : ℤ))).X (n - 2 * (k : ℤ))

/-- Inject the actual new weight cell into the last retained finite coordinate. -/
def inject : cell G p n k ⟶ FiniteColumns.term G p n (k + 1) := ModuleCat.ofHom
  (LinearMap.single R (fun i : Fin (k + 1) =>
    (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ))) (Fin.last k))

/-- Read the actual last finite coordinate. This is only a map of terms. -/
def read : FiniteColumns.term G p n (k + 1) ⟶ cell G p n k :=
  ModuleCat.ofHom (LinearMap.proj (Fin.last k))

/-- The new-cell injection has its actual degreewise last-coordinate retraction. -/
@[reassoc (attr := simp)]
theorem inject_read : inject G p n k ≫ read G p n k = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext x
  simp [inject, read]

/-- The new cell is killed by the original finite bonding projection. -/
@[reassoc (attr := simp)]
theorem inject_cut : inject G p n k ≫ cut G p n (Nat.le_succ k) = 0 := by
  apply ModuleCat.hom_ext
  ext x i
  have hi : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_succ k)⟩ : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    have hv := congrArg Fin.val h
    omega
  simp [inject, cut, hi]

/-- An actual finite vector killed by bonding is exactly its new last coordinate. -/
theorem reconstruct (x : FiniteColumns.Coefficients G p n (k + 1))
    (hx : cut G p n (Nat.le_succ k) x = 0) : inject G p n k (read G p n k x) = x := by
  funext i
  by_cases hi : i = Fin.last k
  · subst i
    simp [inject, read]
  · have hval : i.val ≠ k := by
      intro h
      exact hi (Fin.ext h)
    have hlt : i.val < k := by have := i.isLt; omega
    have hzero := congrArg (fun y => y ⟨i.val, hlt⟩) hx
    simpa [inject, read, hi, cut] using hzero.symm

/-- The actual single-cell/large-prefix/small-prefix term short complex. -/
def termSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (inject G p n k) (cut G p n (Nat.le_succ k)) (inject_cut G p n k)

/-- The original last-coordinate map and finite bonding projection form an earned term SES. -/
theorem termSequence_shortExact : (termSequence G p n k).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    constructor
    · intro hx
      exact ⟨read G p n k x, reconstruct G p n k x hx⟩
    · rintro ⟨y, hy⟩
      have h := ConcreteCategory.congr_hom (inject_cut G p n k) y
      simpa only [hy] using h
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have h := congrArg (read G p n k) hxy
    simpa [inject, read] using h
  epi_g := inferInstance

/-- The new-weight cochain complex has its original internal differential in degrees n-2k. -/
def layer : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => cell G p n k)
    (fun n => (G.weight (p + (k : ℤ))).d (n - 2 * (k : ℤ)) (n + 1 - 2 * (k : ℤ)))
    (fun n => HomologicalComplex.d_comp_d _ _ _ _)

/-- The new last-column injection commutes with the original finite mixed differential. -/
theorem inject_differential :
    inject G p n k ≫ FiniteColumns.differential G p n (k + 1) =
      (G.weight (p + (k : ℤ))).d (n - 2 * (k : ℤ)) (n + 1 - 2 * (k : ℤ)) ≫
        inject G p (n + 1) k := by
  apply ModuleCat.hom_ext
  ext x i
  rcases i with ⟨i, hi⟩
  by_cases hik : i = k
  · subst i
    cases k with
    | zero =>
      simp [inject, FiniteColumns.differential, extend, restrict,
        GradedMixedCochainModels.differential, incoming]
    | succ j =>
      have hprev : (⟨j, by omega⟩ : Fin (j + 1 + 1)) ≠ Fin.last (j + 1) := by
        intro h
        have hv := congrArg Fin.val h
        omega
      simp [inject, FiniteColumns.differential, extend, restrict,
        GradedMixedCochainModels.differential, incoming, hprev]
  · have hilast : (⟨i, hi⟩ : Fin (k + 1)) ≠ Fin.last k := by
      intro h
      exact hik (congrArg Fin.val h)
    have hiklt : i < k := by omega
    cases i with
    | zero =>
      simp [inject, FiniteColumns.differential, extend, restrict,
        GradedMixedCochainModels.differential, incoming, hilast]
    | succ j =>
      have hj : j < k + 1 := by omega
      have hprev : (⟨j, hj⟩ : Fin (k + 1)) ≠ Fin.last k := by
        intro h
        have hv := congrArg Fin.val h
        omega
      simp [inject, FiniteColumns.differential, extend, restrict,
        GradedMixedCochainModels.differential, incoming, hilast, hprev, hj]

variable {G p} (M : NegativeCyclicModel G p)

/-- The actual new-weight complex injects as a cochain map into the next finite stage. -/
def injection (k : ℕ) : layer G p k ⟶ complex M (k + 1) :=
  CochainComplex.ofHom (fun n => inject G p n k) (fun n => by
    simp only [FiniteColumns.complex, layer, CochainComplex.of_d]
    exact inject_differential G p n k)

/-- The actual new-weight injection is killed by the original cochain bonding map. -/
@[reassoc]
theorem injection_bonding (k : ℕ) : injection M k ≫ bonding M (Nat.le_succ k) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  exact inject_cut G p n k

/-- The original new-weight/next-stage/current-stage cochain extension. -/
def sequence (k : ℕ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (injection M k) (bonding M (Nat.le_succ k)) (injection_bonding M k)

/-- The actual adjacent cochain extension is short exact in every original degree. -/
theorem sequence_shortExact (k : ℕ) : (sequence M k).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  exact termSequence_shortExact G p n k

/-- The actual adjacent finite bonding kernel is the new weight with its earned degree convention. -/
def kernelIso (k : ℕ) : layer G p k ≅ FiniteExtensions.interval M (Nat.le_succ k) :=
  (sequence_shortExact M k).fIsKernel.conePointUniqueUpToIso
    (kernelIsKernel (bonding M (Nat.le_succ k)))

/-- The earned kernel comparison has the actual new-weight injection into the next finite stage. -/
@[reassoc]
theorem kernelIso_inclusion (k : ℕ) :
    (kernelIso M k).hom ≫ FiniteExtensions.inclusion M (Nat.le_succ k) = injection M k :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.LastColumn

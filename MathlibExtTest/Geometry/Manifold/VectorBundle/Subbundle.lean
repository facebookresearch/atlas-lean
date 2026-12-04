/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.VectorBundle.Subbundle

import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Tests for smooth subbundles

These examples exercise the subbundle predicate and the local frame criterion on the whole bundle,
the zero subbundle, the line spanned by a nowhere-vanishing section, the span of the first members
of a global frame, and the openness of linear independence of smooth sections. They also check the
bound on the rank, a family with fibers of different dimensions, and a general field.
-/

@[expose] public section

open Bundle Module Set Submodule
open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.VectorBundle.Subbundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

-- The whole bundle is a smooth subbundle of full rank: the frames of the trivialisations of the
-- atlas are adapted.
example : IsContMDiffSubbundle I F ∞ (fun x : M ↦ (⊤ : Submodule ℝ (V x))) (finrank ℝ F) := by
  intro x
  let e := trivializationAt F V x
  let b := Module.finBasis ℝ F
  have hs := e.isLocalFrameOn_localFrame_baseSet I ∞ b
  refine ⟨e.baseSet, e.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x,
    e.localFrame b, Function.Embedding.refl _, hs, fun y hy ↦ ?_⟩
  exact (top_le_iff.1 (hs.generating hy)).symm

-- Edge case: the zero subbundle has rank zero, by the criterion with no sections.
example : IsContMDiffSubbundle I F ∞ (fun x : M ↦ (⊥ : Submodule ℝ (V x))) 0 :=
  (isContMDiffSubbundle_iff_exists_span (fun _ ↦ finrank_bot ℝ _)).2 fun _ ↦
    ⟨univ, isOpen_univ, mem_univ _, Fin.elim0, fun i ↦ i.elim0, fun y _ ↦ by simp⟩

-- The line spanned by a nowhere-vanishing smooth section has rank one.
example {σ : (x : M) → V x} (hσ : CMDiff ∞ (T% σ)) (hne : ∀ x, σ x ≠ 0) (x : M) :
    finrank ℝ (ℝ ∙ σ x) = 1 :=
  (isContMDiffSubbundle_span_singleton (I := I) hσ hne).finrank_eq x

-- The first `m` members of a smooth global frame span a smooth subbundle of rank `m`.
example {k m : ℕ} (hm : m ≤ k) {s : Fin k → (x : M) → V x}
    (hs : IsLocalFrameOn I F ∞ s univ) :
    IsContMDiffSubbundle I F ∞ (fun x ↦ span ℝ (range fun i : Fin m ↦ s (Fin.castLE hm i) x)) m :=
  isContMDiffSubbundle_span_range (fun _ ↦ contMDiffOn_univ.1 (hs.contMDiffOn _))
    fun x ↦ (hs.linearIndependent (mem_univ x)).comp _ (Fin.castLE_injective hm)

-- Linear independence of smooth sections is an open condition.
example {κ : Type*} {σ : κ → (x : M) → V x} (hσ : ∀ i, CMDiff ∞ (T% (σ i))) :
    IsOpen {y | LinearIndependent ℝ (σ · y)} := by
  simpa using isOpen_inter_setOf_linearIndependent isOpen_univ
    fun i ↦ (hσ i).continuous.continuousOn

-- A smooth subbundle is also a continuous one.
example {D : ∀ x, Submodule ℝ (V x)} {m : ℕ} (hD : IsContMDiffSubbundle I F ∞ D m) :
    IsContMDiffSubbundle I F 0 D m :=
  hD.of_le zero_le

-- The rank of a subbundle over a nonempty base is at most the rank of the bundle.
example {D : ∀ x, Submodule ℝ (V x)} {m : ℕ} (hD : IsContMDiffSubbundle I F ∞ D m) (x : M) :
    m ≤ finrank ℝ F := by
  have := VectorBundle.finiteDimensional ℝ F V x
  rw [← hD.finrank_eq x, ← VectorBundle.finrank_eq ℝ F V x]
  exact Submodule.finrank_le (D x)

-- A family whose fibers do not all have the same dimension is not a subbundle, whatever the rank:
-- here a family in the trivial line bundle over `ℝ` that is zero over `0` and everything over `1`.
example (D : ∀ x : ℝ, Submodule ℝ (Trivial ℝ ℝ x)) (hD₀ : D 0 = ⊥) (hD₁ : D 1 = ⊤) (m : ℕ) :
    ¬ IsContMDiffSubbundle 𝓘(ℝ) ℝ ∞ D m := by
  intro hD
  have h0 := hD.finrank_eq 0
  have h1 := hD.finrank_eq 1
  rw [hD₀, finrank_bot] at h0
  rw [hD₁, finrank_top] at h1
  have h1' : 1 = m := (finrank_self ℝ).symm.trans h1
  omega

-- Over a general complete field, the line spanned by a nowhere-vanishing section of class `C^n`
-- is a subbundle of rank one.
example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle 𝕜 G W] {n : ℕ∞ω} [ContMDiffVectorBundle n G W J]
    {σ : (x : N) → W x} (hσ : CMDiff n (T% σ)) (hne : ∀ x, σ x ≠ 0) :
    IsContMDiffSubbundle J G n (fun x ↦ 𝕜 ∙ σ x) 1 :=
  isContMDiffSubbundle_span_singleton hσ hne

end MathlibExtTest.Geometry.Manifold.VectorBundle.Subbundle

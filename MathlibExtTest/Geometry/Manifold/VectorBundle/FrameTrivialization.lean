/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Manifold.VectorBundle.FrameTrivialization

/-!
# Tests for local frames and local trivialisations

These examples complete independent vectors and sections to local frames, build the
trivialisation of a frame (including the case of a Euclidean model fiber with its standard
basis and a frame induced by a trivialisation of the atlas), and build the global
diffeomorphism defined by the constant frame of a trivial bundle.
-/

@[expose] public section

open Bundle Module Set
open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.VectorBundle.FrameTrivialization

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

-- A single nonzero vector of a fiber is the value of a member of a smooth local frame.
example (x : M) (v : V x) (hv : v ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (s : Fin (finrank ℝ F) → (y : M) → V y)
      (f : Unit ↪ Fin (finrank ℝ F)), IsLocalFrameOn I F ∞ s U ∧ s (f ()) x = v := by
  obtain ⟨U, hU, hxU, s, f, hs, hsv⟩ :=
    exists_isLocalFrameOn_apply_eq (I := I) (F := F) (n := ∞) x
      (v := fun _ : Unit ↦ v) (linearIndependent_unique_iff.2 hv)
  exact ⟨U, hU, hxU, s, f, hs, hsv ()⟩

-- Edge case: completing the empty family of sections gives a local frame near any point.
example (p : M) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ s : Fin (finrank ℝ F) → (x : M) → V x,
      IsLocalFrameOn I F ∞ s W := by
  obtain ⟨W, hW, hpW, -, s, -, hs, -⟩ :=
    exists_isLocalFrameOn_extend (I := I) (F := F) (n := ∞)
      (s₀ := (Empty.elim : Empty → (x : M) → V x))
      isOpen_univ (fun i ↦ i.elim) (mem_univ p) (linearIndependent_empty_type)
  exact ⟨W, hW, hpW, s, hs⟩

-- The trivialisation of a frame is linear on fibers, and its base set is the frame domain.
example {ι : Type*} [Fintype ι] {s : ι → (x : M) → V x} {U : Set M}
    (hs : IsLocalFrameOn I F ∞ s U) (hU : IsOpen U) (b : Basis ι ℝ F) :
    (hs.trivialization hU b).IsLinear ℝ ∧ (hs.trivialization hU b).baseSet = U :=
  ⟨inferInstance, rfl⟩

-- The frame induced by a trivialisation of the atlas gives back a trivialisation over the same
-- base set, which sends the frame to the basis.
example {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    {x : M} (hx : x ∈ e.baseSet) (i : ι) :
    ((e.isLocalFrameOn_localFrame_baseSet I ∞ b).trivialization e.open_baseSet b).baseSet =
        e.baseSet ∧
      (e.isLocalFrameOn_localFrame_baseSet I ∞ b).trivialization e.open_baseSet b
        ⟨x, e.localFrame b i x⟩ = (x, b i) :=
  ⟨rfl, (e.isLocalFrameOn_localFrame_baseSet I ∞ b).trivialization_apply_frame _ b hx i⟩

-- In simp normal form, the trivialisation of a frame sends the frame to the basis, and its
-- inverse sends the basis back to the frame.
example {ι : Type*} [Fintype ι] {s : ι → (x : M) → V x} {U : Set M}
    (hs : IsLocalFrameOn I F ∞ s U) (hU : IsOpen U) (b : Basis ι ℝ F) {x : M} (hx : x ∈ U)
    (i : ι) :
    hs.trivialization hU b ⟨x, s i x⟩ = (x, b i) ∧
      (hs.trivialization hU b).toOpenPartialHomeomorph.symm (x, b i) = ⟨x, s i x⟩ := by
  simp [hx]

end General

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {V : M → Type*} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin k)) V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle (EuclideanSpace ℝ (Fin k)) V] [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin k)) V I]

-- A smooth frame indexed by `Fin k`, with model fiber `ℝ^k`, gives a trivialisation over its
-- domain that sends the frame to the standard basis and is smooth in both directions.
example {s : Fin k → (x : M) → V x} {U : Set M} (hU : IsOpen U)
    (hs : IsLocalFrameOn I (EuclideanSpace ℝ (Fin k)) ∞ s U) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin k))
        (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin k)) V → M),
      e.baseSet = U ∧
      (∀ x ∈ U, ∀ i, e ⟨x, s i x⟩ = (x, EuclideanSpace.single i 1)) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) ∞ e e.source ∧
      ContMDiffOn (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) ∞ e.toOpenPartialHomeomorph.symm e.target := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  refine ⟨hs.trivialization hU b, rfl, fun x hx i ↦ ?_, hs.contMDiffOn_trivialization hU b,
    hs.contMDiffOn_trivialization_symm hU b⟩
  rw [hs.trivialization_apply_frame hU b hx i]
  simp [b]

end Euclidean

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)

omit [FiniteDimensional ℝ F] [Fintype ι] in
/-- The constant sections `x ↦ b i` form a smooth global frame of the trivial bundle. -/
private theorem isLocalFrameOn_const :
    IsLocalFrameOn I F ∞ (fun i (_ : M) ↦ (b i : F)) (V := Trivial M F) univ where
  linearIndependent _ := b.linearIndependent
  generating _ := b.span_eq.ge
  contMDiffOn i := by
    intro x _
    rw [(trivializationAt F (Trivial M F) x).contMDiffWithinAt_section_iff _
      (FiberBundle.mem_baseSet_trivializationAt' x)]
    exact contMDiffWithinAt_const

-- The constant frame of the trivial bundle gives a global diffeomorphism with `M × F` that
-- sends the frame vector `b i` over `x` to `(x, b i)`.
example (x : M) (i : ι) :
    (isLocalFrameOn_const (I := I) b).diffeomorphProd b ⟨x, b i⟩ = (x, b i) :=
  (isLocalFrameOn_const b).diffeomorphProd_apply_frame b x i

-- Its inverse sends `(x, w)` to the combination of the frame with the coordinates of `w`, which
-- here is `w` itself.
example (x : M) (w : F) :
    ((isLocalFrameOn_const (I := I) b).diffeomorphProd b).symm (x, w) = ⟨x, w⟩ := by
  rw [IsLocalFrameOn.diffeomorphProd_symm_apply]
  exact congrArg (TotalSpace.mk' F x) (b.sum_repr w)

-- In simp normal form, the diffeomorphism sends the frame to the basis.
example (x : M) (i : ι) :
    (isLocalFrameOn_const (I := I) b).diffeomorphProd b ⟨x, b i⟩ = (x, b i) := by
  simp

end Trivial

end MathlibExtTest.Geometry.Manifold.VectorBundle.FrameTrivialization

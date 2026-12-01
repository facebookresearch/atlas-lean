/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.VectorBundle.Constructions
public import MathlibExt.Geometry.Manifold.VectorBundle.GlobalTensoriality

/-!
# Tests for operators on sections that are linear over functions

These examples build the identity and multiplication by a smooth function as operators linear over
functions, use locality and pointwise vanishing, treat continuous sections (`n = 0`), and identify
the fiberwise maps of multiplication by a function on the trivial line bundle over `ℝ`.
-/

@[expose] public section

open Bundle ContMDiffSection
open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.VectorBundle.GlobalTensoriality

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞}

-- The identity operator, built from the identity maps of the fibers.
example : (fiberwiseLinearMap (n := n) (I := I) (F' := F) (W := V) (fun _ ↦ LinearMap.id)
    fun s ↦ s.contMDiff) = LinearMap.id :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ rfl

-- Multiplication by a fixed `C^n` function, as an operator linear over functions.
example (g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    fiberwiseLinearMap (F' := F) (fun x ↦ g x • LinearMap.id)
      (fun s ↦ g.contMDiff.smul_section s.contMDiff) s x = g x • s x :=
  rfl

variable [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

-- An operator linear over functions is in particular `ℝ`-linear.
example (Φ : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^n⟮I; F', W⟯) (r : ℝ) (s : Cₛ^n⟮I; F, V⟯) :
    Φ.restrictScalars ℝ (r • s) = r • Φ s :=
  map_smul _ r s

-- Locality: two sections equal near `x` have the same image at `x`.
example (Φ : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^n⟮I; F', W⟯) {s s' : Cₛ^n⟮I; F, V⟯}
    {x : M} (h : ∀ᶠ y in 𝓝 x, s y = s' y) : Φ s x = Φ s' x :=
  map_apply_eq_of_eventuallyEq Φ h

-- Pointwise vanishing, for continuous sections (`n = 0`) of a bundle of finite rank.
example [FiniteDimensional ℝ F]
    (Φ : Cₛ^((0 : ℕ∞))⟮I; F, V⟯ →ₗ[C^((0 : ℕ∞))⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^((0 : ℕ∞))⟮I; F', W⟯)
    {s : Cₛ^((0 : ℕ∞))⟮I; F, V⟯} {x : M} (hs : s x = 0) : Φ s x = 0 :=
  have : ContMDiffVectorBundle ((0 : ℕ∞) : ℕ∞ω) F V I :=
    ContMDiffVectorBundle.of_le (n := 0) (by simp)
  map_apply_eq_zero_of_apply_eq_zero Φ hs

-- Two sections with the same value at `x` have the same image at `x`.
example [ContMDiffVectorBundle n F V I] [FiniteDimensional ℝ F]
    (Φ : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^n⟮I; F', W⟯) {s s' : Cₛ^n⟮I; F, V⟯} {x : M}
    (h : s x = s' x) : Φ s x = Φ s' x :=
  map_apply_eq_of_apply_eq Φ h

end General

-- On the trivial line bundle over `ℝ`, the fiberwise maps of multiplication by a smooth function
-- `g` are multiplication by the values of `g`.
example (g : C^(⊤ : ℕ∞)⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (L : ∀ x : ℝ, Trivial ℝ ℝ x →L[ℝ] Trivial ℝ ℝ x)
    (hL : ∀ (s : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯) x, (g • s) x = L x (s x)) (x : ℝ) :
    L x (1 : ℝ) = (g x : ℝ) := by
  let Φ : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯ →ₗ[C^(⊤ : ℕ∞)⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯]
      Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯ :=
    fiberwiseLinearMap (fun x ↦ g x • LinearMap.id)
      (fun s ↦ g.contMDiff.smul_section s.contMDiff)
  obtain ⟨L', -, huniq⟩ := exists_unique_continuousLinearMap_map_apply Φ
  have hg : (fun x : ℝ ↦ (g x • ContinuousLinearMap.id ℝ (Trivial ℝ ℝ x))) = L' :=
    huniq _ fun _ _ ↦ rfl
  rw [huniq L hL, ← hg]
  simp

end MathlibExtTest.Geometry.Manifold.VectorBundle.GlobalTensoriality

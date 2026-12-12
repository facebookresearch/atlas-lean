/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Locally finite vectors and generalized eigenspaces

An endomorphism need not act on a finite-dimensional space for some of its vectors to have
finite-dimensional orbit spans. Over an algebraically closed field, these vectors are precisely
the finite sums of vectors from generalized eigenspaces.

## Main results

* `Module.End.locallyFiniteSubmodule`: the vectors with finite-dimensional orbit span.
* `Module.End.locallyFiniteSubmodule_eq_iSup_maxGenEigenspace`: a description of this subspace
  by generalized eigenspaces.
-/

public section

open Submodule

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev orbitSpan (T : End K V) (x : V) := span K (Set.range fun n : ℕ ↦ (T ^ n) x)

private theorem orbitSpan_invariant (T : End K V) (x : V) : orbitSpan T x ∈ T.invtSubmodule := by
  rw [mem_invtSubmodule]
  apply span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact subset_span ⟨n + 1, by simp only [pow_succ', mul_apply_eq_comp]⟩

private theorem finite_orbit_of_mem (T : End K V) (U : Submodule K V) (hU : U ∈ T.invtSubmodule)
    [FiniteDimensional K U] {x : V} (hx : x ∈ U) : FiniteDimensional K (orbitSpan T x) := by
  apply finiteDimensional_of_le (S₂ := U)
  apply span_le.mpr
  rintro _ ⟨n, rfl⟩
  change (T ^ n) x ∈ U
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hU ih

/-- **Locally finite vectors of an endomorphism.** This is the subspace of vectors $x$ for which
$x,Tx,T^2x,\ldots$ span a finite-dimensional space. -/
def locallyFiniteSubmodule (T : End K V) : Submodule K V where
  carrier := {x | FiniteDimensional K (span K (Set.range fun n : ℕ ↦ (T ^ n) x))}
  zero_mem' := finite_orbit_of_mem T ⊥ (invtSubmodule.bot_mem T) (zero_mem _)
  add_mem' {x y} hx hy := by
    let U := orbitSpan T x
    let W := orbitSpan T y
    have : FiniteDimensional K U := hx
    have : FiniteDimensional K W := hy
    apply finite_orbit_of_mem T (U ⊔ W) (invtSubmodule.sup_mem (orbitSpan_invariant T x)
      (orbitSpan_invariant T y))
    exact add_mem_sup (subset_span ⟨0, by simp⟩) (subset_span ⟨0, by simp⟩)
  smul_mem' c x hx := by
    have : FiniteDimensional K (orbitSpan T x) := hx
    apply finite_orbit_of_mem T _ (orbitSpan_invariant T x)
    exact (orbitSpan T x).smul_mem c (subset_span ⟨0, by simp⟩)

@[simp] theorem mem_locallyFiniteSubmodule (T : End K V) (x : V) :
    x ∈ T.locallyFiniteSubmodule ↔ FiniteDimensional K (span K (Set.range fun n : ℕ ↦ (T ^ n) x)) :=
  Iff.rfl

private theorem generalized_mem_locallyFinite (T : End K V) (a : K) :
    T.maxGenEigenspace a ≤ T.locallyFiniteSubmodule := by
  intro x hx
  obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace a x).mp hx
  clear hx
  induction n generalizing x with
  | zero =>
    have hx₀ : x = 0 := by simpa using hn
    exact hx₀ ▸ T.locallyFiniteSubmodule.zero_mem
  | succ n ih =>
    let y := (T - a • 1) x
    have hy : ((T - a • 1) ^ n) y = 0 := by simpa only [pow_succ, mul_apply_eq_comp, y] using hn
    have hyl : FiniteDimensional K (orbitSpan T y) := ih hy
    let U := orbitSpan T y ⊔ K ∙ x
    have hxin : x ∈ U := (le_sup_right : K ∙ x ≤ U) (mem_span_singleton_self x)
    have hyin : y ∈ U := (le_sup_left : orbitSpan T y ≤ U) (subset_span ⟨0, by simp⟩)
    apply finite_orbit_of_mem T U _ hxin
    change orbitSpan T y ⊔ K ∙ x ≤ U.comap T
    apply sup_le
    · exact (show orbitSpan T y ≤ (orbitSpan T y).comap T from orbitSpan_invariant T y).trans
        (comap_mono le_sup_left)
    · apply (span_singleton_le_iff_mem _ _).mpr
      change T x ∈ U
      have hTx : T x = y + a • x := by simp [y, LinearMap.sub_apply]
      exact hTx ▸ U.add_mem hyin (U.smul_mem a hxin)

/-- **Locally finite vectors are the sum of the generalized eigenspaces.** For an endomorphism
over an algebraically closed field, the subspace of vectors whose iterates span a finite-dimensional
space is the sum of all generalized eigenspaces. The ambient space may be infinite-dimensional.
The sum is algebraic, so each vector uses only finitely many eigenvalues.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[8.22(c), p. 309](https://linear.axler.net/LADR4e.pdf#page=323), for the spanning conclusion on
nonzero finite-dimensional complex spaces. The characterization of the locally finite part in
arbitrary dimension, including zero, over an algebraically closed field is derived here. -/
theorem locallyFiniteSubmodule_eq_iSup_maxGenEigenspace [IsAlgClosed K] (T : End K V) :
    T.locallyFiniteSubmodule = ⨆ a : K, T.maxGenEigenspace a := by
  apply le_antisymm _ (iSup_le (generalized_mem_locallyFinite T))
  intro x hx
  let U := orbitSpan T x
  have : FiniteDimensional K U := hx
  have hU : ∀ u ∈ U, T u ∈ U :=
    T.mem_invtSubmodule_iff_forall_mem_of_mem.mp (orbitSpan_invariant T x)
  let S : End K U := T.restrict hU
  have hspan : U = ⨆ a : K, (S.maxGenEigenspace a).map U.subtype := by
    rw [← Submodule.map_iSup, S.iSup_maxGenEigenspace_eq_top, map_subtype_top]
  have hle : U ≤ ⨆ a : K, T.maxGenEigenspace a := by
    rw [hspan]
    apply iSup_mono
    intro a
    rw [maxGenEigenspace, T.genEigenspace_restrict U ⊤ a hU]
    exact map_comap_le _ _
  exact hle (subset_span ⟨0, by simp⟩ : x ∈ U)

end Module.End

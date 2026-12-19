/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.DirectSum.Module

/-!
# Diagonalizability from kernels and ranges of scalar shifts

On an eigenbasis, each basis vector is either killed by a given shift or belongs to its range.
Conversely, if the kernel of a shift meets its range trivially, any vector killed by a power of
the shift is killed already by the shift itself.

## Main results

* `Module.End.exists_eigenbasis_iff_forall_isCompl_ker_range_sub_smul`: an eigenbasis exists
  exactly when the kernel and range of every scalar shift are complementary.
-/

@[expose] public section

namespace Module.End

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **Diagonalizability and complementary kernels and ranges of shifts.** An endomorphism $T$ of a
finite-dimensional vector space over an algebraically closed field $K$ has a basis of eigenvectors
if and only if, for every $a\in K$, the kernel and range of $T-aI$ are complementary subspaces.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 5, p. 172](https://linear.axler.net/LADR4e.pdf#page=186), for complex vector spaces,
with the eigenbasis formulation from [5.55(a)–(b), p. 165](https://linear.axler.net/LADR4e.pdf#page=179).
The extension to other algebraically closed fields is derived here. -/
theorem exists_eigenbasis_iff_forall_isCompl_ker_range_sub_smul (T : End K V) :
    (∃ (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
      ∀ i, T.HasEigenvector (μ i) (b i)) ↔
    ∀ a : K, IsCompl (LinearMap.ker (T - a • 1)) (LinearMap.range (T - a • 1)) := by
  classical
  constructor
  · rintro ⟨b, μ, hb⟩ a
    let A := T - a • 1
    have hsup : A.ker ⊔ A.range = ⊤ := by
      apply top_unique
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hAi : A (b i) = (μ i - a) • b i := by simp [A, (hb i).apply_eq_smul, sub_smul]
      by_cases he : μ i = a
      · apply Submodule.mem_sup_left
        exact LinearMap.mem_ker.mpr (by simp [hAi, he])
      · apply Submodule.mem_sup_right
        apply (A.range.smul_mem_iff (sub_ne_zero.mpr he)).mp
        exact ⟨b i, hAi⟩
    change IsCompl A.ker A.range
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr hsup⟩
    have hdim := A.finrank_range_add_finrank_ker
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.ker A.range
    rw [hsup, finrank_top] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro h
    have hle (a : K) : T.maxGenEigenspace a ≤ T.eigenspace a := by
      let A := T - a • 1
      intro x hx
      obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace a x).mp hx
      change (A ^ n) x = 0 at hn
      clear hx
      rw [eigenspace_def]
      change A x = 0
      induction n generalizing x with
      | zero =>
        have : x = 0 := by simpa using hn
        simp [this]
      | succ n ih =>
        apply Submodule.disjoint_def.mp (h a).disjoint (A x) _ (LinearMap.mem_range_self A x)
        exact ih (x := A x) (by simpa only [pow_succ, mul_apply_eq_comp] using hn)
    have htop : ⨆ a : K, T.eigenspace a = ⊤ :=
      top_unique (T.iSup_maxGenEigenspace_eq_top ▸ iSup_mono hle)
    have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      T.eigenspaces_iSupIndep htop
    let bs := fun a : K ↦ Module.Free.chooseBasis K (T.eigenspace a)
    let b := hI.collectedBasis bs
    let e := b.indexEquiv (finBasis K V)
    refine ⟨b.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ⟨?_, (b.reindex e).ne_zero i⟩⟩
    rw [Basis.reindex_apply]
    exact hI.collectedBasis_mem bs (e.symm i)

end Module.End

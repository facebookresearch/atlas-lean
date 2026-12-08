/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialPrefixModules
public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppLimitComparison
public import Mathlib.Data.Finset.Lattice.Fold
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero diagonal outside the native finitely supported limit image

In each finite prefix, the original diagonal places a fixed nonzero
coefficient in its matching coordinate. These actual finite coefficient
families commute with every original prefix restriction, and therefore
give an actual element of the chosen coefficient-system limit.

Its support at stage n contains n. No single finite support can bound
all stages, so the earned native coefficient-limit image criterion proves
that this literal diagonal has no preimage. This is an actual failure of
the ordinary coefficient comparison, with split original bonds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialFinsuppDiagonalLimit

universe u

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

abbrev A := SequentialPrefixModules.tower M
abbrev mapped := SequentialFinsuppLimitComparison.mapped (A M)

def stage (x : M) (n : ℕ) : ℕ →₀ (Fin (n + 1) → M) :=
  Finsupp.onFinset (Finset.range (n + 1)) (fun i j => if i = j.val then x else 0)
    (fun i hi => by
      by_contra hn
      apply hi
      funext j
      have hij : i ≠ j.val := by
        intro h
        exact hn (Finset.mem_range.mpr (by simpa only [h] using j.isLt))
      exact if_neg hij)

@[simp]
theorem stage_apply (x : M) (n i : ℕ) (j : Fin (n + 1)) :
    stage M x n i j = if i = j.val then x else 0 := rfl

theorem stage_compatible (x : M) {n m : ℕᵒᵖ} (f : n ⟶ m) :
    ((mapped M).map f).hom (stage M x (unop n)) = stage M x (unop m) := by
  ext i j
  rfl

def diagonal (x : M) : limit (mapped M) :=
  SequentialElementLimits.lift (mapped M) (fun n => stage M x (unop n))
    (fun f => stage_compatible M x f)

@[simp]
theorem diagonal_projection (x : M) (n : ℕ) :
    (limit.π (mapped M) (op n)).hom (diagonal M x) = stage M x n :=
  SequentialElementLimits.lift_projection _ _ _ _

theorem stage_last_mem_support (x : M) (hx : x ≠ 0) (n : ℕ) : n ∈ (stage M x n).support := by
  apply Finsupp.mem_support_iff.mpr
  intro h
  have hh := congrArg (fun v => v (Fin.last n)) h
  exact hx (by simpa only [stage_apply, Fin.val_last, if_pos rfl, Pi.zero_apply] using hh)

/-- The literal diagonal cannot have a common finite support bound. -/
theorem not_uniformSupport (x : M) (hx : x ≠ 0) :
    ¬ SequentialFinsuppLimitComparison.UniformSupport (A M) (diagonal M x) := by
  rintro ⟨S, hS⟩
  let n := S.sup (fun i : ℕ => i) + 1
  have hn : n ∈ S := by
    apply hS (op n)
    rw [diagonal_projection]
    exact stage_last_mem_support M x hx n
  have hb := Finset.le_sup (s := S) (f := fun i : ℕ => i) hn
  change S.sup (fun i : ℕ => i) + 1 ≤ S.sup (fun i : ℕ => i) at hb
  omega

theorem diagonal_not_mem_range (x : M) (hx : x ≠ 0) :
    diagonal M x ∉ LinearMap.range (SequentialFinsuppLimitComparison.comparison (A M)).hom := by
  rw [SequentialFinsuppLimitComparison.mem_range_iff_uniformSupport]
  exact not_uniformSupport M x hx

theorem comparison_not_epi (x : M) (hx : x ≠ 0) :
    ¬ Epi (SequentialFinsuppLimitComparison.comparison (A M)) := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective _).mp h
  obtain ⟨y, hy⟩ := hs (diagonal M x)
  exact diagonal_not_mem_range M x hx ⟨y, hy⟩

theorem diagonal_ne_zero (x : M) (hx : x ≠ 0) : diagonal M x ≠ 0 := by
  intro h
  have hh := congrArg (fun y => ((limit.π (mapped M) (op 0)).hom y) 0 (Fin.last 0)) h
  exact hx (by simpa only [diagonal_projection, stage_apply, Fin.val_last,
    if_pos rfl, map_zero, Finsupp.zero_apply, Pi.zero_apply] using hh)

end ModuleCat.SequentialFinsuppDiagonalLimit

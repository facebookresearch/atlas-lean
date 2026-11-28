/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.AxSenTate
import MathlibExt.NumberTheory.Padics.CyclotomicEigenspaceVanishing
import Mathlib.NumberTheory.Padics.Complex

/-!
# Tests for the Ax–Sen–Tate theorem

The image of an element of `E` is fixed; `C_p ^ Gal(ℚ̄_p / ℚ_p) = ℚ_p` for the completion of
`ℚ̄_p`, first given that `Gal(ℚ̄_p / ℚ_p)` preserves the norm and then with no hypothesis (also
for the Galois action on `ℂ_p`); the form for a closed subgroup; and `C_p ^ Gal(ℚ̄_p / K) = K` for
a finite extension `K` of `ℚ_p`.
-/

open UniformSpace

variable (p : ℕ) [Fact p.Prime]

/-- The image in the completion of an element of `E` is fixed by every isometric `σ ∈ Gal(L / E)`. -/
example {L E : Type*} [NormedField L] [Field E] [Algebra E L] (σ : L ≃ₐ[E] L)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (a : E) :
    Completion.map σ ((algebraMap E L a : L) : Completion L) = (algebraMap E L a : L) :=
  AxSenTate.map_eq_of_mem_closure σ hσ (subset_closure ⟨a, rfl⟩)

/-- `‖p‖ < 1` in `ℚ̄_p`. -/
theorem norm_natCast_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [show ((p : ℕ) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) by simp,
    PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

/-- `C_p ^ Gal(ℚ̄_p / ℚ_p) = ℚ_p`, for the completion of `ℚ̄_p`, given that `Gal(ℚ̄_p / ℚ_p)`
preserves the norm. -/
example (hσ : ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p), ‖σ x‖ = ‖x‖)
    (x : Completion (PadicAlgCl p)) :
    (∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, Completion.map σ x = x) ↔
      x ∈ Set.range fun a : ℚ_[p] =>
        ((algebraMap ℚ_[p] (PadicAlgCl p) a : PadicAlgCl p) : Completion (PadicAlgCl p)) :=
  AxSenTate.forall_map_eq_iff_mem_range hσ p (norm_natCast_p_lt_one p) x

/-- For a closed subgroup `H` of `Gal(ℚ̄_p / ℚ_p)`, the fixed points of `H` in the completion of
`ℚ̄_p` are the closure of the fixed field of `H`. -/
example (hσ : ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p), ‖σ x‖ = ‖x‖)
    (H : ClosedSubgroup Gal(PadicAlgCl p/ℚ_[p])) (x : Completion (PadicAlgCl p)) :
    (∀ σ ∈ H, Completion.map σ x = x) ↔
      x ∈ closure (Set.range fun a : IntermediateField.fixedField
        (H : Subgroup Gal(PadicAlgCl p/ℚ_[p])) => ((a : PadicAlgCl p) : Completion (PadicAlgCl p))) :=
  AxSenTate.forall_mem_map_eq_iff_mem_closure_fixedField H hσ p (norm_natCast_p_lt_one p) x

/-- `C_p ^ Gal(ℚ̄_p / ℚ_p) = ℚ_p`, with no hypothesis: every `σ` preserves the spectral norm. -/
example (x : ℂ_[p]) :
    (∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, Completion.map σ x = x) ↔
      x ∈ Set.range fun a : ℚ_[p] =>
        ((algebraMap ℚ_[p] (PadicAlgCl p) a : PadicAlgCl p) : ℂ_[p]) :=
  AxSenTate.forall_map_eq_iff_mem_range (fun σ y => (spectralNorm_eq_of_equiv σ y).symm) p
    (norm_natCast_p_lt_one p) x

/-- The same statement for the action `σ • x` of `Gal(ℚ̄_p / ℚ_p)` on `ℂ_p`, which is
`Completion.map σ x` by definition. -/
example (x : ℂ_[p]) :
    (∀ σ : PadicComplex.Gal p, σ • x = x) ↔
      x ∈ Set.range fun a : ℚ_[p] =>
        ((algebraMap ℚ_[p] (PadicAlgCl p) a : PadicAlgCl p) : ℂ_[p]) :=
  AxSenTate.forall_map_eq_iff_mem_range (fun σ y => (spectralNorm_eq_of_equiv σ y).symm) p
    (norm_natCast_p_lt_one p) x

/-- `C_p ^ Gal(ℚ̄_p / K) = K` for a finite extension `K` of `ℚ_p` in `ℚ̄_p`, with no hypothesis,
from `AxSenTate.forall_map_eq_iff_mem_range_of_isComplete`: every `σ` preserves the spectral norm,
`‖p‖ < 1`, and `K` is complete, being finite-dimensional over `ℚ_[p]`. -/
example (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] (x : ℂ_[p]) :
    (∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, Completion.map σ x = x) ↔
      x ∈ Set.range fun a : K => ((a : PadicAlgCl p) : ℂ_[p]) := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  refine AxSenTate.forall_map_eq_iff_mem_range_of_isComplete
    (fun σ y => (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) y).symm) p ?_ ?_ x
  · rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  · have : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[p] K
    rw [show Set.range (algebraMap K (PadicAlgCl p)) = (K : Set (PadicAlgCl p)) from
      Subtype.range_coe]
    exact completeSpace_coe_iff_isComplete.mp this

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppCoefficient
public import MathlibExt.Algebra.Category.ModuleCat.SequentialElementLimits

/-!
# The uniform-support image of the native coefficient-limit comparison

The actual limit.post map sends a finitely supported family of limit
coefficients to its original compatible stage families. Every stage
support is bounded by the single original finite support.

Conversely a compatible stage family with one common finite support has
actual native limit elements in each coefficient column. Those original
columns assemble into a finitely supported limit coefficient, whose native
comparison is precisely the given family. Thus uniform finite support is
an earned exact image criterion for the actual coefficient-limit map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialFinsuppLimitComparison

universe u

variable {R : Type u} [CommRing R] (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)

abbrev F := SequentialFinsuppCoefficient.functor R
abbrev mapped := A ⋙ F (R := R)

/-- This is the original native coefficient-limit map, not a selected
map after identifying its source and target with matrix spaces. -/
def comparison : (F (R := R)).obj (limit A) ⟶ limit (mapped A) :=
  limit.post A (F (R := R))

@[simp]
theorem projection_coefficient (x : ℕ →₀ limit A) (n : ℕᵒᵖ) (i : ℕ) :
    ((limit.π (mapped A) n).hom ((comparison A).hom x)) i = (limit.π A n).hom (x i) := by
  change ((comparison A ≫ limit.π (mapped A) n).hom x) i = _
  rw [comparison, limit.post_π]
  rfl

def UniformSupport (y : limit (mapped A)) : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕᵒᵖ, ((limit.π (mapped A) n).hom y).support ⊆ S

/-- The original coefficient support bounds every actual projected
stage support under native limit.post. -/
theorem comparison_support (x : ℕ →₀ limit A) (n : ℕᵒᵖ) :
    ((limit.π (mapped A) n).hom ((comparison A).hom x)).support ⊆ x.support := by
  intro i hi
  by_contra h
  have hx : x i = 0 := Finsupp.notMem_support_iff.mp h
  exact (Finsupp.mem_support_iff.mp hi) (by rw [projection_coefficient, hx, map_zero])

theorem column_compatible (y : limit (mapped A)) (i : ℕ)
    {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (A.map f).hom (((limit.π (mapped A) n).hom y) i) = ((limit.π (mapped A) m).hom y) i := by
  have h := congrArg (fun x => x i) (SequentialElementLimits.projection_compatible (mapped A) y f)
  exact h

def column (y : limit (mapped A)) (i : ℕ) : limit A :=
  SequentialElementLimits.lift A (fun n => ((limit.π (mapped A) n).hom y) i)
    (fun f => column_compatible A y i f)

@[simp]
theorem column_projection (y : limit (mapped A)) (i : ℕ) (n : ℕᵒᵖ) :
    (limit.π A n).hom (column A y i) = ((limit.π (mapped A) n).hom y) i :=
  SequentialElementLimits.lift_projection _ _ _ _

theorem column_zero_of_outside_support (y : limit (mapped A)) (S : Finset ℕ)
    (hS : ∀ n : ℕᵒᵖ, ((limit.π (mapped A) n).hom y).support ⊆ S) (i : ℕ) (hi : i ∉ S) :
    column A y i = 0 := by
  apply SequentialElementLimits.ext A
  intro n
  rw [column_projection, map_zero]
  exact Finsupp.notMem_support_iff.mp (fun h => hi (hS n h))

/-- The inverse-image candidate uses actual native limit columns and
the earned common finite support, with no assumed output preimage. -/
def preimage (y : limit (mapped A)) (S : Finset ℕ)
    (hS : ∀ n : ℕᵒᵖ, ((limit.π (mapped A) n).hom y).support ⊆ S) : ℕ →₀ limit A :=
  Finsupp.onFinset S (column A y) (fun i hi => by
    by_contra h
    exact hi (column_zero_of_outside_support A y S hS i h))

theorem comparison_preimage (y : limit (mapped A)) (S : Finset ℕ)
    (hS : ∀ n : ℕᵒᵖ, ((limit.π (mapped A) n).hom y).support ⊆ S) :
    (comparison A).hom (preimage A y S hS) = y := by
  apply SequentialElementLimits.ext (mapped A)
  intro n
  apply Finsupp.ext
  intro i
  rw [projection_coefficient]
  change (limit.π A n).hom (column A y i) = _
  exact column_projection A y i n

/-- This is the exact range of the original native comparison, in
terms of its actual chosen limit projections. -/
theorem mem_range_iff_uniformSupport (y : limit (mapped A)) :
    y ∈ LinearMap.range (comparison A).hom ↔ UniformSupport A y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.support, comparison_support A x⟩
  · rintro ⟨S, hS⟩
    exact ⟨preimage A y S hS, comparison_preimage A y S hS⟩

/-- Native limit projections also show that the actual coefficient-limit
map is always injective. Its surjectivity is the uniform-support condition. -/
theorem comparison_injective : Function.Injective (comparison A).hom := by
  intro x y h
  apply Finsupp.ext
  intro i
  apply SequentialElementLimits.ext A
  intro n
  have hp := congrArg (fun z => ((limit.π (mapped A) n).hom z) i) h
  simpa only [projection_coefficient] using hp

instance comparison_mono : Mono (comparison A) :=
  (ModuleCat.mono_iff_injective _).mpr (comparison_injective A)

end ModuleCat.SequentialFinsuppLimitComparison

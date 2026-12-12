/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The finite-span range of the full-function tensor comparison

A tensor evaluates to a function whose values all lie in one finitely generated submodule.
Conversely, a single finite family spanning all values gives a preimage tensor: choose
coefficients of the family at each point and use them as scalar functions.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable {R M X : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private theorem eval_sum_tmul {ι : Type*} [Fintype ι] (b : ι → M) (c : ι → X → R) (x : X) :
    piScalarRightHom R R M X (∑ i, b i ⊗ₜ[R] c i) x = ∑ i, c i x • b i := by
  rw [map_sum, Finset.sum_apply]
  simp only [piScalarRightHom_tmul]

/-- A function with values in the span of a specified finite family is the evaluation of
the sum of those vectors tensored with their scalar coefficient functions. -/
theorem exists_piScalarRightHom_sum_tmul_eq_of_mem_span {ι : Type*} [Fintype ι]
    (b : ι → M) (f : X → M) (hf : ∀ x, f x ∈ Submodule.span R (Set.range b)) :
    ∃ c : ι → X → R, piScalarRightHom R R M X (∑ i, b i ⊗ₜ[R] c i) = f := by
  have h (x : X) : ∃ c : ι → R, ∑ i, c i • b i = f x :=
    (Submodule.mem_span_range_iff_exists_fun (R := R)).mp (hf x)
  choose c hc using h
  exact ⟨fun i x ↦ c x i, funext fun x ↦ (eval_sum_tmul b _ x).trans (hc x)⟩

/-- The image of the full-function tensor comparison consists exactly of the functions
whose entire range lies in a single finitely generated submodule. -/
theorem mem_range_piScalarRightHom_iff (f : X → M) :
    f ∈ (piScalarRightHom R R M X).range ↔
      ∃ P : Submodule R M, P.FG ∧ Set.range f ⊆ (P : Set M) := by
  classical
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := TensorProduct.exists_finset z
    let b (i : t) := i.val.1
    let c (i : t) := i.val.2
    have hz : z = ∑ i : t, b i ⊗ₜ[R] c i :=
      ht.trans (t.sum_coe_sort (fun p ↦ p.1 ⊗ₜ[R] p.2)).symm
    refine ⟨Submodule.span R (Set.range b), Submodule.fg_span (Set.finite_range b), ?_⟩
    rintro _ ⟨x, rfl⟩
    change piScalarRightHom R R M X z x ∈ Submodule.span R (Set.range b)
    rw [hz, eval_sum_tmul]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨P, ⟨t, ht⟩, hf⟩
    let b : t → M := Subtype.val
    have hb : Set.range b = (t : Set M) := by ext y; simp [b]
    have h (x : X) : f x ∈ Submodule.span R (Set.range b) := by
      rw [hb, ht]
      exact hf ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := exists_piScalarRightHom_sum_tmul_eq_of_mem_span b f h
    exact ⟨∑ i, b i ⊗ₜ[R] c i, hc⟩

end TensorProduct

namespace Subalgebra

/-- For the full scalar function algebra, the range of simultaneous algebra evaluation
consists exactly of functions with values in one finitely generated submodule. -/
theorem mem_tensorEvalPi_top_range_iff_exists_fg {R B X : Type*}
    [CommSemiring R] [Semiring B] [Algebra R B] (f : X → B) :
    f ∈ ((⊤ : Subalgebra R (X → R)).tensorEvalPi B).range ↔
      ∃ P : Submodule R B, P.FG ∧ Set.range f ⊆ (P : Set B) := by
  let S : Subalgebra R (X → R) := ⊤
  let e := (Subalgebra.topEquiv (R := R) (A := X → R)).toLinearEquiv.rTensor B ≪≫ₗ
    TensorProduct.comm R (X → R) B
  have h : (S.tensorEvalPi B).toLinearMap =
      (TensorProduct.piScalarRightHom R R B X).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro s b
    funext x
    change S.tensorEvalPi B (s ⊗ₜ[R] b) x =
      TensorProduct.piScalarRightHom R R B X (b ⊗ₜ[R] s.val) x
    simp
  rw [AlgHom.mem_range]
  change (∃ z, (S.tensorEvalPi B).toLinearMap z = f) ↔ _
  rw [h, ← (TensorProduct.mem_range_piScalarRightHom_iff (R := R) f), LinearMap.mem_range]
  exact (e.surjective.exists (p := fun z ↦ TensorProduct.piScalarRightHom R R B X z = f)).symm

end Subalgebra

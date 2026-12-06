/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationQuotientFiniteGeneration
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.EquivFin

/-!
# The index type matters in the finite-generation criterion

The ideal of all variables in `ℚ[X₀, X₁, …]` is not finitely generated. Evaluation
with coefficients in its quotient is injective on functions on a singleton, but
not on functions indexed by the elements of the ideal itself.
-/

open MvPolynomial

noncomputable section

namespace FunctionEvaluationQuotientFiniteGenerationTest

private abbrev R := MvPolynomial ℕ ℚ
private abbrev I : Ideal R := Ideal.span (Set.range (X : ℕ → R))

private theorem not_fg : ¬ I.FG := by
  classical
  intro h
  obtain ⟨g, hg⟩ := h
  have hconst : I ≤ RingHom.ker (constantCoeff : R →+* ℚ) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change constantCoeff (X i : R) = 0
    simp only [constantCoeff_X]
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (g.biUnion MvPolynomial.vars)
  let assign : ℕ → ℚ := fun k ↦ if k = n then 1 else 0
  let specialize : R →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) assign
  have hspan : Ideal.span (g : Set R) ≤ RingHom.ker specialize := by
    refine Ideal.span_le.mpr fun p hp ↦ ?_
    have hz : ∀ k ∈ p.vars, assign k = 0 := by
      intro k hk
      have hne : k ≠ n := fun he ↦ hn (Finset.mem_biUnion.mpr ⟨p, hp, he ▸ hk⟩)
      exact ite_eq_right hne
    have hpI : p ∈ I := hg ▸ Ideal.subset_span hp
    change specialize p = 0
    exact (MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars _ hz).trans (hconst hpI)
  have hx : (X n : R) ∈ I := Ideal.mem_span_range_self
  have hzero : specialize (X n) = 0 := hspan (hg.symm ▸ hx)
  have hone : specialize (X n) = 1 := by
    change MvPolynomial.eval₂Hom (RingHom.id ℚ) assign (X n) = 1
    rw [MvPolynomial.eval₂Hom_X']
    exact ite_eq_left rfl
  exact one_ne_zero (hone.symm.trans hzero)

-- One evaluation point gives no finite-generation obstruction.
example : Function.Injective ((⊤ : Subalgebra R (Unit → R)).tensorEvalPi (R ⧸ I)) := by
  let S : Subalgebra R (Unit → R) := ⊤
  apply (S.tensorEvalPi_quotient_injective_iff I).mpr
  intro s hs
  have he : algebraMap R S (s.val ()) = s := by
    apply Subtype.ext
    funext pt
    cases pt
    rfl
  rw [← he]
  exact Ideal.mem_map_of_mem _ (hs ())

example : ¬ Function.Injective ((⊤ : Subalgebra R (I → R)).tensorEvalPi (R ⧸ I)) :=
  fun h ↦ not_fg ((Subalgebra.tensorEvalPi_top_quotient_injective_iff_fg I).mp h)

end FunctionEvaluationQuotientFiniteGenerationTest

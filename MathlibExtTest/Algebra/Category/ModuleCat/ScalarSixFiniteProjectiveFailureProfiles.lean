/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveFailureProfiles
public import MathlibExtTest.Algebra.Category.ModuleCat.ScalarSixFailureProfiles

/-!
# Finite-projective witnesses for the scalar-six failure profiles

Multiplication by two and by three over \(R=\mathbb Z/6\) give the two original
nonzero natural coefficient maps. On the rank-one free module \(R\), each fails
to be a monomorphism and an epimorphism. That module is finitely generated and
projective, so it is an actual witness in finite-projective failure support.

For the family with the chosen scalar in degree zero and identity coefficients
in positive degrees, both finite-projective supports are \(\{0\}\). Uniform
upper bounds hold for every natural number; exact finite-projective failure
degree is zero. Failure-free finite projective objects, including the zero
module, are retained in the quantifiers and are not used as boundary witnesses.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily
open MathlibExtTest.ScalarSixFailureProfiles

namespace MathlibExtTest.ScalarSixFiniteProjectiveFailureProfiles

/-- **Monomorphism failures have an actual finite-projective witness.** For
both scalar choices, the finite-projective failure support is \(\{0\}\).
The rank-one free module witnesses degree zero, and all positive coefficient
maps are identities on every module.

**Hypotheses.** \(R=\mathbb Z/6\); the Boolean chooses scalar three or scalar
two as in the original coefficient family. The source is the actual module
category in the smallest carrier universe.

Source: derived here. -/
theorem finite_projective_support_mono (b : Bool) :
    finiteProjectiveFailureSupport (MorphismProperty.monomorphisms C)
      (fun _ => U) (fun _ => U) (coefficients b) = {0} := by
  apply Set.ext
  intro n
  change (∃ M : C, Module.Finite R M ∧ Module.Projective R M ∧
    ¬ Mono ((coefficients b n).app M)) ↔ n = 0
  constructor
  · rintro ⟨M, hfin, hproj, hbad⟩
    have hn : n ∈ arrowFailureSupport (MorphismProperty.monomorphisms C)
        (fun n => (coefficients b n).coefficientArrowDiagram) := ⟨M, hbad⟩
    rw [failure_support_mono b] at hn
    exact hn
  · intro hn
    subst n
    refine ⟨rankOne, inferInstance, inferInstance, ?_⟩
    simpa only [coefficients, if_pos rfl] using (scalar_rank_one_failures b).1

/-- **Epimorphism failures have the same finite-projective witness.** The
rank-one free module witnesses the degree-zero epimorphism failure for both
nonzero scalar choices. All positive coefficients remain identities, so the
finite-projective failure support is exactly \(\{0\}\).

**Hypotheses.** The coefficient ring is \(R=\mathbb Z/6\), with the original
scalar-two and scalar-three transformations selected by the Boolean.

Source: derived here. -/
theorem finite_projective_support_epi (b : Bool) :
    finiteProjectiveFailureSupport (MorphismProperty.epimorphisms C)
      (fun _ => U) (fun _ => U) (coefficients b) = {0} := by
  apply Set.ext
  intro n
  change (∃ M : C, Module.Finite R M ∧ Module.Projective R M ∧
    ¬ Epi ((coefficients b n).app M)) ↔ n = 0
  constructor
  · rintro ⟨M, hfin, hproj, hbad⟩
    have hn : n ∈ arrowFailureSupport (MorphismProperty.epimorphisms C)
        (fun n => (coefficients b n).coefficientArrowDiagram) := ⟨M, hbad⟩
    rw [failure_support_epi b] at hn
    exact hn
  · intro hn
    subst n
    refine ⟨rankOne, inferInstance, inferInstance, ?_⟩
    simpa only [coefficients, if_pos rfl] using (scalar_rank_one_failures b).2

/-- **Exact finite-projective failure degree is zero in both senses.** A
uniform monomorphism or epimorphism bound \(d\), together with an actual
finite-projective failure at \(d\), occurs precisely when \(d=0\). The
rank-one free witness and both nonzero natural scalar maps are preserved.

**Hypotheses.** \(R=\mathbb Z/6\), the Boolean retains both scalar choices,
and positive degrees use identity transformations. The finite-projective
quantifiers include all such modules, including those with no failures.

Source: derived here. -/
theorem finite_projective_dimension_iff_zero (b : Bool) (d : ℕ) :
    (((∀ n : ℕ, d < n → ∀ M : C, Module.Finite R M → Module.Projective R M →
        Mono ((coefficients b n).app M)) ∧
      d ∈ finiteProjectiveFailureSupport (MorphismProperty.monomorphisms C)
        (fun _ => U) (fun _ => U) (coefficients b)) ↔ d = 0) ∧
    (((∀ n : ℕ, d < n → ∀ M : C, Module.Finite R M → Module.Projective R M →
        Epi ((coefficients b n).app M)) ∧
      d ∈ finiteProjectiveFailureSupport (MorphismProperty.epimorphisms C)
        (fun _ => U) (fun _ => U) (coefficients b)) ↔ d = 0) := by
  have hmono : ∀ n : ℕ, d < n → ∀ M : C,
      Module.Finite R M → Module.Projective R M → Mono ((coefficients b n).app M) := by
    intro n hn M _ _
    exact (failure_degree_profile b d).1.1 n hn M
  have hepi : ∀ n : ℕ, d < n → ∀ M : C,
      Module.Finite R M → Module.Projective R M → Epi ((coefficients b n).app M) := by
    intro n hn M _ _
    exact (failure_degree_profile b d).1.2 n hn M
  constructor
  · constructor
    · intro hd
      have hmem := hd.2
      rw [finite_projective_support_mono b] at hmem
      exact hmem
    · intro hd
      refine ⟨hmono, ?_⟩
      rw [finite_projective_support_mono b]
      exact hd
  · constructor
    · intro hd
      have hmem := hd.2
      rw [finite_projective_support_epi b] at hmem
      exact hmem
    · intro hd
      refine ⟨hepi, ?_⟩
      rw [finite_projective_support_epi b]
      exact hd

end MathlibExtTest.ScalarSixFiniteProjectiveFailureProfiles

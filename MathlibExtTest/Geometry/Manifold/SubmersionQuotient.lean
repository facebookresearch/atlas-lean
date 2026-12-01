/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import MathlibExt.Geometry.Manifold.SubmersionOfSurjectiveMFDeriv
public import MathlibExt.Geometry.Manifold.SubmersionQuotient

@[expose] public section

open scoped ContDiff Manifold Topology

namespace MathlibExtTest.Geometry.Manifold.SubmersionQuotient

open _root_.Manifold

/-! ### The projection `ℝ × ℝ → ℝ` -/

/-- The first projection `ℝ × ℝ → ℝ` is a smooth submersion at every point. -/
private theorem isSubmersionAt_fst (p : ℝ × ℝ) :
    IsSubmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (Prod.fst : ℝ × ℝ → ℝ) p := by
  apply IsSubmersionAt.of_surjective_mfderiv (n := (∞ : ℕ∞ω))
  · simp
  · filter_upwards with y
    exact (show ContDiffAt ℝ (∞ : ℕ∞ω) (Prod.fst : ℝ × ℝ → ℝ) y by fun_prop).contMDiffAt
  · rw [mfderiv_eq_fderiv, fderiv_fst]
    intro y
    exact ⟨(y, 0), rfl⟩

-- A smooth local section through `(1, 2)`.
example : ∃ U : Set ℝ, IsOpen U ∧ (1 : ℝ) ∈ U ∧ ∃ σ : ℝ → ℝ × ℝ,
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ σ U ∧ Set.EqOn (Prod.fst ∘ σ) id U ∧ σ 1 = (1, 2) :=
  (isSubmersionAt_fst (1, 2)).exists_contMDiffOn_section

-- The projection is open and a quotient map.
example : IsOpenMap (Prod.fst : ℝ × ℝ → ℝ) := isOpenMap_of_forall_isSubmersionAt isSubmersionAt_fst

example : Topology.IsQuotientMap (Prod.fst : ℝ × ℝ → ℝ) :=
  isQuotientMap_of_forall_isSubmersionAt isSubmersionAt_fst Prod.fst_surjective

-- The characteristic property, with a smaller exponent `m = 1 ≤ ∞`.
example (F : ℝ → ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 F ↔ ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 (F ∘ (Prod.fst : ℝ × ℝ → ℝ)) :=
  contMDiff_iff_contMDiff_comp_of_forall_isSubmersionAt isSubmersionAt_fst Prod.fst_surjective
    (by exact_mod_cast le_top)

-- A smooth function of the first coordinate descends uniquely.
example : ∃! Φ' : ℝ → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Φ' ∧ Φ' ∘ Prod.fst = fun p : ℝ × ℝ => p.1 ^ 2 :=
  existsUnique_contMDiff_comp_eq_of_forall_isSubmersionAt isSubmersionAt_fst Prod.fst_surjective
    le_rfl
    (fun p => (show ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 ^ 2 by fun_prop).contMDiff.contMDiffAt)
    fun x y hxy => by simp only [hxy]

-- Uniqueness of smooth quotients, in the edge case of two equal submersions.
example : ∃! e : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, ⇑e ∘ (Prod.fst : ℝ × ℝ → ℝ) = Prod.fst :=
  existsUnique_diffeomorph_comp_eq_of_forall_isSubmersionAt isSubmersionAt_fst isSubmersionAt_fst
    Prod.fst_surjective Prod.fst_surjective fun _ _ => Iff.rfl

-- The converse: an explicit smooth section makes the projection a submersion.
example (p : ℝ × ℝ) :
    IsSubmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (Prod.fst : ℝ × ℝ → ℝ) p :=
  IsSubmersionAt.of_exists_section (by simp)
    (Filter.Eventually.of_forall fun y =>
      (show ContDiffAt ℝ (∞ : ℕ∞ω) (Prod.fst : ℝ × ℝ → ℝ) y by fun_prop).contMDiffAt)
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun y => (y, p.2),
      (show ContDiff ℝ ∞ fun y : ℝ => (y, p.2) by fun_prop).contMDiff.contMDiffOn,
      fun _ _ => rfl, rfl⟩

-- The differential of the projection is surjective, from an explicit section.
example : Function.Surjective
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Prod.fst : ℝ × ℝ → ℝ) (1, 2)) :=
  surjective_mfderiv_of_section (n := ∞) (by simp)
    ((show ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) by fun_prop).contMDiff.mdifferentiableAt
      (by simp))
    isOpen_univ (Set.mem_univ _) (σ := fun y => (y, 2))
    (show ContDiff ℝ ∞ fun y : ℝ => (y, (2 : ℝ)) by fun_prop).contMDiff.contMDiffOn
    (fun _ _ => rfl) rfl

-- Neighbourhoods of `1` are exactly the sets whose preimages are neighbourhoods of `(1, 2)`.
example : (nhds ((1, 2) : ℝ × ℝ)).map Prod.fst = nhds 1 :=
  (isSubmersionAt_fst (1, 2)).map_nhds_eq

-- Both directions of the local section characterisation.
example : ∀ p : ℝ × ℝ, ∃ U : Set ℝ, IsOpen U ∧ p.1 ∈ U ∧ ∃ σ : ℝ → ℝ × ℝ,
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ σ U ∧ Set.EqOn (Prod.fst ∘ σ) id U ∧ σ p.1 = p :=
  (forall_isSubmersionAt_iff_forall_exists_section (by simp)
    (show ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) by fun_prop).contMDiff).mp isSubmersionAt_fst

/-- The map `(x, y) ↦ -x` is a smooth submersion at every point. -/
private theorem isSubmersionAt_neg_fst (p : ℝ × ℝ) :
    IsSubmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (fun q : ℝ × ℝ => -q.1) p := by
  apply IsSubmersionAt.of_surjective_mfderiv (n := (∞ : ℕ∞ω))
  · simp
  · filter_upwards with y
    exact (show ContDiffAt ℝ (∞ : ℕ∞ω) (fun q : ℝ × ℝ => -q.1) y by fun_prop).contMDiffAt
  · have hd : HasFDerivAt (fun q : ℝ × ℝ => -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg
    rw [mfderiv_eq_fderiv, hd.fderiv]
    intro y
    exact ⟨(-y, 0), neg_neg y⟩

-- Uniqueness of quotients for two different submersions with the same fibres.
example : ∃! e : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
    ⇑e ∘ (Prod.fst : ℝ × ℝ → ℝ) = fun q : ℝ × ℝ => -q.1 :=
  existsUnique_diffeomorph_comp_eq_of_forall_isSubmersionAt isSubmersionAt_fst
    isSubmersionAt_neg_fst Prod.fst_surjective
    (fun y => ⟨(-y, 0), by simp⟩) fun _ _ => neg_inj.symm

/-! ### Submersions in the sense of `Manifold.IsSubmersion` -/

-- The identity of a boundaryless manifold is a submersion, hence open.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : IsOpenMap (id : M → M) :=
  (IsSubmersion.id (I := I) (n := ∞)).isOpenMap

-- A surjective submersion in the sense of `Manifold.IsSubmersion` is a quotient map.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : Topology.IsQuotientMap (id : M → M) :=
  (IsSubmersion.id (I := I) (n := ∞)).isQuotientMap Function.surjective_id

end MathlibExtTest.Geometry.Manifold.SubmersionQuotient

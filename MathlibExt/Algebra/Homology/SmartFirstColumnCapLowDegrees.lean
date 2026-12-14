/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalMapDiagonalIsomorphism
public import MathlibExt.Algebra.Homology.SmartFirstColumnCapComparison
public import Mathlib.Algebra.Homology.QuasiIso
meta import Lean.Elab.Tactic.Omega

/-!
# Smart-cap projections in low total degrees

Below the cap, each original row projection is an isomorphism. If the
resolution direction is zero in negative degrees, every nonzero cell on
a low total diagonal lies strictly below the cap. The total
projection is therefore an isomorphism on that component and on its
low-degree homology. There is no bound on the original-column direction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ))

/-- The smart projection is an isomorphism in each cell strictly below its cap. -/
theorem smartFirstColumnProjection_cell_isIso_of_lt (q i r : ℤ) (hi : i < q) :
    IsIso (((smartFirstColumnProjection M q).f i).f r) := by
  obtain ⟨j, hj⟩ : ∃ j, (smartFirstColumnEmbedding q).f j = i := by
    by_contra h
    have hqi : q < i := (ComplexShape.notMem_range_embeddingUpIntLE_iff q i).1 (by
      intro j hj
      exact h ⟨j, hj⟩)
    omega
  have hj' : q - (j : ℤ) = i := hj
  have hjpos : 0 < j := by omega
  have hrel : (ComplexShape.up ℕ).Rel (j - 1) j := by
    change j - 1 + 1 = j
    omega
  change IsIso ((πTruncGE (M.flip.X r) (smartFirstColumnEmbedding q)).f i)
  dsimp only [πTruncGE]
  rw [(smartFirstColumnEmbedding q).isIso_liftExtend_f_iff _ _ hj]
  exact (M.flip.X r).isIso_restrictionToTruncGE' (smartFirstColumnEmbedding q) j
    ((smartFirstColumnEmbedding q).not_boundaryGE_next hrel)

section ActualTotals

variable [HasColimits C] [M.HasTotal (.down ℤ)]

/-- Negative resolution-cell vanishing puts every active low total cell below the cap. -/
theorem smartFirstColumnTotalProjection_component_isIso_of_lt
    (hneg : ∀ i r, r < 0 → IsZero ((M.X i).X r)) (q n : ℤ) (hnq : n < q) :
    IsIso ((smartFirstColumnTotalProjection M q).f n) := by
  apply totalMapComponent_isIso_of_isIso_diagonal (.down ℤ)
    (smartFirstColumnProjection M q) n
  intro i r hir
  change i + r = n at hir
  by_cases hr : r < 0
  · haveI := smartFirstColumnProjection_cell_epi M q i r
    haveI := (hneg i r hr).mono (((smartFirstColumnProjection M q).f i).f r)
    exact isIso_of_mono_of_epi _
  · exact smartFirstColumnProjection_cell_isIso_of_lt M q i r (by omega)

/-- The projection induces a homology isomorphism in each degree below the cap. -/
theorem smartFirstColumnTotalProjection_homology_isIso_of_lt
    (hneg : ∀ i r, r < 0 → IsZero ((M.X i).X r)) (q n : ℤ) (hnq : n < q) :
    IsIso (homologyMap (smartFirstColumnTotalProjection M q) n) := by
  let σ := (shortComplexFunctor C (.down ℤ) n).map (smartFirstColumnTotalProjection M q)
  have hn : (ComplexShape.down ℤ).next n = n - 1 :=
    (ComplexShape.down ℤ).next_eq' (by change (n - 1) + 1 = n; omega)
  haveI : Epi σ.τ₁ := by
    change Epi ((smartFirstColumnTotalProjection M q).f ((ComplexShape.down ℤ).prev n))
    exact smartFirstColumnTotalProjection_component_epi M q _
  haveI : IsIso σ.τ₂ := by
    change IsIso ((smartFirstColumnTotalProjection M q).f n)
    exact smartFirstColumnTotalProjection_component_isIso_of_lt M hneg q n hnq
  haveI : Mono σ.τ₃ := by
    change Mono ((smartFirstColumnTotalProjection M q).f ((ComplexShape.down ℤ).next n))
    haveI := smartFirstColumnTotalProjection_component_isIso_of_lt M hneg q
      ((ComplexShape.down ℤ).next n) (by rw [hn]; omega)
    infer_instance
  change IsIso (ShortComplex.homologyMap σ)
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono σ

end ActualTotals

end HomologicalComplex₂

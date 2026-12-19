/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ElementaryModes
import MathlibExt.LinearAlgebra.Matrix.SubmatrixMulVecSupport

/-!
# Flux consistency of a subnetwork spanned by modes

Restrict each mode separately: a reaction only needs one witness, not a single mode that is
nonzero on every retained reaction. As in the paper, the induced matrix keeps the original
rows; a metabolite that touches no retained reaction contributes only the equation `0 = 0`.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology

open WantedExt.Biology.ElementaryModesWanted (fluxCone)

/-- For a real stoichiometric matrix `S` with finitely many reactions, irreversible reaction set
`I`, and coordinatewise lower and upper bounds `l` and `u`, the bounded flux modes are the
vectors `v` with `S.mulVec v = 0`, `0 ≤ v i` for `i ∈ I`, and `l ≤ v ≤ u` coordinatewise.

Sources: N. Vlassis, M. P. Pacheco and T. Sauter, *Fast reconstruction of compact context-specific
metabolic network models*, PLoS Computational Biology 10 (2014), Methods, Eq. (1),
https://doi.org/10.1371/journal.pcbi.1003424. -/
noncomputable def boundedFluxModes {M R : Type*} [Fintype R] (S : Matrix M R ℝ) (I : Set R)
    (l u : R → ℝ) : Set (R → ℝ) :=
  (fluxCone S I : Set (R → ℝ)) ∩ Set.Icc l u

/-- A real stoichiometric matrix `S` on finitely many reactions, with irreversible set `I` and
coordinate bounds `l, u`, is flux-consistent if for each reaction `i` some steady-state mode
within the bounds and nonnegative on `I` has nonzero flux at `i`. The mode may depend on `i`;
with no reactions this condition is vacuous.

Sources: N. Vlassis, M. P. Pacheco and T. Sauter, *Fast reconstruction of compact context-specific
metabolic network models*, PLoS Computational Biology 10 (2014), Methods, Background, after
Eq. (1), https://doi.org/10.1371/journal.pcbi.1003424. -/
def IsFluxConsistent {M R : Type*} [Fintype R] (S : Matrix M R ℝ) (I : Set R) (l u : R → ℝ) :
    Prop :=
  ∀ i, ∃ v ∈ boundedFluxModes S I l u, v i ≠ 0

/-- **A union of flux-mode supports induces a flux-consistent subnetwork.** Let `S` be a real
stoichiometric matrix with finitely many reactions, `I` the irreversible reactions, and `l, u`
coordinatewise flux bounds. Let `V` be any set of modes satisfying steady-state balance, the
irreversibility signs and these bounds. If `A` is the union of their nonzero supports, the
subnetwork on the columns in `A`, with the inherited signs and bounds, is flux-consistent.
Neither consistency of the ambient network nor nonemptiness of `V` is required.

Sources: N. Vlassis, M. P. Pacheco and T. Sauter, *Fast reconstruction of compact context-specific
metabolic network models*, PLoS Computational Biology 10 (2014), Methods, Theorem 1,
https://doi.org/10.1371/journal.pcbi.1003424. -/
theorem isFluxConsistent_of_eq_biUnion_support {M R : Type*} [Fintype R] {S : Matrix M R ℝ}
    {I : Set R} {l u : R → ℝ} {V : Set (R → ℝ)} (hV : V ⊆ boundedFluxModes S I l u)
    {A : Set R} [Fintype A] (hA : A = ⋃ v ∈ V, Function.support v) :
    IsFluxConsistent (S.submatrix id (Subtype.val : A → R)) (Subtype.val ⁻¹' I)
      (l ∘ Subtype.val) (u ∘ Subtype.val) := by
  intro i
  have hi := hA.subset i.property
  simp only [Set.mem_iUnion] at hi
  obtain ⟨v, hv, hvi⟩ := hi
  have hs : Function.support v ⊆ A := by
    intro j hj
    rw [hA]
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, hj⟩⟩
  obtain ⟨⟨hbal, hsign⟩, hlo, hhi⟩ := hV hv
  refine ⟨v ∘ Subtype.val, ⟨⟨?_, fun j hj => hsign j.val hj⟩,
    fun j => hlo j.val, fun j => hhi j.val⟩, hvi⟩
  exact (S.submatrix_mulVec_of_support_subset id hs).trans hbal

end Domains.Biology.SystemsBiology

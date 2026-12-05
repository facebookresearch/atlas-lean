/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Post correspondence problem for a group

A solution for two homomorphisms from the free group on `Fin n` to a group `G` is a word on
which the maps agree with a nonidentity value. A nonidentity word in both kernels is not a
solution.

The kernel-based question asks whether the quotient of the equalizer by the common kernel
is trivial. A yes answer therefore means that there is no solution. This algebraic
characterization needs no presentation of `G`. The alphabet can be empty (`n = 0`), and
`n = 2` is the binary case.

## References

L. Ciobanu, A. Levine and A. D. Logan,
*Post's correspondence problem for hyperbolic and virtually nilpotent groups*,
Bulletin of the London Mathematical Society 56 (2024), no. 1, 159–175,
<https://doi.org/10.1112/blms.12921>.
See §2 (printed pages 3–4) for the kernel-based definition and §3 for the binary restriction
in [arXiv:2211.12158v2](https://arxiv.org/abs/2211.12158v2).
-/

@[expose] public section

namespace GroupPostCorrespondence

variable {n : ℕ} {G : Type*} [Group G] (g h : FreeGroup (Fin n) →* G)

/-- There is a word on which `g` and `h` agree and whose common image is not the identity. -/
def HasSolution : Prop :=
  ∃ x, g x = h x ∧ g x ≠ 1

/-- The equalizer modulo the common kernel. The denominator is the kernel of `g` restricted
 to the equalizer, so it is normal there. -/
abbrev solutionQuotient : Type :=
  ↥(g.eqLocus h) ⧸ (g.domRestrict (g.eqLocus h)).ker

/-- On the equalizer, the kernel of the first map is the pullback of the intersection of the
 two kernels along the equalizer inclusion. -/
theorem ker_domRestrict_eq_inf_comap :
    (g.domRestrict (g.eqLocus h)).ker = (g.ker ⊓ h.ker).comap (g.eqLocus h).subtype := by
  apply Subgroup.ext
  intro x
  have hx : g x.1 = h x.1 := x.property
  change g x.1 = 1 ↔ g x.1 = 1 ∧ h x.1 = 1
  exact ⟨fun hg ↦ ⟨hg, hx.symm.trans hg⟩, And.left⟩

/-- There is no solution exactly when the equalizer modulo the common kernel is trivial. -/
theorem not_hasSolution_iff_subsingleton :
    ¬ HasSolution g h ↔ Subsingleton (solutionQuotient g h) := by
  rw [HasSolution, solutionQuotient, QuotientGroup.subsingleton_iff]
  constructor
  · intro hnone
    apply top_unique
    intro x _
    change g x.1 = 1
    exact Classical.byContradiction fun hx ↦ hnone ⟨x.1, x.property, hx⟩
  · rintro htop ⟨x, heq, hne⟩
    let y : g.eqLocus h := ⟨x, heq⟩
    have hy : y ∈ (g.domRestrict (g.eqLocus h)).ker := by
      rw [htop]
      exact trivial
    exact hne (show g y.1 = 1 from hy)

end GroupPostCorrespondence

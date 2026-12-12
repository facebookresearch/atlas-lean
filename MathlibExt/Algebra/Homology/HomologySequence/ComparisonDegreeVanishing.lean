/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonQuasiIso

/-!
# Adjacent-degree vanishing in homology comparisons

In a comparison of short exact sequences of complexes, an outer homology
comparison in a neighbouring degree need only be epic or monic for the
five lemma. An epic comparison follows from vanishing of its target homology;
a monic comparison follows from vanishing of its source homology.

Thus quasi-isomorphisms on the two outer complexes in a fixed degree,
vanishing of the target right homology in preceding degrees, and vanishing
of the source left homology in following degrees imply a quasi-isomorphism
on the middle complexes in that degree. The criteria include end degrees
of any complex shape.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

variable (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)

/-- The middle comparison is a quasi-isomorphism in degree `j` if its two
outer comparisons are, the target right homology vanishes in every preceding
degree, and the source left homology vanishes in every following degree. -/
theorem quasiIsoAt_middle_of_adjacent_vanishing (j : ι)
    [QuasiIsoAt φ.τ₁ j] [QuasiIsoAt φ.τ₃ j]
    (hT₃ : ∀ i, c.Rel i j → T.X₃.ExactAt i)
    (hS₁ : ∀ k, c.Rel j k → S.X₁.ExactAt k) : QuasiIsoAt φ.τ₂ j := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_middle φ hS hT j inferInstance inferInstance
  · intro i hij
    have hz : IsZero (T.X₃.homology i) := (hT₃ i hij).isZero_homology
    constructor
    intro Z f g _hfg
    exact hz.eq_of_src f g
  · intro k hjk
    have hz : IsZero (S.X₁.homology k) := (hS₁ k hjk).isZero_homology
    constructor
    intro Z f g _hfg
    exact hz.eq_of_tgt f g

/-- If the right comparison is a quasi-isomorphism, the middle comparison is
one in degree `j`, and the target middle homology vanishes in preceding degrees,
then the left comparison is a quasi-isomorphism in degree `j`. -/
theorem quasiIsoAt_first_of_preceding_vanishing (j : ι)
    [QuasiIsoAt φ.τ₂ j] [QuasiIso φ.τ₃]
    (hT₂ : ∀ i, c.Rel i j → T.X₂.ExactAt i) : QuasiIsoAt φ.τ₁ j := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_first φ hS hT j inferInstance inferInstance
  · intro i hij
    have hz : IsZero (T.X₂.homology i) := (hT₂ i hij).isZero_homology
    constructor
    intro Z f g _hfg
    exact hz.eq_of_src f g
  · intro i hij
    infer_instance

/-- If the left comparison is a quasi-isomorphism, the middle comparison is
one in degree `i`, and the source middle homology vanishes in following degrees,
then the right comparison is a quasi-isomorphism in degree `i`. -/
theorem quasiIsoAt_right_of_following_vanishing (i : ι)
    [QuasiIso φ.τ₁] [QuasiIsoAt φ.τ₂ i]
    (hS₂ : ∀ j, c.Rel i j → S.X₂.ExactAt j) : QuasiIsoAt φ.τ₃ i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ φ hS hT i
  · infer_instance
  · infer_instance
  · intro j hij
    infer_instance
  · intro j hij
    have hz : IsZero (S.X₂.homology j) := (hS₂ j hij).isZero_homology
    constructor
    intro Z f g _hfg
    exact hz.eq_of_tgt f g

end HomologicalComplex.HomologySequence.ComparisonKernel

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex (ChainComplex C ℕ)}

/-- At chain degree zero there is no following degree. Quasi-isomorphisms on
the outer comparisons in degree zero and vanishing of target right homology
in degree one suffice for the middle comparison. -/
theorem quasiIsoAt_middle_zero_of_right_exactAt_one
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    [QuasiIsoAt φ.τ₁ 0] [QuasiIsoAt φ.τ₃ 0]
    (hT₃ : T.X₃.ExactAt 1) : QuasiIsoAt φ.τ₂ 0 := by
  apply HomologicalComplex.HomologySequence.ComparisonKernel.
    quasiIsoAt_middle_of_adjacent_vanishing φ hS hT 0
  · intro i hi
    have h : i = 1 := by simpa only [ComplexShape.down_Rel, zero_add] using hi
    subst i
    exact hT₃
  · intro k hk
    simp [ComplexShape.down_Rel] at hk

end ChainComplex

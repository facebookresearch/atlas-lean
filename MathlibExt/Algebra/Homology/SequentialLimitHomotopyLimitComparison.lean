/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.ShortExactHomotopyFiber
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality

/-!
# The canonical inverse-limit to homotopy-limit map

The native inverse-limit short complex maps its first term to the shifted
cone of the standard product difference. Its first component is the original
limit inclusion into the tower product and its second component is zero.
Epimorphy of the actual difference earns the quasi-isomorphism. The map is
natural for every strict tower map and does not depend on choices of sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]

/-- The inverse limit maps to the native shifted difference cone. -/
def sequentialLimitToHomotopyLimit (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    limit A ⟶ sequentialHomotopyLimit A :=
  ShortExactHomotopyFiber.comparison (sequentialLimitShortComplex A)

/-- Its first native coordinate is the original limit-to-product inclusion. -/
@[reassoc (attr := simp)]
theorem sequentialLimitToHomotopyLimit_first
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (sequentialLimitToHomotopyLimit A).f n ≫ sequentialHomotopyLimitFirst A n =
      (sequentialLimitToProduct A).f n :=
  ShortExactHomotopyFiber.comparison_first (sequentialLimitShortComplex A) n

/-- The preceding-degree coordinate of the same map is zero. -/
@[reassoc (attr := simp)]
theorem sequentialLimitToHomotopyLimit_second
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (sequentialLimitToHomotopyLimit A).f n ≫ sequentialHomotopyLimitSecond A n = 0 :=
  ShortExactHomotopyFiber.comparison_second (sequentialLimitShortComplex A) n

/-- The actual difference-epi hypothesis gives the exact inverse-limit presentation. -/
private theorem limitSequence_shortExact
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (hA : Epi (sequentialDifference A)) :
    (sequentialLimitShortComplex A).ShortExact :=
  ShortComplex.ShortExact.mk' (sequentialLimitShortComplex_exact A) inferInstance hA

/-- The canonical inverse-limit comparison is a quasi-isomorphism when the
actual tower difference is epic. -/
theorem sequentialLimitToHomotopyLimit_quasiIso
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (hA : Epi (sequentialDifference A)) :
    QuasiIso (sequentialLimitToHomotopyLimit A) :=
  ShortExactHomotopyFiber.comparison_quasiIso (sequentialLimitShortComplex A)
    (limitSequence_shortExact A hA)

variable {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B)

/-- A strict tower morphism preserves the native inverse-limit short complex. -/
def sequentialLimitSequenceMap :
    sequentialLimitShortComplex A ⟶ sequentialLimitShortComplex B where
  τ₁ := limMap α
  τ₂ := sequentialProductMap α
  τ₃ := sequentialProductMap α
  comm₁₂ := (sequentialLimitToProduct_naturality α).symm
  comm₂₃ := (sequentialDifference_naturality α).symm

private theorem fibreMap_eq_holimMap :
    ShortExactHomotopyFiber.map (sequentialLimitSequenceMap α) =
      sequentialHomotopyLimitMap α := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (mappingCone.ext_to_iff (sequentialDifference B) (n - 1) n (by omega) _ _).2
  constructor
  · have h₁ := ShortExactHomotopyFiber.map_first (sequentialLimitSequenceMap α) n
    have h₂ := sequentialHomotopyLimitConeMap_first α (n - 1) n (by omega)
    simpa only [ShortExactHomotopyFiber.first, sequentialHomotopyLimitMap,
      CochainComplex.shiftFunctor_map_f'] using h₁.trans h₂.symm
  · have h₁ := ShortExactHomotopyFiber.map_second (sequentialLimitSequenceMap α) n
    have h₂ := sequentialHomotopyLimitConeMap_second α (n - 1)
    simpa only [ShortExactHomotopyFiber.second, sequentialHomotopyLimitMap,
      CochainComplex.shiftFunctor_map_f'] using h₁.trans h₂.symm

/-- Every actual tower map preserves the canonical limit-to-holim comparison. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_naturality :
    sequentialLimitToHomotopyLimit A ≫ sequentialHomotopyLimitMap α =
      limMap α ≫ sequentialLimitToHomotopyLimit B := by
  rw [← fibreMap_eq_holimMap α]
  exact ShortExactHomotopyFiber.comparison_naturality (sequentialLimitSequenceMap α)

/-- The canonical comparison is a transformation of the actual inverse-limit
and shifted-cone functors. -/
def sequentialLimitToHomotopyLimitNatTrans :
    (lim : (ℕᵒᵖ ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ) ⟶
      sequentialHomotopyLimitFunctor where
  app A := sequentialLimitToHomotopyLimit A
  naturality _ _ α := (sequentialLimitToHomotopyLimit_naturality α).symm

end CochainComplex

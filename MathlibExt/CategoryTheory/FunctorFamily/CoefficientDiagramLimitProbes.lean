/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientHomProbes
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Actual limit and colimit Hom tests of coefficient diagrams

Limit maps are detected by their actual composites with the target cone
projections; colimit maps are detected by their actual source coprojections.
This gives exact zero and equality tests. Pointwise coefficient zero implies
these equations, while a zero limit map need not force every vertex map zero.

The probes retain the weighted source projection or target coprojection in
their typed formulas. No exactness, finite shape, or preservation comparison
is required; the existing native limit and colimit maps are used directly.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uJ vJ uE vE

namespace MathlibExt.CoefficientHom

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {A B D : J ⥤ E}

/-- **Target cone projections detect a zero native limit map.**
One has \(\lim(\alpha)=0\) exactly when
\(\pi_{A,j}\gg\alpha_j=0\) for every \(j\).

**Context.** Both displayed diagrams have limits in the preadditive
category. The criterion concerns the weighted vertex maps, retaining \(\pi_A\).

Source: derived here. -/
theorem limMap_eq_zero_iff [HasLimit A] [HasLimit B] (α : A ⟶ B) :
    limMap α = 0 ↔ ∀ j : J, limit.π A j ≫ α.app j = 0 := by
  constructor
  · intro h j
    rw [← limMap_π, h, zero_comp]
  · intro h
    apply limit.hom_ext
    intro j
    rw [limMap_π, h j, zero_comp]

/-- **Source cocone coprojections detect a zero native colimit map.**
One has \(\operatorname{colim}(\alpha)=0\) exactly when
\(\alpha_j\gg\iota_{B,j}=0\) at every vertex.

**Context.** \(A,B\) have colimits in a preadditive category. No
epimorphism of \(\iota_B\) or pointwise converse is assumed.

Source: derived here. -/
theorem colimMap_eq_zero_iff [HasColimit A] [HasColimit B] (α : A ⟶ B) :
    colimMap α = 0 ↔ ∀ j : J, α.app j ≫ colimit.ι B j = 0 := by
  constructor
  · intro h j
    rw [← ι_colimMap, h, comp_zero]
  · intro h
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap, h j, comp_zero]

/-- **Cone projections detect equality of two native limit maps.**
The equality \(\lim(\alpha)=\lim(\beta)\) is equivalent to
\(\pi_{A,j}\gg\alpha_j=\pi_{A,j}\gg\beta_j\) for all \(j\).

**Context.** \(\alpha,\beta:A\Rightarrow B\) use the same two diagrams
and chosen native limit objects in the preadditive target.

Source: derived here. -/
theorem limMap_eq_iff [HasLimit A] [HasLimit B] (α β : A ⟶ B) :
    limMap α = limMap β ↔
      ∀ j : J, limit.π A j ≫ α.app j = limit.π A j ≫ β.app j := by
  constructor
  · intro h j
    rw [← limMap_π, ← limMap_π, h]
  · intro h
    apply limit.hom_ext
    intro j
    rw [limMap_π, limMap_π, h j]

/-- **Cocone coprojections detect equality of two native colimit maps.**
One has \(\operatorname{colim}(\alpha)=\operatorname{colim}(\beta)\)
exactly when \(\alpha_j\gg\iota_{B,j}=\beta_j\gg\iota_{B,j}\) for all \(j\).

**Context.** Both diagrams have colimits and the original coefficient
transformations are retained, with no preservation or exactness assumption.

Source: derived here. -/
theorem colimMap_eq_iff [HasColimit A] [HasColimit B] (α β : A ⟶ B) :
    colimMap α = colimMap β ↔
      ∀ j : J, α.app j ≫ colimit.ι B j = β.app j ≫ colimit.ι B j := by
  constructor
  · intro h j
    rw [← ι_colimMap, ← ι_colimMap, h]
  · intro h
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap, ι_colimMap, h j]

/-- **Vertexwise zero coefficients give a zero limit map.**
If every \(\alpha_j=0\), then \(\lim(\alpha)=0\).

**Context.** The category is preadditive and \(A,B\) have limits.
The implication does not assert that a zero limit map detects all vertices.

Source: derived here. -/
theorem limMap_eq_zero_of_app_eq_zero [HasLimit A] [HasLimit B]
    (α : A ⟶ B) (h : ∀ j : J, α.app j = 0) : limMap α = 0 := by
  apply (limMap_eq_zero_iff α).mpr
  intro j
  rw [h j, comp_zero]

/-- **Vertexwise zero coefficients give a zero colimit map.**
If every \(\alpha_j=0\), then \(\operatorname{colim}(\alpha)=0\).

**Context.** \(A,B\) have colimits. The actual target coprojections
are retained; a pointwise converse is not needed.

Source: derived here. -/
theorem colimMap_eq_zero_of_app_eq_zero [HasColimit A] [HasColimit B]
    (α : A ⟶ B) (h : ∀ j : J, α.app j = 0) : colimMap α = 0 := by
  apply (colimMap_eq_zero_iff α).mpr
  intro j
  rw [h j, zero_comp]

/-- **External source Hom probes detect a zero limit map.**
The condition is \(f\gg\pi_{A,j}\gg\alpha_j=0\) for every
\(f:U\to\lim A\), every \(U\), and every \(j\).

**Context.** The native target-cone extensionality gives the exact
criterion; its reverse implication uses \(U=\lim A\) and \(f=1\).

Source: derived here. -/
theorem limMap_eq_zero_iff_source_tests [HasLimit A] [HasLimit B] (α : A ⟶ B) :
    limMap α = 0 ↔ ∀ (U : E) (f : U ⟶ limit A) (j : J),
      f ≫ limit.π A j ≫ α.app j = 0 := by
  rw [limMap_eq_zero_iff]
  constructor
  · intro h U f j
    rw [h j, comp_zero]
  · intro h j
    simpa only [Category.id_comp] using h (limit A) (𝟙 _) j

/-- **External target Hom probes detect a zero colimit map.**
The condition is \(\alpha_j\gg\iota_{B,j}\gg g=0\) for all
\(g:\operatorname{colim}B\to V\), every \(V\), and every \(j\).

**Context.** This is the exact dual weighted test; the identity target
probe and native source-cocone extensionality earn the converse.

Source: derived here. -/
theorem colimMap_eq_zero_iff_target_tests [HasColimit A] [HasColimit B] (α : A ⟶ B) :
    colimMap α = 0 ↔ ∀ (V : E) (g : colimit B ⟶ V) (j : J),
      (α.app j ≫ colimit.ι B j) ≫ g = 0 := by
  rw [colimMap_eq_zero_iff]
  constructor
  · intro h V g j
    rw [h j, zero_comp]
  · intro h j
    simpa only [Category.comp_id] using h (colimit B) (𝟙 _) j

end MathlibExt.CoefficientHom

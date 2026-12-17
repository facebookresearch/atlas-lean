/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0ComplexModel
public import MathlibExtTest.RepresentationTheory.RationalRegularInvisibleComplex

/-!
# **The actual regular-Hom detector sees the original unbounded invisible complex**

Keep the original nonzero \(V=\ker P\subset\mathbf Q[C_2]\) and its constant
\(\mathbf Z\)-indexed zero-differential coefficient complex. Every untwisted \(H^n(C_2,V)\)
is zero, so all untwisted cohomology images are exact. The actual regular-Hom twist
\(F(V)=H^0(C_2,\operatorname{Hom}_{\mathbf Q}(\mathbf Q[C_2],V))\) is naturally \(V\),
and is nonzero. Its degreewise image of the original complex is nonexact in every
integer degree. The objects and maps are the same original kernel and coefficient complex.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits groupCohomology RationalRegularAveraging

namespace RegularHomH0Invisible

/-- **The actual rational regular-Hom coefficient detector.**
It is the original \(F(A)=H^0(C_2,\operatorname{Hom}_{\mathbf Q}(\mathbf Q[C_2],A))\).

Source: derived here. -/
abbrev F : Rep ℚ G ⥤ ModuleCat ℚ := regularHomH0Functor (k := ℚ) (G := G)

/-- **The regular-Hom twist detects the original nonzero invisible coefficient object.**
The actual \(F(V)\cong V\) cannot be zero when the original representation \(V\) is nonzero.

Source: derived here. -/
theorem invisible_twisted_not_isZero : ¬ IsZero (F.obj invisible) := by
  intro h
  have hV : IsZero (ModuleCat.of ℚ invisible) := h.of_iso (regularHomH0Iso invisible).symm
  apply invisible_not_isZero
  apply (IsZero.iff_id_eq_zero invisible).2
  apply (forget₂ (Rep ℚ G) (ModuleCat ℚ)).map_injective
  simpa only [Functor.map_id, Functor.map_zero] using
    (IsZero.iff_id_eq_zero (ModuleCat.of ℚ invisible)).1 hV

/-- **The original invisible coefficient complex is detected in every integer degree.**
The actual degreewise regular-Hom image is nonexact at every \(m\in\mathbf Z\),
since its middle object is the original nonzero \(F(V)\) and both differentials are zero.

Source: derived here. -/
theorem invisibleComplex_twisted_not_exactAt (m : ℤ) :
    ¬ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj invisibleComplex).ExactAt m := by
  intro h
  have hs := (HomologicalComplex.exactAt_iff
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj invisibleComplex) m).1 h
  have hf : (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj invisibleComplex).sc m).f = 0 := by
    change F.map (0 : invisible ⟶ invisible) = 0
    exact F.map_zero _ _
  have hg : (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj invisibleComplex).sc m).g = 0 := by
    change F.map (0 : invisible ⟶ invisible) = 0
    exact F.map_zero _ _
  exact invisible_twisted_not_isZero (hs.isZero_of_both_zeros hf hg)

/-- **The same original unbounded complex separates twisted and untwisted coefficient detection.**
Every untwisted degreewise \(H^n(C_2,-)\) image is exact at \(m\), while the actual
regular-Hom image of this same complex is nonexact there.

Source: derived here. -/
theorem invisibleComplex_coefficient_detection (n : ℕ) (m : ℤ) :
    (((functor ℚ G n).mapHomologicalComplex (ComplexShape.up ℤ)).obj invisibleComplex).ExactAt m ∧
      ¬ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj invisibleComplex).ExactAt m :=
  ⟨invisibleComplex_groupCohomology_exactAt n m, invisibleComplex_twisted_not_exactAt m⟩

end RegularHomH0Invisible

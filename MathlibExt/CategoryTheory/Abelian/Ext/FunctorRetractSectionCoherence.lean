/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorRetractSectionReflection
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionDifference

/-!
# Original rectangles and choice differences of functor-retract sections

The explicit natural retraction formula preserves original source and target
rectangles. Two actual return functors and natural retractions produce sections
whose difference has a unique original inclusion primitive. This states the
precise choice relation without identifying the sections themselves.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) (G : D ⥤ C)
  (η : 𝟭 C ⟶ F ⋙ G) (ρ : F ⋙ G ⟶ 𝟭 C)

/-- **The actual natural return formula preserves an original source-target rectangle.**
Fix abelian $C,D$ with four independent category worlds, functors $F:C\to D$,
$G:D\to C$, and actual natural maps $\eta:\mathrm{Id}_C\to FG$,
$\rho:FG\to\mathrm{Id}_C$. For original $a_2:X_2\to Y_2$, $a_3:X_3\to Y_3$
and actual $s:F(X_3)\to F(X_2)$, $t:F(Y_3)\to F(Y_2)$ with
$F(a_3);t=s;F(a_2)$, one has
$a_3;(\eta_{Y_3};G(t);\rho_{Y_2})=
(\eta_{X_3};G(s);\rho_{X_2});a_2$.
The original rectangle, naturality and functoriality prove the equation; no
expected original square, fullness, exactness or retraction outcome is assumed.

Source: derived here. -/
lemma section_descend_rectangle {X₂ X₃ Y₂ Y₃ : C}
    (a₂ : X₂ ⟶ Y₂) (a₃ : X₃ ⟶ Y₃)
    (s : F.obj X₃ ⟶ F.obj X₂) (t : F.obj Y₃ ⟶ F.obj Y₂)
    (h : F.map a₃ ≫ t = s ≫ F.map a₂) :
    a₃ ≫ (η.app Y₃ ≫ G.map t ≫ ρ.app Y₂) =
      (η.app X₃ ≫ G.map s ≫ ρ.app X₂) ≫ a₂ := by
  have hη : a₃ ≫ η.app Y₃ = η.app X₃ ≫ G.map (F.map a₃) := η.naturality a₃
  have hρ : G.map (F.map a₂) ≫ ρ.app Y₂ = ρ.app X₂ ≫ a₂ := ρ.naturality a₂
  calc
    a₃ ≫ (η.app Y₃ ≫ G.map t ≫ ρ.app Y₂) =
        (a₃ ≫ η.app Y₃) ≫ G.map t ≫ ρ.app Y₂ := by simp only [Category.assoc]
    _ = (η.app X₃ ≫ G.map (F.map a₃)) ≫ G.map t ≫ ρ.app Y₂ := by rw [hη]
    _ = η.app X₃ ≫ G.map (F.map a₃ ≫ t) ≫ ρ.app Y₂ := by
      rw [Category.assoc, ← Category.assoc (G.map (F.map a₃)), ← Functor.map_comp]
    _ = η.app X₃ ≫ G.map (s ≫ F.map a₂) ≫ ρ.app Y₂ := by rw [h]
    _ = η.app X₃ ≫ G.map s ≫ (G.map (F.map a₂) ≫ ρ.app Y₂) := by
      rw [Functor.map_comp, Category.assoc]
    _ = η.app X₃ ≫ G.map s ≫ (ρ.app X₂ ≫ a₂) := by rw [hρ]
    _ = (η.app X₃ ≫ G.map s ≫ ρ.app X₂) ≫ a₂ := by simp only [Category.assoc]

variable {S : ShortComplex C} (hS : S.ShortExact)
  (H : D ⥤ C) (η' : 𝟭 C ⟶ F ⋙ H) (ρ' : F ⋙ H ⟶ 𝟭 C)
  (w : η ≫ ρ = 𝟙 (𝟭 C)) (w' : η' ≫ ρ' = 𝟙 (𝟭 C))

include hS w w' in
/-- **Two actual functor retractions differ by a unique original inclusion primitive.**
Fix abelian $C,D$ with independent category worlds, original short exact
$S=(X_1\to^f X_2\to^g X_3)$ with witness $h_S$, a functor $F:C\to D$,
return functors $G,H:D\to C$, and actual natural retractions
$\eta;\rho=\mathrm{id}$ through $FG$ and $\eta';\rho'=\mathrm{id}$ through $FH$.
For an actual mapped section $s:F(X_3)\to F(X_2)$ with $s;F(g)=\mathrm{id}$,
there is a unique $a:X_3\to X_1$ with
$a;f=(\eta_{X_3};G(s);\rho_{X_2})-(\eta'_{X_3};H(s);\rho'_{X_2})$.
Both displayed sections are earned by the actual retraction formulas; their
difference is killed by the original projection. Native exactness constructs
the inclusion primitive and original monicity gives uniqueness, without
claiming equality of the two sections or assuming an output comparison.

Source: derived here. -/
lemma exists_unique_functor_retract_section_choice_difference
    (s : F.obj S.X₃ ⟶ F.obj S.X₂) (hs : s ≫ F.map S.g = 𝟙 (F.obj S.X₃)) :
    ∃! a : S.X₃ ⟶ S.X₁, a ≫ S.f =
      (η.app S.X₃ ≫ G.map s ≫ ρ.app S.X₂) -
        (η'.app S.X₃ ≫ H.map s ≫ ρ'.app S.X₂) :=
  exists_unique_section_difference hS _ _
    (section_descend_of_functor_retract F G η ρ w S.g s hs)
    (section_descend_of_functor_retract F H η' ρ' w' S.g s hs)

end CategoryTheory.ShortComplex.ShortExact

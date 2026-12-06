/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveInclusionCorrection
public import MathlibExt.CategoryTheory.Abelian.Projective.AugmentedExactComparison
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Strict projective comparisons of augmented short complexes

Let `S,T` be short complexes of nonnegative chain complexes, augmented to
object short complexes `A,B` by `ε` and `ρ`. Suppose `T` is short exact,
all three components of `ρ` are quasi-isomorphisms, the terms of `S.X₁`
and `S.X₂` are projective, the inclusion `S.f` has degreewise retractions,
and the object inclusion `B.f` is monic.

For an object morphism `φ : A ⟶ B` and prescribed endpoint chain maps
`a₁,a₃` compatible with `φ` and the augmentations, construct an actual
morphism of short complexes whose endpoint components are `a₁,a₃` and whose
middle component induces `φ.τ₂` after augmentation. The two endpoint
squares commute as equalities of chain maps.

The construction first uses the existing projective exact-target
augmentation lift. A lifted null homotopy corrects its projection; a second
null homotopy extended along the source inclusion corrects its inclusion.
Both corrections preserve the middle augmentation. The final native
`ShortComplex.homMk` packages these three chain maps and their strict squares.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let `S,T` be short complexes of nonnegative chain complexes in an abelian
category, with `T` short exact. Let their augmentations `ε,ρ` take values in
the degree-zero short complexes attached to `A,B`. Suppose all three target
augmentation components are quasi-isomorphisms, all terms of `S.X₁,S.X₂`
are projective, and `S.f` has the specified degreewise retractions.

For a morphism `φ : A → B` and prescribed endpoint chain maps `a₁,a₃`
compatible with its endpoint components, construct a middle chain map whose
two squares commute strictly and whose augmentation is the actual middle
component of `φ`. The object inclusion `B.f` is assumed monic; its degree-zero
chain map is proved monic from the native component criterion. No target
projectivity or injectivity is required. -/
theorem exists_strict_projective_shortComplex_comparison
    (A B : ShortComplex C) (S T : ShortComplex (ChainComplex C ℕ))
    (hT : T.ShortExact)
    (ε : S ⟶ A.map (single₀ C)) (ρ : T ⟶ B.map (single₀ C))
    [QuasiIso ρ.τ₁] [QuasiIso ρ.τ₂] [QuasiIso ρ.τ₃]
    [∀ n, Projective (S.X₁.X n)] [∀ n, Projective (S.X₂.X n)]
    [Mono B.f]
    (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n)
    (hr : ∀ n, S.f.f n ≫ r n = 𝟙 (S.X₁.X n))
    (φ : A ⟶ B) (a₁ : S.X₁ ⟶ T.X₁) (a₃ : S.X₃ ⟶ T.X₃)
    (h₁ : a₁ ≫ ρ.τ₁ = ε.τ₁ ≫ (single₀ C).map φ.τ₁)
    (h₃ : a₃ ≫ ρ.τ₃ = ε.τ₃ ≫ (single₀ C).map φ.τ₃) :
    ∃ a : S ⟶ T, a.τ₁ = a₁ ∧ a.τ₃ = a₃ ∧
      a.τ₂ ≫ ρ.τ₂ = ε.τ₂ ≫ (single₀ C).map φ.τ₂ := by
  haveI : Mono T.f := hT.mono_f
  haveI : Epi T.g := hT.epi_g
  haveI : Mono ((single₀ C).map B.f) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    cases n with
    | zero =>
        simpa only [single₀_obj_zero, single₀_map_f_zero] using (inferInstance : Mono B.f)
    | succ n =>
        refine ⟨fun g h _ => ?_⟩
        exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 B.X₁
          (n + 1) (by omega)).eq_of_tgt g h
  obtain ⟨a₀, h₀⟩ := exists_projectiveAugmentedExactComparison ε.τ₂ ρ.τ₂
    (fun n => inferInstance) φ.τ₂
  have hprojection : (a₀ ≫ T.g) ≫ ρ.τ₃ = (S.g ≫ a₃) ≫ ρ.τ₃ := by
    calc
      (a₀ ≫ T.g) ≫ ρ.τ₃ = a₀ ≫ (ρ.τ₂ ≫ (single₀ C).map B.g) := by
        simpa only [ShortComplex.map, Category.assoc] using
          congrArg (fun k => a₀ ≫ k) ρ.comm₂₃.symm
      _ = ε.τ₂ ≫ (single₀ C).map (φ.τ₂ ≫ B.g) := by
        rw [← Category.assoc, h₀, Category.assoc, ← Functor.map_comp]
      _ = ε.τ₂ ≫ (single₀ C).map (A.g ≫ φ.τ₃) := by rw [φ.comm₂₃]
      _ = (ε.τ₂ ≫ (single₀ C).map A.g) ≫ (single₀ C).map φ.τ₃ := by
        rw [Functor.map_comp, Category.assoc]
      _ = (S.g ≫ ε.τ₃) ≫ (single₀ C).map φ.τ₃ := by
        simpa only [ShortComplex.map] using
          congrArg (fun k => k ≫ (single₀ C).map φ.τ₃) ε.comm₂₃
      _ = (S.g ≫ a₃) ≫ ρ.τ₃ := by rw [Category.assoc, ← h₃, Category.assoc]
  obtain ⟨a₂, hp, _, haug⟩ := exists_projection_correction a₀ (S.g ≫ a₃)
    T.g ρ.τ₃ hprojection ρ.τ₂
  have hmiddle : a₂ ≫ ρ.τ₂ = ε.τ₂ ≫ (single₀ C).map φ.τ₂ := haug.trans h₀
  have hτ : T.f ≫ ρ.τ₂ = ρ.τ₁ ≫ (single₀ C).map B.f := ρ.comm₁₂.symm
  have hsquare : (S.f ≫ a₂) ≫ ρ.τ₂ =
      ε.τ₁ ≫ (single₀ C).map (A.f ≫ φ.τ₂) := by
    calc
      (S.f ≫ a₂) ≫ ρ.τ₂ = (S.f ≫ ε.τ₂) ≫ (single₀ C).map φ.τ₂ := by
        rw [Category.assoc, hmiddle, Category.assoc]
      _ = (ε.τ₁ ≫ (single₀ C).map A.f) ≫ (single₀ C).map φ.τ₂ := by
        simpa only [ShortComplex.map] using
          congrArg (fun k => k ≫ (single₀ C).map φ.τ₂) ε.comm₁₂.symm
      _ = ε.τ₁ ≫ (single₀ C).map (A.f ≫ φ.τ₂) := by
        rw [Category.assoc, ← Functor.map_comp]
  obtain ⟨a₂', hi, hp', _, ha'⟩ := exists_inclusion_correction S T hT.exact r hr
    a₁ a₂ a₃ hp ρ.τ₁ B.f ρ.τ₂ hτ ρ.τ₂ ε.τ₁ φ.τ₁ (A.f ≫ φ.τ₂)
    h₁ hsquare φ.comm₁₂.symm
  let a : S ⟶ T := ShortComplex.homMk a₁ a₂' a₃ hi.symm hp'
  exact ⟨a, rfl, rfl, ha'.trans hmiddle⟩

end ChainComplex

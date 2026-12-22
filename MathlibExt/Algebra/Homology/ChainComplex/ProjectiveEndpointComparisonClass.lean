/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointHomotopyCategory
public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveShortComplexComparison
public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveRelativeComparisonHomotopy

/-!
# The canonical class of an augmented strict projective comparison

Fix both endpoint chain maps and the middle augmented map. Consider the
classes in the endpoint homotopy category that have a strict representative
with exactly those data. Relative comparison homotopies make this set a
subsingleton under source short exactness, projectivity and specified
degreewise retractions, and the stated target exactness and left augmentation
conditions. The identity class has its actual identity representative.

The strict comparison construction supplies a representative when the full
target augmentation data are given. Consequently there is exactly one class
with the fixed data. Representatives themselves need not be equal; the
quotient remembers the equal endpoints and the two vanishing restrictions
on their homotopy. No injectivity or projectivity of the target is assumed.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The comparison classes with a strict representative having the given
left and right chain maps and with middle augmentation equal to `β`.
This is an image inside the native quotient hom-set, not a type of chosen
representatives or an assumption that a comparison exists. -/
def augmentedEndpointComparisonClasses
    (S T : ShortComplex (ChainComplex C ℕ)) {Z : C}
    (a₁ : S.X₁ ⟶ T.X₁) (a₃ : S.X₃ ⟶ T.X₃)
    (τ : T.X₂ ⟶ (single₀ C).obj Z) (β : S.X₂ ⟶ (single₀ C).obj Z) :
    Set ((ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj S ⟶
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj T) :=
  {x | ∃ a : S ⟶ T, a.τ₁ = a₁ ∧ a.τ₃ = a₃ ∧ a.τ₂ ≫ τ = β ∧
    (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map a = x}

/-- The actual identity morphism represents the identity class with identity
endpoints and unchanged middle augmentation. No exactness or projectivity
hypothesis is needed for this membership statement. -/
theorem identity_mem_augmentedEndpointComparisonClasses
    (S : ShortComplex (ChainComplex C ℕ)) {Z : C}
    (τ : S.X₂ ⟶ (single₀ C).obj Z) :
    (𝟙 ((ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj S)) ∈
      augmentedEndpointComparisonClasses S S (𝟙 S.X₁) (𝟙 S.X₃) τ τ := by
  refine ⟨𝟙 S, rfl, rfl, ?_, ?_⟩
  · change (𝟙 S.X₂) ≫ τ = τ
    exact Category.id_comp _
  · exact (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map_id S

/-- Suppose two comparison classes have fixed endpoints and representatives
over the actual augmented maps `ε ≫ single₀(f)` and `τ ≫ single₀(g)`.
Their native quotient composition has the composed endpoints and a strict
representative over `ε ≫ single₀(f ≫ g)`. Both augmentation equations are
used; endpoint-zero homotopy alone is not an augmentation hypothesis. -/
theorem comp_mem_augmentedEndpointComparisonClasses
    (S T U : ShortComplex (ChainComplex C ℕ)) {Y Z W : C}
    (ε : S.X₂ ⟶ (single₀ C).obj Y) (τ : T.X₂ ⟶ (single₀ C).obj Z)
    (ρ : U.X₂ ⟶ (single₀ C).obj W) (f : Y ⟶ Z) (g : Z ⟶ W)
    (a₁ : S.X₁ ⟶ T.X₁) (a₃ : S.X₃ ⟶ T.X₃)
    (b₁ : T.X₁ ⟶ U.X₁) (b₃ : T.X₃ ⟶ U.X₃)
    (x : (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj S ⟶
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj T)
    (y : (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj T ⟶
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj U)
    (hx : x ∈ augmentedEndpointComparisonClasses S T a₁ a₃ τ (ε ≫ (single₀ C).map f))
    (hy : y ∈ augmentedEndpointComparisonClasses T U b₁ b₃ ρ (τ ≫ (single₀ C).map g)) :
    x ≫ y ∈ augmentedEndpointComparisonClasses S U (a₁ ≫ b₁) (a₃ ≫ b₃) ρ
      (ε ≫ (single₀ C).map (f ≫ g)) := by
  rcases hx with ⟨a, ha₁, ha₃, haτ, hax⟩
  rcases hy with ⟨b, hb₁, hb₃, hbρ, hby⟩
  refine ⟨a ≫ b, ?_, ?_, ?_, ?_⟩
  · simp only [ShortComplex.comp_τ₁, ha₁, hb₁]
  · simp only [ShortComplex.comp_τ₃, ha₃, hb₃]
  · change (a.τ₂ ≫ b.τ₂) ≫ ρ = ε ≫ (single₀ C).map (f ≫ g)
    calc
      _ = a.τ₂ ≫ (τ ≫ (single₀ C).map g) := by
        rw [Category.assoc, hbρ]
      _ = (ε ≫ (single₀ C).map f) ≫ (single₀ C).map g := by
        rw [← Category.assoc, haτ]
      _ = _ := by rw [Category.assoc, ← Functor.map_comp]
  · rw [Functor.map_comp, hax, hby]

/-- Suppose the source is short exact with projective middle terms and the
specified degreewise retractions. Suppose the target is exact with monic
inclusion, and `T.f ≫ τ = ρ ≫ single₀(m)`, where `ρ` is a quasi-isomorphism
and `single₀(m)` is monic. Classes with fixed endpoints and middle augmentation
form a subsingleton. This states uniqueness of a class, not of a strict map. -/
theorem subsingleton_augmentedEndpointComparisonClasses
    (S T : ShortComplex (ChainComplex C ℕ)) (hS : S.ShortExact)
    (hT : T.Exact) [Mono T.f] [∀ n, Projective (S.X₂.X n)]
    (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n)
    (hr : ∀ n, S.f.f n ≫ r n = 𝟙 (S.X₁.X n))
    {Y Z : C} (ρ : T.X₁ ⟶ (single₀ C).obj Y) [QuasiIso ρ]
    (m : Y ⟶ Z) [Mono ((single₀ C).map m)]
    (τ : T.X₂ ⟶ (single₀ C).obj Z)
    (hτ : T.f ≫ τ = ρ ≫ (single₀ C).map m)
    (a₁ : S.X₁ ⟶ T.X₁) (a₃ : S.X₃ ⟶ T.X₃)
    (β : S.X₂ ⟶ (single₀ C).obj Z) :
    Subsingleton {x // x ∈ augmentedEndpointComparisonClasses S T a₁ a₃ τ β} := by
  refine ⟨?_⟩
  rintro ⟨x, a, ha₁, ha₃, haτ, hax⟩ ⟨y, b, hb₁, hb₃, hbτ, hby⟩
  apply Subtype.ext
  have hab₁ : a.τ₁ = b.τ₁ := ha₁.trans hb₁.symm
  have hab₃ : a.τ₃ = b.τ₃ := ha₃.trans hb₃.symm
  obtain ⟨H, hleft, hright⟩ := exists_relative_homotopy_of_strict_comparisons
    S T hS hT r hr ρ m τ hτ a b hab₁ hab₃ (haτ.trans hbτ.symm)
  have hclass :
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map a =
        (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map b :=
    CategoryTheory.Quotient.sound (ShortComplex.endpointHomotopic C (ComplexShape.down ℕ))
      ⟨hab₁, hab₃, H, hleft, hright⟩
  exact hax.symm.trans (hclass.trans hby)

/-- Let the source and target rows be short exact. Give their actual
augmentations into the singleton rows of `A,B`, with all three target
components quasi-isomorphisms. Suppose the left and middle source terms are
projective, the source inclusion has the specified degreewise retractions,
and `B.f` is monic. For `φ : A → B` and supplied endpoint maps over its two
endpoints, there is exactly one endpoint-homotopy class represented by a
strict comparison with those endpoints and the prescribed middle augmented
map. Existence uses the strict construction; uniqueness uses the earned
relative homotopy. Neither conclusion is supplied as an input. -/
theorem exists_unique_projective_endpoint_comparison_class
    (A B : ShortComplex C) (S T : ShortComplex (ChainComplex C ℕ))
    (hS : S.ShortExact) (hT : T.ShortExact)
    (ε : S ⟶ A.map (single₀ C)) (ρ : T ⟶ B.map (single₀ C))
    [QuasiIso ρ.τ₁] [QuasiIso ρ.τ₂] [QuasiIso ρ.τ₃]
    [∀ n, Projective (S.X₁.X n)] [∀ n, Projective (S.X₂.X n)] [Mono B.f]
    (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n)
    (hr : ∀ n, S.f.f n ≫ r n = 𝟙 (S.X₁.X n))
    (φ : A ⟶ B) (a₁ : S.X₁ ⟶ T.X₁) (a₃ : S.X₃ ⟶ T.X₃)
    (h₁ : a₁ ≫ ρ.τ₁ = ε.τ₁ ≫ (single₀ C).map φ.τ₁)
    (h₃ : a₃ ≫ ρ.τ₃ = ε.τ₃ ≫ (single₀ C).map φ.τ₃) :
    ∃! x : (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj S ⟶
        (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).obj T,
      x ∈ augmentedEndpointComparisonClasses S T a₁ a₃ ρ.τ₂
        (ε.τ₂ ≫ (single₀ C).map φ.τ₂) := by
  haveI : Mono T.f := hT.mono_f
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
  obtain ⟨a, ha₁, ha₃, haτ⟩ := exists_strict_projective_shortComplex_comparison
    A B S T hT ε ρ r hr φ a₁ a₃ h₁ h₃
  let x := (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map a
  have hx : x ∈ augmentedEndpointComparisonClasses S T a₁ a₃ ρ.τ₂
      (ε.τ₂ ≫ (single₀ C).map φ.τ₂) := ⟨a, ha₁, ha₃, haτ, rfl⟩
  have hsub := subsingleton_augmentedEndpointComparisonClasses S T hS hT.exact
    r hr ρ.τ₁ B.f ρ.τ₂ ρ.comm₁₂.symm a₁ a₃ (ε.τ₂ ≫ (single₀ C).map φ.τ₂)
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hxy : (⟨y, hy⟩ :
      {z // z ∈ augmentedEndpointComparisonClasses S T a₁ a₃ ρ.τ₂
        (ε.τ₂ ≫ (single₀ C).map φ.τ₂)}) = ⟨x, hx⟩ := hsub.allEq _ _
  exact congrArg Subtype.val hxy

end ChainComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.DerivedCoefficientRows
public import MathlibExt.CategoryTheory.Functor.Derived.RelativeModelCoefficientTransforms

/-!
# Exact derived coefficient rows from original adapted models

An original short complex $S$ of three coefficient functors has its native
derived row at $B(LK)$. For an actual target replacement
$v:\Gamma I\to\Phi'J$ and source weak map $u:K\to I$, the three original
relative forward comparisons construct an isomorphism from the original row
evaluated at $\Phi'J$ to that derived row. Structural derivability of each
coefficient functor earns the three component isomorphisms.

Exactness and short exactness therefore hold for the derived row exactly when
they hold for the actual original adapted row. Exact coefficient readers preserve
the resulting short-exact row. This is not a global exactness assertion for an
arbitrary reader or for right derivation on unrelated original coefficients.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe uA' vA' uC vC uC' vC' uD vD uD' vD' uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A' : MorphismProperty A'}
  [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (S : ShortComplex (C' ⥤ E'))
  [S.X₁.HasRightDerivedFunctor W'] [S.X₂.HasRightDerivedFunctor W']
  [S.X₃.HasRightDerivedFunctor W']

/-- **The original forward models construct the actual derived coefficient-row isomorphism.**
At $u\in W$ and $v:\Gamma I\to\Phi'J$ in $W'$, the component maps are
the actual $d^i_{u,v}$. Their isomorphisms are earned from the three structural
derivability witnesses, and the original coefficient characteristics prove both squares.

Source: derived here. -/
def relativeDerivedCoefficientRowModelIso
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    S.map ((evaluation C' E').obj (Φ'.functor.obj J)) ≅
      rightDerivedCoefficientShortComplex L' W' S (B.obj (L.obj K)) := by
  let d₁ := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := S.X₁) u hu v hv
  let d₂ := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := S.X₂) u hu v hv
  let d₃ := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := S.X₃) u hu v hv
  letI : IsIso d₁ := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := S.X₁) (Φ' := Φ') (h' := h₁) J u hu v hv
  letI : IsIso d₂ := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := S.X₂) (Φ' := Φ') (h' := h₂) J u hu v hv
  letI : IsIso d₃ := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := S.X₃) (Φ' := Φ') (h' := h₃) J u hu v hv
  exact ShortComplex.isoMk (asIso d₁) (asIso d₂) (asIso d₃)
    (relativeTargetResolutionComparison_coefficient_naturality Γ L L' B ω
      S.X₁ S.X₂ S.f u hu v hv).symm
    (relativeTargetResolutionComparison_coefficient_naturality Γ L L' B ω
      S.X₂ S.X₃ S.g u hu v hv).symm

/-- **Derived coefficient-row exactness is the actual original adapted-row exactness.**
For the specified $u,v$, exactness at $B(LK)$ is equivalent to exactness of
$S$ evaluated at $\Phi'J$. The earned three-component model isomorphism gives
the equivalence without assuming an exactness conclusion for derived coefficients.

Source: derived here. -/
theorem relativeDerivedCoefficientRow_exact_iff
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    (rightDerivedCoefficientShortComplex L' W' S (B.obj (L.obj K))).Exact ↔
      (S.map ((evaluation C' E').obj (Φ'.functor.obj J))).Exact :=
  (ShortComplex.exact_iff_of_iso
    (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv)).symm

/-- **Derived coefficient-row short exactness is the actual original adapted-row short exactness.**
The same original forward model isomorphism transports exactness and the actual
mono and epi conditions. No desired comparison or reader exactness is a premise.

Source: derived here. -/
theorem relativeDerivedCoefficientRow_shortExact_iff
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    (rightDerivedCoefficientShortComplex L' W' S (B.obj (L.obj K))).ShortExact ↔
      (S.map ((evaluation C' E').obj (Φ'.functor.obj J))).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso
    (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv)).symm

/-- **Independent original relative models agree on adapted coefficient-row short exactness.**
Two pairs $u,v$ and $u',v'$ over the same original $K$ give the same derived
coefficient row at $B(LK)$. Their actual model isomorphisms show that the two
original rows evaluated at $\Phi'J$ and $\Phi'J'$ are short exact together.

Source: derived here. -/
theorem relativeOriginalCoefficientRows_shortExact_independentModels
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J J' : A') {K I I' : C} (u : K ⟶ I) (hu : W u) (u' : K ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') :
    (S.map ((evaluation C' E').obj (Φ'.functor.obj J))).ShortExact ↔
      (S.map ((evaluation C' E').obj (Φ'.functor.obj J'))).ShortExact :=
  (relativeDerivedCoefficientRow_shortExact_iff Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv).symm.trans
    (relativeDerivedCoefficientRow_shortExact_iff Γ L L' B ω S Φ' h₁ h₂ h₃ J' u' hu' v' hv')

/-- **An actual exact coefficient reader preserves the earned derived short-exact row.**
If $P:E'\to Z$ preserves finite limits and colimits and the original adapted
row is short exact, its actual derived row remains short exact after $P$.
The exactness assumptions apply to $P$ explicitly; arbitrary nonflat tensor
readers are not asserted to meet them.

Source: derived here. -/
theorem relativeDerivedCoefficientRow_map_shortExact
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
    (P : E' ⥤ Z) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (hs : (S.map ((evaluation C' E').obj (Φ'.functor.obj J))).ShortExact) :
    ((rightDerivedCoefficientShortComplex L' W' S (B.obj (L.obj K))).map P).ShortExact := by
  have hd := (relativeDerivedCoefficientRow_shortExact_iff Γ L L' B ω S Φ' h₁ h₂ h₃
    J u hu v hv).2 hs
  exact hd.map_of_exact P

/-- **Splitting of the derived coefficient row is splitting of the actual adapted original row.**
The earned three-component model isomorphism transports a native splitting in
both directions. This compares the original rows themselves; arbitrary coefficient
readers are not asserted to reflect or preserve nonsplitting.

Source: derived here. -/
theorem relativeDerivedCoefficientRow_splitting_iff
    (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
    (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)
    (J : A') {K I : C} (u : K ⟶ I) (hu : W u)
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    Nonempty (rightDerivedCoefficientShortComplex L' W' S (B.obj (L.obj K))).Splitting ↔
      Nonempty (S.map ((evaluation C' E').obj (Φ'.functor.obj J))).Splitting := by
  let e := relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv
  constructor
  · rintro ⟨s⟩
    exact ⟨s.ofIso e.symm⟩
  · rintro ⟨s⟩
    exact ⟨s.ofIso e⟩

end CategoryTheory.Functor

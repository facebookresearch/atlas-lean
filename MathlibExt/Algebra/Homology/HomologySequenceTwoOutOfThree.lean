/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceFirstMiddleFour

/-!
# Two-out-of-three quasi-isomorphisms in original short exact sequences

The first and middle four-lemma criteria complement the native third-term
criterion. All conclusions concern the actual three maps of the given short
exact sequence morphism. No chosen resolution, derived category or total model
appears. The family and composite forms retain the original commutative squares.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.HomologySequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}
    {S T U : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)

/-- **First quasi-isomorphism from the other two original maps.**

For a morphism of original short exact sequences, quasi-isomorphisms
\(φ_2,φ_3\) imply that \(φ_1\) is a quasi-isomorphism in every degree.

Source: derived here.
-/
theorem quasiIso_first (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  letI := h₂
  letI := h₃
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_first φ hS hT
  all_goals infer_instance

/-- **Middle quasi-isomorphism from the outer original maps.**

For a morphism of original short exact sequences, quasi-isomorphisms
\(φ_1,φ_3\) imply that \(φ_2\) is a quasi-isomorphism in every degree.

Source: derived here.
-/
theorem quasiIso_middle (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  letI := h₁
  letI := h₃
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_middle φ hS hT
  all_goals infer_instance

/-- **First-middle equivalence with the original last map fixed.**

If \(φ_3\) is a quasi-isomorphism, then
\(\operatorname{QI}(φ_1)\iff\operatorname{QI}(φ_2)\).

Source: derived here.
-/
theorem quasiIso_first_iff_middle (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ ↔ QuasiIso φ.τ₂ :=
  ⟨fun h₁ => quasiIso_middle φ hS hT h₁ h₃,
    fun h₂ => quasiIso_first φ hS hT h₂ h₃⟩

/-- **Middle-last equivalence with the original first map fixed.**

If \(φ_1\) is a quasi-isomorphism, then
\(\operatorname{QI}(φ_2)\iff\operatorname{QI}(φ_3)\).

Source: derived here.
-/
theorem quasiIso_middle_iff_last (h₁ : QuasiIso φ.τ₁) :
    QuasiIso φ.τ₂ ↔ QuasiIso φ.τ₃ :=
  ⟨fun h₂ => quasiIso_τ₃ φ hS hT h₁ h₂,
    fun h₃ => quasiIso_middle φ hS hT h₁ h₃⟩

/-- **First-last equivalence with the original middle map fixed.**

If \(φ_2\) is a quasi-isomorphism, then
\(\operatorname{QI}(φ_1)\iff\operatorname{QI}(φ_3)\).

Source: derived here.
-/
theorem quasiIso_first_iff_last (h₂ : QuasiIso φ.τ₂) :
    QuasiIso φ.τ₁ ↔ QuasiIso φ.τ₃ :=
  ⟨fun h₁ => quasiIso_τ₃ φ hS hT h₁ h₂,
    fun h₃ => quasiIso_first φ hS hT h₂ h₃⟩

/-- **Original connecting map conjugated by outer quasi-isomorphisms.**

For \(c(i,j)\), the original outer homology isomorphisms give
\(\delta_S=H_i(φ_3)\,;\,\delta_T\,;\,H_j(φ_1)^{-1}\).

Source: derived here.
-/
theorem quasiIso_outer_connecting_conjugation
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃)
    (i j : I) (hij : c.Rel i j) :
    hS.δ i j hij = homologyMap φ.τ₃ i ≫ hT.δ i j hij ≫ inv (homologyMap φ.τ₁ j) := by
  letI := h₁
  letI := h₃
  apply (cancel_mono (homologyMap φ.τ₁ j)).1
  rw [δ_naturality φ hS hT i j hij, Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- **Familywise first-middle equivalence on original sequence morphisms.**

For each \(a\), let \(φ_a:S_a\to T_a\) be a map of original short exact
sequences. If every \((φ_a)_3\) is a quasi-isomorphism, then the first
maps are all quasi-isomorphisms exactly when the middle maps are.

Source: derived here.
-/
theorem family_quasiIso_first_iff_middle {A : Type*}
    {S₀ T₀ : A → ShortComplex (HomologicalComplex C c)} (φ₀ : ∀ a, S₀ a ⟶ T₀ a)
    (hS₀ : ∀ a, (S₀ a).ShortExact) (hT₀ : ∀ a, (T₀ a).ShortExact)
    (h₃ : ∀ a, QuasiIso (φ₀ a).τ₃) :
    (∀ a, QuasiIso (φ₀ a).τ₁) ↔ (∀ a, QuasiIso (φ₀ a).τ₂) :=
  ⟨fun h a => (quasiIso_first_iff_middle (φ₀ a) (hS₀ a) (hT₀ a) (h₃ a)).1 (h a),
    fun h a => (quasiIso_first_iff_middle (φ₀ a) (hS₀ a) (hT₀ a) (h₃ a)).2 (h a)⟩

/-- **The original middle map of a composite of outer quasi-isomorphisms.**

For original maps \(S\xrightarrow{φ}T\xrightarrow{ψ}U\), if both outer
maps of each morphism are quasi-isomorphisms, then
\((φ\,;\,ψ)_2=φ_2\,;\,ψ_2\) is a quasi-isomorphism.

Source: derived here.
-/
theorem quasiIso_middle_comp (ψ : T ⟶ U) (hU : U.ShortExact)
    (hφ₁ : QuasiIso φ.τ₁) (hφ₃ : QuasiIso φ.τ₃)
    (hψ₁ : QuasiIso ψ.τ₁) (hψ₃ : QuasiIso ψ.τ₃) :
    QuasiIso (φ ≫ ψ).τ₂ := by
  letI := quasiIso_middle φ hS hT hφ₁ hφ₃
  letI := quasiIso_middle ψ hT hU hψ₁ hψ₃
  change QuasiIso (φ.τ₂ ≫ ψ.τ₂)
  infer_instance

end HomologicalComplex.HomologySequence

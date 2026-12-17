/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.FromComplex
public import MathlibExt.Algebra.Homology.Embedding.UpNatToInt
public import MathlibExt.Algebra.Homology.Embedding.ExtendExact

/-!
# δ-functors of nonnegative chain and cochain families

Let `A` be preadditive, `B` abelian, and `F` an additive short-exact-sequence-preserving
family of chain or cochain complexes over `B` indexed by `ℕ`. The direct constructors retain
literal nonnegative homology or cohomology and their native connecting maps.
The existing extension-by-zero cochain construction and its comparison maps
remain available.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

private theorem chainZeroEpi {C : Type u₂} [Category.{v₂} C] [Abelian C]
    {K L : ChainComplex C ℕ} (φ : K ⟶ L) [Epi (φ.f 0)] :
    Epi (HomologicalComplex.homologyMap φ 0) := by
  let _ : Epi (HomologicalComplex.opcyclesMap φ 0) := inferInstance
  have h : HomologicalComplex.homologyMap φ 0 =
      K.isoHomologyι₀.hom ≫ HomologicalComplex.opcyclesMap φ 0 ≫ L.isoHomologyι₀.inv := by
    apply (cancel_epi K.isoHomologyι₀.inv).1
    simp only [Iso.inv_hom_id_assoc]
    exact ChainComplex.isoHomologyι₀_inv_naturality φ
  rw [h]
  infer_instance

private theorem cochainZeroMono {C : Type u₂} [Category.{v₂} C] [Abelian C]
    {K L : CochainComplex C ℕ} (φ : K ⟶ L) [Mono (φ.f 0)] :
    Mono (HomologicalComplex.homologyMap φ 0) := by
  let _ : Mono (HomologicalComplex.cyclesMap φ 0) := inferInstance
  have h : HomologicalComplex.homologyMap φ 0 =
      K.isoHomologyπ₀.inv ≫ HomologicalComplex.cyclesMap φ 0 ≫ L.isoHomologyπ₀.hom := by
    apply (cancel_mono L.isoHomologyπ₀.inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact CochainComplex.isoHomologyπ₀_inv_naturality φ
  rw [h]
  infer_instance

namespace HomologicalDeltaFunctor

variable (A : Type u₁) [Category.{v₁} A] [Preadditive A]
  (B : Type u₂) [Category.{v₂} B] [Abelian B]

/-- For preadditive `A`, abelian `B`, and an additive short-exact-sequence-preserving family `F : A
→ ChainComplex B ℕ`, the original `H_n(F(-))` form a homological δ-functor. The degree-zero
opcycles comparison makes the endpoint epi without an extra vanishing hypothesis. -/
noncomputable def ofNonnegativeChains (F : A ⥤ ChainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) :
    HomologicalDeltaFunctor A B :=
  ofHomologyOfEpiZero A B F hF id (fun n => by rfl) (fun S => by
    let _ : Epi (S.obj.map F).g := (hF S).epi_g
    let _ : Epi ((S.obj.map F).g.f 0) := inferInstance
    exact chainZeroEpi (S.obj.map F).g)

/-- For preadditive `A`, abelian `B`, and additive short-exact-sequence-preserving `F : A →
ChainComplex B ℕ`, the degree-`n` functor of the homological δ-functor is literally `F ⋙
homologyFunctor B (down ℕ) n`. -/
@[simp]
theorem ofNonnegativeChains_T (F : A ⥤ ChainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) (n : ℕ) :
    (ofNonnegativeChains A B F hF).T n =
      F ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.down ℕ) n := rfl

/-- For preadditive `A`, abelian `B`, and additive short-exact-sequence-preserving `F : A →
ChainComplex B ℕ`, the connecting map on a short exact sequence `S` is its mapped boundary
`H_(n+1)(F(S.X₃)) → H_n(F(S.X₁))`. -/
@[simp]
theorem ofNonnegativeChains_connecting_app (F : A ⥤ ChainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact)
    (n : ℕ) (S : ShortComplex.ShortExactSequences A) :
    ((ofNonnegativeChains A B F hF).connecting n).app S =
      (hF S).δ (n + 1) n (by rfl) := rfl

end HomologicalDeltaFunctor

end CategoryTheory

namespace CategoryTheory.CohomologicalDeltaFunctor

variable (A : Type u₁) [Category.{v₁} A] [Preadditive A]
  (B : Type u₂) [Category.{v₂} B] [Abelian B]

/-- For preadditive `A`, abelian `B`, and an additive short-exact-sequence-preserving family `F : A
→ CochainComplex B ℕ`, the original `H^n(F(-))` form a cohomological δ-functor. The degree-zero
cycles comparison makes the endpoint mono without extending the complex or requiring extra
vanishing. -/
noncomputable def ofNonnegativeCochains
    (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) :
    CohomologicalDeltaFunctor A B :=
  ofHomologyOfMonoZero A B F hF id (fun n => by rfl) (fun S => by
    let _ : Mono (S.obj.map F).f := (hF S).mono_f
    let _ : Mono ((S.obj.map F).f.f 0) := inferInstance
    exact cochainZeroMono (S.obj.map F).f)

/-- For preadditive `A`, abelian `B`, and additive short-exact-sequence-preserving `F : A →
CochainComplex B ℕ`, the degree-`n` functor of the direct cohomological δ-functor is literally
`F ⋙ homologyFunctor B (up ℕ) n`. -/
@[simp]
theorem ofNonnegativeCochains_T (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) (n : ℕ) :
    (ofNonnegativeCochains A B F hF).T n =
      F ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n := rfl

/-- For preadditive `A`, abelian `B`, and additive short-exact-sequence-preserving `F : A →
CochainComplex B ℕ`, the connecting map on a short exact sequence `S` is its original boundary
`H^n(F(S.X₃)) → H^(n+1)(F(S.X₁))`. -/
@[simp]
theorem ofNonnegativeCochains_connecting_app
    (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact)
    (n : ℕ) (S : ShortComplex.ShortExactSequences A) :
    ((ofNonnegativeCochains A B F hF).connecting n).app S =
      (hF S).δ n (n + 1) (by rfl) := rfl

/-- For a preadditive category A, an abelian category B and an additive
short-exact-sequence-preserving family F of nonnegative cochain complexes,
extend F(X) by zero to integer degrees and take its degree-(n : ℤ) homology.
The resulting cohomological δ-functor has its degree-n comparison to the
original Hⁿ(F(X)) through the extension homology isomorphism. Its connecting
maps are those of the integer extension, transported by that comparison. -/
def ofExtendedNonnegativeCochains (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) :
    CohomologicalDeltaFunctor A B :=
  ofHomology A B (F ⋙ ComplexShape.embeddingUpNat.extendFunctor B)
    (fun S ↦ by
      simpa only [ShortComplex.map_comp] using
        ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingUpNat
          (S.obj.map F) (hF S))
    (fun n ↦ (n : ℤ))
    (fun n ↦ by change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ); simp)
    (-1 : ℤ) (by change (-1 : ℤ) + 1 = (0 : ℤ); norm_num)
    (fun X ↦ HomologicalComplex.isZero_homology_extendUpNat_neg
      (F.obj X) (-1) (by norm_num))

/-- For additive short-exact-sequence-preserving
`F : A → CochainComplex B ℕ`, with `A` preadditive and `B` abelian,
the degree-`n` functor of the resulting δ-functor is naturally
isomorphic to `F ⋙ homologyFunctor B (up ℕ) n`. -/
def ofExtendedNonnegativeCochainsHomologyIso (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) (n : ℕ) :
    (ofExtendedNonnegativeCochains A B F hF).T n ≅
      F ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n := by
  change (F ⋙ ComplexShape.embeddingUpNat.extendFunctor B) ⋙
      HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ) ≅ _
  exact Functor.associator F (ComplexShape.embeddingUpNat.extendFunctor B)
      (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)) ≪≫
    Functor.isoWhiskerLeft F
      (HomologicalComplex.homologyFunctorExtendUpNatIso (C := B) n)

/-- For additive short-exact-sequence-preserving
`F : A → CochainComplex B ℕ`, with `A` preadditive and `B` abelian,
the degree-`n` comparison at `X ∈ A` is the homology isomorphism
from the extension-by-zero complex of `F(X)` to its original degree-`n` homology. -/
theorem ofExtendedNonnegativeCochainsHomologyIso_hom_app
    (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact)
    (n : ℕ) (X : A) :
    (ofExtendedNonnegativeCochainsHomologyIso A B F hF n).hom.app X =
      ((F.obj X).extendHomologyIso ComplexShape.embeddingUpNat rfl).hom := by
  change (Functor.associator F (ComplexShape.embeddingUpNat.extendFunctor B)
      (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ))).hom.app X ≫
    (Functor.isoWhiskerLeft F
      (HomologicalComplex.homologyFunctorExtendUpNatIso (C := B) n)).hom.app X = _
  have hComponent :
      (HomologicalComplex.homologyFunctorExtendUpNatIso (C := B) n).hom.app (F.obj X) =
        ((F.obj X).extendHomologyIso ComplexShape.embeddingUpNat rfl).hom := by
    change (HomologicalComplex.extendHomologyFunctorIso (C := B)
        ComplexShape.embeddingUpNat n (n : ℤ) rfl).hom.app (F.obj X) = _
    exact HomologicalComplex.extendHomologyFunctorIso_hom_app
      ComplexShape.embeddingUpNat n (n : ℤ) rfl (F.obj X)
  simpa only [Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.id_comp] using hComponent

/-- For additive short-exact-sequence-preserving
`F : A → CochainComplex B ℕ`, with `A` preadditive and `B` abelian,
the degree-`n` comparison carries the constructed connecting map
to the boundary `Hⁿ(F(S.X₃)) → Hⁿ⁺¹(F(S.X₁))` of every
short exact sequence `S` in `A`. -/
theorem ofExtendedNonnegativeCochains_connecting_app
    (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact)
    (n : ℕ) (S : ShortComplex.ShortExactSequences A) :
    (ofExtendedNonnegativeCochainsHomologyIso A B F hF n).hom.app S.obj.X₃ ≫
        (hF S).δ n (n + 1) (by rfl) =
      ((ofExtendedNonnegativeCochains A B F hF).connecting n).app S ≫
        (ofExtendedNonnegativeCochainsHomologyIso A B F hF (n + 1)).hom.app S.obj.X₁ := by
  rw [ofExtendedNonnegativeCochainsHomologyIso_hom_app,
    ofExtendedNonnegativeCochainsHomologyIso_hom_app]
  change ((F.obj S.obj.X₃).extendHomologyIso ComplexShape.embeddingUpNat rfl).hom ≫
      (hF S).δ n (n + 1) (by rfl) =
    (ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingUpNat
      (S.obj.map F) (hF S)).δ (n : ℤ) ((n + 1 : ℕ) : ℤ)
        (by change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ); simp) ≫
      ((F.obj S.obj.X₁).extendHomologyIso ComplexShape.embeddingUpNat rfl).hom
  exact ShortComplex.ShortExact.map_extendFunctor_δ ComplexShape.embeddingUpNat
    (S.obj.map F) (hF S) n (n + 1) (n : ℤ) ((n + 1 : ℕ) : ℤ) rfl rfl
    (by rfl) (by change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ); simp)

/-- Its degree functor is naturally identified with the original Nat homology. -/
def ofNonnegativeCochainsHomologyIso (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact) (n : ℕ) :
    (ofExtendedNonnegativeCochains A B F hF).T n ≅
      F ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n :=
  ofExtendedNonnegativeCochainsHomologyIso A B F hF n

/-- A degree component is the homology comparison of the extension. -/
theorem ofNonnegativeCochainsHomologyIso_hom_app
    (F : A ⥤ CochainComplex B ℕ) [F.Additive]
    (hF : ∀ S : ShortComplex.ShortExactSequences A, (S.obj.map F).ShortExact)
    (n : ℕ) (X : A) :
    (ofNonnegativeCochainsHomologyIso A B F hF n).hom.app X =
      ((F.obj X).extendHomologyIso ComplexShape.embeddingUpNat rfl).hom :=
  ofExtendedNonnegativeCochainsHomologyIso_hom_app A B F hF n X

end CategoryTheory.CohomologicalDeltaFunctor

end

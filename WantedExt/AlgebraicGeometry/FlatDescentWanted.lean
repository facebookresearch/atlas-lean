/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import MathlibExt.Algebra.DescentCofaces

/-!
# Wanted statements on fpqc descent

Target statements for flat descent on schemes: fpqc descent of affine and quasi-affine
morphisms, fpqc coverings as universal effective epimorphisms together with an affine
criterion, and faithfully flat descent for modules, the last one phrased with the descent
coface maps of `MathlibExt.Algebra.DescentCofaces`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct ChangeOfRings

universe u v

namespace WantedExt.AlgebraicGeometry.FlatDescent

/-- **Fpqc descent of affine and quasi-affine morphisms.** Let `f : X ⟶ Y` be a morphism of
schemes and let `𝒰` be an fpqc covering of `Y`: a family of flat morphisms
`𝒰.f i : 𝒰.X i ⟶ Y` such that every affine open of `Y` is the union of the images of
quasi-compact opens of finitely many of the `𝒰.X i`. Write `f_i : X ×_Y 𝒰.X i ⟶ 𝒰.X i` for
the base change of `f` along `𝒰.f i`. Then

1. `f` is affine if and only if every `f_i` is affine, and
2. `f` is quasi-affine if and only if every `f_i` is quasi-affine.

A morphism is quasi-affine when the preimage of every affine open of its target is a
quasi-affine scheme; this condition is written out in the statement.

Source: The Stacks Project, [Lemma 35.23.20, Tag 02L5](https://stacks.math.columbia.edu/tag/02L5)
(being affine is a property of morphisms that is fpqc local on the target) and
[Lemma 35.23.22, Tag 02L7](https://stacks.math.columbia.edu/tag/02L7) (the same for being
quasi-affine), with quasi-affine morphisms as in
[Definition 29.13.1, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK). -/
theorem_wanted isAffineHom_iff_and_isQuasiAffine_iff_of_fpqcCover {X Y : Scheme.{u}}
    (f : X ⟶ Y) (𝒰 : Y.Cover.{v} Scheme.fpqcPrecoverage) :
    (IsAffineHom f ↔ ∀ i, IsAffineHom (pullback.snd f (𝒰.f i))) ∧
      ((∀ U : Y.Opens, IsAffineOpen U → (f ⁻¹ᵁ U).toScheme.IsQuasiAffine) ↔
        ∀ i, ∀ U : (𝒰.X i).Opens, IsAffineOpen U →
          ((pullback.snd f (𝒰.f i)) ⁻¹ᵁ U).toScheme.IsQuasiAffine)

/-- **Fpqc coverings are universal effective epimorphisms, and an affine criterion.**

1. Let `𝒰` be an fpqc covering of a scheme `T` and let `g : T' ⟶ T` be any morphism; write
   `T'_i = 𝒰.X i ×_T T'`. For every scheme `Y`, every family of morphisms `x i : T'_i ⟶ Y`
   whose two restrictions to each `T'_i ×_{T'} T'_j` agree is the restriction of exactly one
   morphism `T' ⟶ Y`. Equivalently, the diagram of sets
   `Mor(T', Y) → ∏ᵢ Mor(T'_i, Y) ⇉ ∏ᵢⱼ Mor(T'_i ×_{T'} T'_j, Y)` is an equalizer.
2. Let `A` be a commutative ring, `B i` a family of `A`-algebras and
   `f i : Spec (B i) ⟶ Spec A` the induced morphisms. Say that the family `f` is a universal
   effective epimorphism of schemes when the conclusion of part 1 holds for it, for every
   `g : T' ⟶ Spec A` and every scheme `Y`.
   * If it is, then for every `A`-module `M` the diagram
     `M → ∏ᵢ M ⊗[A] B i ⇉ ∏ᵢⱼ M ⊗[A] (B i ⊗[A] B j)` is an equalizer of modules: the map
     `m ↦ (m ⊗ 1)ᵢ` is injective, and its image is the set of families whose two images
     (through `B i → B i ⊗[A] B j` and `B j → B i ⊗[A] B j`) agree.
   * Conversely, if this equalizer condition holds for every `A`-module `M`, and for every
     affine scheme `Y` with a morphism `Y ⟶ Spec A` the map `∐ᵢ Spec (B i) ×_{Spec A} Y → Y`
     is submersive (a quotient map of topological spaces), then the family is a universal
     effective epimorphism of schemes.

Source: The Stacks Project, [Lemma 35.13.7, Tag 023Q](https://stacks.math.columbia.edu/tag/023Q)
for part 1, with fpqc coverings as in
[Definition 34.9.1, Tag 022B](https://stacks.math.columbia.edu/tag/022B);
[Lemma 35.13.2, Tag 0EUA](https://stacks.math.columbia.edu/tag/0EUA), which equates the
module equalizer condition (stated for quasi-coherent modules on `Spec A`) with being a
universal effective epimorphism in the category of affine schemes; and
[Lemma 35.13.5, Tag 0EUD](https://stacks.math.columbia.edu/tag/0EUD) for the converse in
part 2. The sources do not prove the step from a universal effective epimorphism of schemes
to one of affine schemes used in the first implication of part 2. -/
theorem_wanted fpqc_universalEffectiveEpi_and_affine_criterion :
    (∀ (T : Scheme.{u}) (𝒰 : T.Cover.{v} Scheme.fpqcPrecoverage) (T' : Scheme.{u})
      (g : T' ⟶ T) (Y : Scheme.{u}) (x : ∀ i, pullback (𝒰.f i) g ⟶ Y),
      (∀ i j, pullback.fst (pullback.snd (𝒰.f i) g) (pullback.snd (𝒰.f j) g) ≫ x i =
        pullback.snd (pullback.snd (𝒰.f i) g) (pullback.snd (𝒰.f j) g) ≫ x j) →
      ∃! y : T' ⟶ Y, ∀ i, pullback.snd (𝒰.f i) g ≫ y = x i) ∧
    ∀ (A : Type u) [CommRing A] (ι : Type u) (B : ι → Type u) [∀ i, CommRing (B i)]
      [∀ i, Algebra A (B i)],
      let f : ∀ i, Spec (CommRingCat.of (B i)) ⟶ Spec (CommRingCat.of A) :=
        fun i => Spec.map (CommRingCat.ofHom (algebraMap A (B i)))
      let UEE : Prop := ∀ (T' : Scheme.{u}) (g : T' ⟶ Spec (CommRingCat.of A))
        (Y : Scheme.{u}) (x : ∀ i, pullback (f i) g ⟶ Y),
        (∀ i j, pullback.fst (pullback.snd (f i) g) (pullback.snd (f j) g) ≫ x i =
          pullback.snd (pullback.snd (f i) g) (pullback.snd (f j) g) ≫ x j) →
        ∃! y : T' ⟶ Y, ∀ i, pullback.snd (f i) g ≫ y = x i
      let Eqz : Prop := ∀ (M : Type u) [AddCommGroup M] [Module A M],
        Function.Injective (fun (m : M) (i : ι) => m ⊗ₜ[A] (1 : B i)) ∧
        ∀ z : ∀ i, M ⊗[A] B i,
          (∀ i j, LinearMap.lTensor M
              (Algebra.TensorProduct.includeLeft : B i →ₐ[A] B i ⊗[A] B j).toLinearMap (z i) =
            LinearMap.lTensor M
              (Algebra.TensorProduct.includeRight : B j →ₐ[A] B i ⊗[A] B j).toLinearMap (z j)) ↔
          ∃ m : M, ∀ i, z i = m ⊗ₜ[A] (1 : B i)
      let Sub : Prop := ∀ (Y : Scheme.{u}) [IsAffine Y] (g : Y ⟶ Spec (CommRingCat.of A)),
        Topology.IsQuotientMap ⇑(Sigma.desc fun i => pullback.snd (f i) g)
      (UEE → Eqz) ∧ (Eqz ∧ Sub → UEE)

open Algebra.DescentCofaces in
/-- **Faithfully flat descent for modules.** Let `A → B` be a faithfully flat homomorphism of
commutative rings. A descent datum relative to `A → B` is a `B`-module `N` with an
isomorphism `φ` from the extension of scalars of `N` along `i₁ : b ↦ b ⊗ 1` to its extension
along `i₂ : b ↦ 1 ⊗ b`, of `B ⊗[A] B`-modules, satisfying the cocycle condition `Cocycle`;
on elements, `φ` sends `n ⊗ 1` to an element of `B ⊗[A] N`. Then:

1. Every descent datum `(N, φ)` is effective: there are an `A`-module `M` and an isomorphism
   `e : B ⊗[A] M ≅ N` of `B`-modules that is a morphism of descent data from the canonical
   datum `canonical A B M` to `φ`. Moreover `M` is the equalizer `H⁰`: the `A`-linear map
   `m ↦ e (1 ⊗ m)` is injective with image `{n ∈ N | φ (n ⊗ 1) = 1 ⊗ n}`.
2. Extension of scalars is fully faithful onto descent data: for `A`-modules `M` and `M'`, a
   `B`-linear map `g : B ⊗[A] M ⟶ B ⊗[A] M'` is a morphism of the canonical descent data if
   and only if `g = B ⊗ h` for exactly one `A`-linear map `h : M ⟶ M'`.

Parts 1 and 2 say that `M ↦ (B ⊗[A] M, can)` is essentially surjective and fully faithful
onto descent data, that is, an equivalence, with quasi-inverse `(N, φ) ↦ H⁰`.

Source: The Stacks Project, [Proposition 35.3.9, Tag 023N](https://stacks.math.columbia.edu/tag/023N),
with descent data for modules and their morphisms as in
[Definition 35.3.1, Tag 023G](https://stacks.math.columbia.edu/tag/023G) and effective descent
data as in [Definition 35.3.4, Tag 023J](https://stacks.math.columbia.edu/tag/023J). -/
theorem_wanted faithfullyFlat_descent_modules (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] :
    (∀ (N : ModuleCat.{u} B)
      (φ : (ModuleCat.extendScalars (i₁ A B).hom).obj N ≅
        (ModuleCat.extendScalars (i₂ A B).hom).obj N),
      Cocycle N φ →
      ∃ (M : ModuleCat.{u} A) (e : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N),
        (ModuleCat.extendScalars (i₁ A B).hom).map e.hom ≫ φ.hom =
          (canonical A B M).hom ≫ (ModuleCat.extendScalars (i₂ A B).hom).map e.hom ∧
        Function.Injective (fun m : M => e.hom.hom ((1 : B) ⊗ₜ[A, algebraMap A B] m)) ∧
        Set.range (fun m : M => e.hom.hom ((1 : B) ⊗ₜ[A, algebraMap A B] m)) =
          {n : N | φ.hom.hom ((1 : B ⊗[A] B) ⊗ₜ[B, (i₁ A B).hom] n) =
            (1 : B ⊗[A] B) ⊗ₜ[B, (i₂ A B).hom] n}) ∧
    ∀ (M M' : ModuleCat.{u} A)
      (g : (ModuleCat.extendScalars (algebraMap A B)).obj M ⟶
        (ModuleCat.extendScalars (algebraMap A B)).obj M'),
      ((ModuleCat.extendScalars (i₁ A B).hom).map g ≫ (canonical A B M').hom =
          (canonical A B M).hom ≫ (ModuleCat.extendScalars (i₂ A B).hom).map g ↔
        ∃! h : M ⟶ M', (ModuleCat.extendScalars (algebraMap A B)).map h = g)

end WantedExt.AlgebraicGeometry.FlatDescent

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexComparisonHomotopy
public import MathlibExtTest.CategoryTheory.Functor.Derived.NonflatGradedResolutionHomReaders

/-!
# Nonflat graded products and an actual nonidentity comparison

The published unbounded zero-differential complex of ZMod 3 has concrete
classes in every integer degree. The constant negative identity representatives
are distinct nonzero classes, and their actual graded products are the constant
identity representatives. In opposite degrees these give the native unit class.

The negative identity is an explicitly constructed cochain isomorphism. A
one-endpoint reader through it changes the original class, while the two-endpoint
reader retains the original product. This comparison is not homotopic to the
identity. The original right-derived readers retain the same nonzero products.

The coefficient is the already proved nonflat integer module ZMod 3. No
replacement, K-injectivity or cohomology-isomorphism outcome is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

universe uA vA uC vC uD vD

namespace MathlibExtTest.NonflatGradedClassProducts

abbrev Q := NonflatGradedResolutionHomReaders.Q
abbrev S := NonflatGradedResolutionHomReaders.scalarComplex

/-- **The actual negative scalar class in every integer degree.**

**Hypotheses.** The complex `S` has the actual integer module `ZMod 3`
in every degree and zero differential. For any integer `n`, this is the
published native scalar class of the actual map `-𝟙 Q`. Its representative
has the same negative identity component in every permitted pair of degrees.

Source: derived here. -/
def negativeClass (n : ℤ) : CohomologyClass S S n :=
  NonflatGradedResolutionHomReaders.scalarClass (-𝟙 Q) n

/-- **The actual negative scalar class is nonzero in every integer degree.**

**Hypotheses.** Let `n` be any integer. The constant negative identity
representative on the actual unbounded nonflat complex has nonzero native class.
Its original component sends `1` to `-1`, which is nonzero in `ZMod 3`.

Source: derived here. -/
theorem negativeClass_ne_zero (n : ℤ) : negativeClass n ≠ 0 := by
  intro h
  have hf := (NonflatGradedResolutionHomReaders.scalarClass_eq_zero_iff (-𝟙 Q) n).mp h
  have h1 : (-1 : ZMod 3) = 0 := by
    simpa using congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) hf
  exact (by decide : (-1 : ZMod 3) ≠ 0) h1

/-- **The negative and constant identity representatives have different actual classes.**

**Hypotheses.** Let `n` be any integer. On the actual unbounded `ZMod 3`
complex, the negative scalar class differs from the constant identity-map
class in that same degree. Their original components at `1` are `-1` and `1`.

Source: derived here. -/
theorem negativeClass_ne_identityClass (n : ℤ) :
    negativeClass n ≠ NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) n := by
  intro h
  have hf := NonflatGradedResolutionHomReaders.scalarClass_injective n h
  have h1 : (-1 : ZMod 3) = 1 := by
    simpa using congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) hf
  exact (by decide : (-1 : ZMod 3) ≠ 1) h1

/-- **Actual negative scalar representatives multiply to the constant identity representative.**

**Hypotheses.** Let `n,m,t` be integers with `n+m=t`. On the actual
unbounded nonflat scalar complex, the constructed native graded product of
the negative classes in degrees `n,m` is the constant identity-map class
in degree `t`. The original maps compose as `(-𝟙 Q)≫(-𝟙 Q)=𝟙 Q`.

Source: derived here. -/
theorem negativeClass_gradedProduct (n m t : ℤ) (hnt : n + m = t) :
    CohomologyClass.gradedProduct hnt (negativeClass n) (negativeClass m) =
      NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) t := by
  dsimp [negativeClass, NonflatGradedResolutionHomReaders.scalarClass]
  rw [CohomologyClass.gradedProduct_mk_mk,
    NonflatGradedResolutionHomReaders.scalarCocycle_comp]
  simp

/-- **Every actual product of two negative classes is nonzero.**

**Hypotheses.** Let `n,m,t` satisfy the original integer equation `n+m=t`.
The graded product of the two actual negative classes on the unbounded
nonflat scalar complex is nonzero, since it is the original nonzero constant
identity-map class in degree `t`.

Source: derived here. -/
theorem negativeClass_gradedProduct_ne_zero (n m t : ℤ) (hnt : n + m = t) :
    CohomologyClass.gradedProduct hnt (negativeClass n) (negativeClass m) ≠ 0 := by
  rw [negativeClass_gradedProduct]
  exact NonflatGradedResolutionHomReaders.scalarIdentity_ne_zero t

private theorem scalarIdentity_zero_native :
    NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) 0 =
      CohomologyClass.mk (Cocycle.ofHom (𝟙 S)) := by
  change CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (𝟙 Q) 0) =
    CohomologyClass.mk (Cocycle.ofHom (𝟙 S))
  apply congrArg CohomologyClass.mk
  apply Cocycle.ext
  apply Cochain.ext₀
  intro p
  simp [NonflatGradedResolutionHomReaders.scalarCocycle,
    NonflatGradedResolutionHomReaders.scalarCochain, Cochain.ofHom_v]

/-- **Opposite-degree negative classes are actual two-sided graded inverses.**

**Hypotheses.** Use the actual unbounded complex of the nonflat module `ZMod 3`.
The nonzero negative classes in degrees `1` and `-1` have native graded
products equal to the original degree-zero identity class in both orders.
Every degree equation and cocycle representative is the actual constructed one.

Source: derived here. -/
theorem oppositeDegree_negative_controls :
    negativeClass (1 : ℤ) ≠ 0 ∧ negativeClass (-1 : ℤ) ≠ 0 ∧
      CohomologyClass.gradedProduct (show (1 : ℤ) + (-1) = 0 by decide)
        (negativeClass 1) (negativeClass (-1)) = CohomologyClass.mk (Cocycle.ofHom (𝟙 S)) ∧
      CohomologyClass.gradedProduct (show (-1 : ℤ) + 1 = 0 by decide)
        (negativeClass (-1)) (negativeClass 1) = CohomologyClass.mk (Cocycle.ofHom (𝟙 S)) := by
  refine ⟨negativeClass_ne_zero 1, negativeClass_ne_zero (-1), ?_, ?_⟩
  · rw [negativeClass_gradedProduct, scalarIdentity_zero_native]
  · rw [negativeClass_gradedProduct, scalarIdentity_zero_native]

/-- **The actual negative identity is a constructed cochain comparison isomorphism.**

**Hypotheses.** The complex `S` is the actual unbounded zero-differential
complex of `ZMod 3`. Its forward and inverse comparison maps are both
`-𝟙 S`. Their two compositions are the identity by native preadditive
composition, with no isomorphism outcome supplied as a hypothesis.

Source: derived here. -/
def signComparison : S ≅ S where
  hom := -𝟙 S
  inv := -𝟙 S
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- **The actual source-only comparison reader changes the constant identity class.**

**Hypotheses.** Let `n` be any integer. On the actual unbounded nonflat
scalar complex, use `signComparison` at the source and the identity at
the target. The already constructed reader sends the constant identity-map
class in degree `n` to the actual negative scalar class in that same degree.

Source: derived here. -/
theorem signComparison_source_identityClass (n : ℤ) :
    CohomologyClass.transport signComparison (Iso.refl S) n
        (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) n) = negativeClass n := by
  change CohomologyClass.transport signComparison (Iso.refl S) n
      (CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (𝟙 Q) n)) =
    CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (-𝟙 Q) n)
  rw [CohomologyClass.transport_mk]
  apply congrArg CohomologyClass.mk
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  simp [Cocycle.coe_transport, Cochain.transport_v, signComparison,
    NonflatGradedResolutionHomReaders.scalarCocycle,
    NonflatGradedResolutionHomReaders.scalarCochain,
    NonflatGradedResolutionHomReaders.scalarComplex, negativeClass]

/-- **The actual target-only comparison reader has the same negative scalar value.**

**Hypotheses.** Let `n` be any integer. On the actual unbounded nonflat
scalar complex, use the identity comparison at the source and `signComparison`
at the target. The actual reader sends the constant identity-map class to
the actual negative scalar class, with its original target component map.

Source: derived here. -/
theorem signComparison_target_identityClass (n : ℤ) :
    CohomologyClass.transport (Iso.refl S) signComparison n
        (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) n) = negativeClass n := by
  change CohomologyClass.transport (Iso.refl S) signComparison n
      (CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (𝟙 Q) n)) =
    CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (-𝟙 Q) n)
  rw [CohomologyClass.transport_mk]
  apply congrArg CohomologyClass.mk
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  simp [Cocycle.coe_transport, Cochain.transport_v, signComparison,
    NonflatGradedResolutionHomReaders.scalarCocycle,
    NonflatGradedResolutionHomReaders.scalarCochain,
    NonflatGradedResolutionHomReaders.scalarComplex, negativeClass]

/-- **The actual two-endpoint comparison reader preserves the constant identity class.**

**Hypotheses.** Let `n` be any integer. On the actual unbounded nonflat
scalar complex, both endpoint comparisons are `signComparison`. The two
actual negative identity maps cancel in each component, so the existing reader
retains the constant identity-map class in degree `n`.

Source: derived here. -/
theorem signComparison_both_identityClass (n : ℤ) :
    CohomologyClass.transport signComparison signComparison n
        (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) n) =
      NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) n := by
  change CohomologyClass.transport signComparison signComparison n
      (CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (𝟙 Q) n)) =
    CohomologyClass.mk (NonflatGradedResolutionHomReaders.scalarCocycle (𝟙 Q) n)
  rw [CohomologyClass.transport_mk]
  apply congrArg CohomologyClass.mk
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  simp [Cocycle.coe_transport, Cochain.transport_v, signComparison,
    NonflatGradedResolutionHomReaders.scalarCocycle,
    NonflatGradedResolutionHomReaders.scalarCochain,
    NonflatGradedResolutionHomReaders.scalarComplex]

/-- **The actual changed endpoint readers preserve their original graded product.**

**Hypotheses.** Let `n,m,t` satisfy `n+m=t`. Use the actual source-only
negative comparison on the first factor and actual target-only negative
comparison on the second factor, with the common middle comparison the identity.
The product is the two-endpoint reader of the constant identity-map class
in degree `t`, and all three actual comparison maps are retained.

Source: derived here. -/
theorem signComparison_reader_product (n m t : ℤ) (hnt : n + m = t) :
    CohomologyClass.gradedProduct hnt
        (CohomologyClass.transport signComparison (Iso.refl S) n
          (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) n))
        (CohomologyClass.transport (Iso.refl S) signComparison m
          (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) m)) =
      CohomologyClass.transport signComparison signComparison t
        (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) t) := by
  rw [signComparison_source_identityClass, signComparison_target_identityClass,
    signComparison_both_identityClass, negativeClass_gradedProduct]

/-- **The actual nonidentity comparison is not homotopic to the identity.**

**Hypotheses.** Use the actual unbounded nonflat scalar complex and its
constructed negative identity comparison. There is no cochain homotopy
from its original forward map to the identity. Such a homotopy would identify
the already proved distinct negative and identity classes under the actual source reader.

Source: derived here. -/
theorem signComparison_not_homotopic_identity :
    ¬ Nonempty (Homotopy signComparison.hom (𝟙 S)) := by
  rintro ⟨h⟩
  have he := CohomologyClass.transport_eq_of_comparison_homotopies
    signComparison (Iso.refl S) (Iso.refl S) (Iso.refl S) h (Homotopy.refl (𝟙 S))
    (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) 0)
  rw [signComparison_source_identityClass, CohomologyClass.transport_refl] at he
  exact negativeClass_ne_identityClass 0 he

section OriginalReaders

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  [(NonflatGradedResolutionHomReaders.coefficient C).HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂]
  (h : Φ.Derives (NonflatGradedResolutionHomReaders.coefficient C))

/-- **The actual original right-derived readers retain the nonflat graded product.**

**Hypotheses.** Supply the native right-derived data for the published
actual constant coefficient `scalarComplex`, and an actual weak replacement
`u : K ⟶ Φ(X)`. Let `n,m,t` satisfy `n+m=t`. The native graded product
of the original-reader negative scalar classes is the original-reader constant
identity-map class in degree `t`. The original computation isomorphism is
earned by right derivability; it is not an input comparison outcome.

Source: derived here. -/
theorem originalReader_negative_product (X : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) (n m t : ℤ) (hnt : n + m = t) :
    CohomologyClass.gradedProduct hnt
        (NonflatGradedResolutionHomReaders.modelScalarClass Φ L h X u hu (-𝟙 Q) n)
        (NonflatGradedResolutionHomReaders.modelScalarClass Φ L h X u hu (-𝟙 Q) m) =
      NonflatGradedResolutionHomReaders.modelScalarClass Φ L h X u hu (𝟙 Q) t := by
  let du := CategoryTheory.Functor.totalRightDerivedResolutionComparison
    (NonflatGradedResolutionHomReaders.coefficient C) L W₂ u hu
  letI : IsIso du :=
    CategoryTheory.Functor.isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ (NonflatGradedResolutionHomReaders.coefficient C) L h X u hu
  change CohomologyClass.gradedProduct hnt
      (CohomologyClass.transport (asIso du) (asIso du) n (negativeClass n))
      (CohomologyClass.transport (asIso du) (asIso du) m (negativeClass m)) =
    CohomologyClass.transport (asIso du) (asIso du) t
      (NonflatGradedResolutionHomReaders.scalarClass (𝟙 Q) t)
  rw [← CohomologyClass.transport_gradedProduct, negativeClass_gradedProduct]

/-- **The actual original-reader graded product is nonzero.**

**Hypotheses.** Use the supplied native right-derived data, actual weak
replacement `u`, and the original equation `n+m=t`. The actual product
of the two original-reader negative scalar classes is nonzero, because its
computed value is the original-reader nonzero identity-map class in degree `t`.
The actual nonflat coefficient and unbounded complex remain unchanged.

Source: derived here. -/
theorem originalReader_negative_product_ne_zero (X : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) (n m t : ℤ) (hnt : n + m = t) :
    CohomologyClass.gradedProduct hnt
        (NonflatGradedResolutionHomReaders.modelScalarClass Φ L h X u hu (-𝟙 Q) n)
        (NonflatGradedResolutionHomReaders.modelScalarClass Φ L h X u hu (-𝟙 Q) m) ≠ 0 := by
  rw [originalReader_negative_product Φ L h X u hu n m t hnt]
  exact NonflatGradedResolutionHomReaders.modelScalarIdentity_ne_zero Φ L h X u hu t

end OriginalReaders

end MathlibExtTest.NonflatGradedClassProducts

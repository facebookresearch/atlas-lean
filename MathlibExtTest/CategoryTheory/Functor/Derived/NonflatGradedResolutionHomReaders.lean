/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomComplexReaders
public import MathlibExt.Algebra.Homology.HomComplexDiagramTransport
public import MathlibExtTest.CategoryTheory.Abelian.Injective.NonflatZModThreeReaders

/-!
# Nonflat nonzero graded representatives of actual resolution readers

The actual complex has the integer module ZMod 3 in every integer degree and
zero differential. Its native Hom complex therefore has zero differential.
Constant scalar representatives give concrete distinct nonzero classes in
positive, zero and negative degrees, with their actual graded products.

The original right-derived comparisons of a constant coefficient functor retain
these classes for every supplied adapted replacement and right-derivability
datum. The coefficient module is nonflat and the constant functor is nonadditive
on every nonempty preadditive source. No comparison outcome is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

universe uA vA uC vC uD vD uJ vJ

namespace MathlibExtTest.NonflatGradedResolutionHomReaders

abbrev H := ModuleCat.{0} ℤ
abbrev Q : H := NonflatZModThreeReaders.Q

/-- **The actual nonflat complex has a nonzero term in every integer degree.**

**Hypotheses.** The coefficient category is the integer module category.
The object in each integer degree is the actual module `ZMod 3`, and every
differential is zero. This is an explicit unbounded cochain complex.

Source: derived here. -/
def scalarComplex : CochainComplex H ℤ where
  X _ := Q
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- **The module used in every actual term is nonflat.**

**Hypotheses.** The ring is `ℤ` and the coefficient module is `ZMod 3`.
The same concrete nonflat module occurs in every term of `scalarComplex`.

Source: derived here. -/
theorem scalar_module_not_flat : ¬ Module.Flat ℤ (ZMod 3) :=
  NonflatZModThreeReaders.coefficient_not_flat

/-- **Every degree has the actual constant scalar representative.**

**Hypotheses.** Let `f : Q ⟶ Q` be an actual integer-linear map and `n`
an arbitrary integer. The degree `n` native cochain has component `f` for
every pair of degrees `p,q` with `p+n=q`; all source and target terms are `Q`.

Source: derived here. -/
def scalarCochain (f : Q ⟶ Q) (n : ℤ) : Cochain scalarComplex scalarComplex n :=
  Cochain.mk (fun _ _ _ => f)

/-- **The actual Hom-complex differential vanishes in every degree.**

**Hypotheses.** Let `z` be any degree `n` native cochain of the explicit
zero-differential complex `scalarComplex`, and let `m` be any integer.
Its native differential `δ n m z` is zero; both actual complex differentials
in the native formula vanish.

Source: derived here. -/
theorem scalarComplex_δ_zero {n : ℤ} (z : Cochain scalarComplex scalarComplex n) (m : ℤ) :
    δ n m z = 0 := by
  have hd : diff scalarComplex = 0 := rfl
  simp [δ, hd]

/-- **The scalar representative is an actual cocycle in every integer degree.**

**Hypotheses.** Let `f : Q ⟶ Q` be an actual scalar map and `n` an integer.
The constant degree `n` cochain is a cocycle by the proved vanishing of the
actual Hom-complex differential, with no cohomology-class assumption.

Source: derived here. -/
def scalarCocycle (f : Q ⟶ Q) (n : ℤ) : Cocycle scalarComplex scalarComplex n :=
  Cocycle.mk (scalarCochain f n) (n + 1) rfl (scalarComplex_δ_zero _ _)

/-- **The actual scalar class uses the native cohomology quotient.**

**Hypotheses.** Let `f : Q ⟶ Q` be an actual map and `n` an integer degree.
The class is the native quotient class of the constructed scalar cocycle.
Neither a comparison isomorphism nor nonvanishing is assumed in its definition.

Source: derived here. -/
def scalarClass (f : Q ⟶ Q) (n : ℤ) : CohomologyClass scalarComplex scalarComplex n :=
  CohomologyClass.mk (scalarCocycle f n)

/-- **A scalar class vanishes exactly when its original map vanishes.**

**Hypotheses.** Let `f : Q ⟶ Q` be an actual map and `n` any integer.
Its constructed native class is zero exactly when `f=0`. Every actual
Hom-complex boundary is zero, so the original component is recovered.

Source: derived here. -/
theorem scalarClass_eq_zero_iff (f : Q ⟶ Q) (n : ℤ) : scalarClass f n = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hz := (CohomologyClass.mk_eq_zero_iff (scalarCocycle f n)).mp hf
    obtain ⟨m, hm, z, hz⟩ := hz
    have hc : scalarCochain f n = 0 := by
      change δ m n z = scalarCochain f n at hz
      rw [scalarComplex_δ_zero] at hz
      exact hz.symm
    have h := Cochain.congr_v hc 0 n (zero_add n)
    simpa only [scalarCochain, Cochain.mk_v, Cochain.zero_v] using h
  · intro hf
    subst f
    have hz : scalarCocycle (0 : Q ⟶ Q) n = 0 := by
      apply Cocycle.ext
      rfl
    simp only [scalarClass, hz, CohomologyClass.mk_zero]

/-- **Different original scalar maps give different actual classes in every degree.**

**Hypotheses.** Fix any integer degree `n` and actual scalar maps in the
integer module category. Equality of the constructed native classes implies
equality of the original maps, since every actual boundary is zero.

Source: derived here. -/
theorem scalarClass_injective (n : ℤ) : Function.Injective (fun f : Q ⟶ Q => scalarClass f n) := by
  intro f g h
  have hz := (CohomologyClass.mk_eq_mk_iff (scalarCocycle f n) (scalarCocycle g n)).mp h
  obtain ⟨m, hm, z, hz⟩ := hz
  have hc : scalarCochain f n - scalarCochain g n = 0 := by
    change δ m n z = scalarCochain f n - scalarCochain g n at hz
    rw [scalarComplex_δ_zero] at hz
    exact hz.symm
  have h' := Cochain.congr_v hc 0 n (zero_add n)
  have hfg : f - g = 0 := by
    simpa only [Cochain.sub_v, scalarCochain, Cochain.mk_v, Cochain.zero_v] using h'
  exact sub_eq_zero.mp hfg

/-- **The identity class is nonzero in every integer degree.**

**Hypotheses.** Let `n` be any integer. The constructed degree `n` class
of the identity of the actual module `ZMod 3` is nonzero. Its original
component sends the concrete element `1` to `1`, which is nonzero modulo three.

Source: derived here. -/
theorem scalarIdentity_ne_zero (n : ℤ) : scalarClass (𝟙 Q) n ≠ 0 := by
  intro h
  have hf := (scalarClass_eq_zero_iff (𝟙 Q) n).mp h
  have hv : (1 : ZMod 3) = 0 := by
    simpa using congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) hf
  exact (by decide : (1 : ZMod 3) ≠ 0) hv

/-- **The doubling class is nonzero in every integer degree.**

**Hypotheses.** Let `n` be any integer. The constructed degree `n` class
of the actual doubling map of `ZMod 3` is nonzero. Its component sends
the original element `1` to the nonzero element `2`.

Source: derived here. -/
theorem scalarDouble_ne_zero (n : ℤ) : scalarClass NonflatZModThreeReaders.twice n ≠ 0 := by
  intro h
  have hf := (scalarClass_eq_zero_iff NonflatZModThreeReaders.twice n).mp h
  have hv : (2 : ZMod 3) = 0 := by
    simpa [NonflatZModThreeReaders.twice_one] using
      congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) hf
  exact (by decide : (2 : ZMod 3) ≠ 0) hv

/-- **The doubling and identity classes remain different in every degree.**

**Hypotheses.** Let `n` be any integer. The actual scalar classes of
doubling and identity on `ZMod 3` differ. Equality would identify their
original maps and hence the distinct elements `2` and `1` modulo three.

Source: derived here. -/
theorem scalarDouble_ne_identity (n : ℤ) :
    scalarClass NonflatZModThreeReaders.twice n ≠ scalarClass (𝟙 Q) n := by
  intro h
  have hf := scalarClass_injective n h
  have hv : (2 : ZMod 3) = 1 := by
    simpa [NonflatZModThreeReaders.twice_one] using
      congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) hf
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

/-- **The actual scalar representatives retain graded composition.**

**Hypotheses.** Let `f,g : Q ⟶ Q` be actual scalar maps, let `n,m,t` be
integers with `n+m=t`. The native product of the degree `n` and degree `m`
constant representatives is the degree `t` representative of `f≫g`.

Source: derived here. -/
theorem scalarCochain_comp (f g : Q ⟶ Q) (n m t : ℤ) (hnm : n + m = t) :
    (scalarCochain f n).comp (scalarCochain g m) hnm = scalarCochain (f ≫ g) t := by
  apply Cochain.ext
  intro p q hpq
  have hq : (p + n) + m = q := by simpa [← hnm, add_assoc] using hpq
  rw [Cochain.comp_v (scalarCochain f n) (scalarCochain g m) hnm p (p + n) q rfl hq]
  rfl

/-- **The actual scalar cocycles retain their original graded product.**

**Hypotheses.** Let `f,g : Q ⟶ Q` be actual maps and let `n+m=t` be
the original integer degree equation. The native product of the constructed
scalar cocycles is the constructed scalar cocycle of the original composite.

Source: derived here. -/
theorem scalarCocycle_comp (f g : Q ⟶ Q) (n m t : ℤ) (hnm : n + m = t) :
    (scalarCocycle f n).comp (scalarCocycle g m) hnm = scalarCocycle (f ≫ g) t := by
  apply Cocycle.ext
  change (scalarCochain f n).comp (scalarCochain g m) hnm = scalarCochain (f ≫ g) t
  exact scalarCochain_comp f g n m t hnm

/-- **The constant complex coefficient is an actual arbitrary-shape functor.**

**Hypotheses.** Let `C` be any category with independent worlds.
The coefficient functor has the actual object `scalarComplex` at every
source object and sends every morphism to its identity. It has no assumed
additive, flat or exact structure.

Source: derived here. -/
def coefficient (C : Type uC) [Category.{vC} C] : C ⥤ CochainComplex H ℤ :=
  (Functor.const C).obj scalarComplex

/-- **The actual constant coefficient is nonadditive on a nonempty preadditive source.**

**Hypotheses.** Let `C` be preadditive with independent worlds and supply
an actual object `X : C`. The constant coefficient sends the zero endomorphism
of `X` to the identity of the explicit nonzero complex, contradicting additivity.

Source: derived here. -/
theorem coefficient_not_additive {C : Type uC} [Category.{vC} C] [Preadditive C] (X : C) :
    ¬ (coefficient C).Additive := by
  intro h
  letI := h
  have hz : (coefficient C).map (0 : X ⟶ X) = 0 := (coefficient C).map_zero
  have hv := congrArg (fun f : scalarComplex ⟶ scalarComplex => (f.f 0).hom (1 : ZMod 3)) hz
  have h10 : (1 : ZMod 3) = 0 := by simpa [coefficient, scalarComplex] using hv
  exact (by decide : (1 : ZMod 3) ≠ 0) h10

section OriginalComparisons

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  [(coefficient C).HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives (coefficient C))

/-- **The original comparison reads the actual scalar class in every degree.**

**Hypotheses.** Supply independent-world right-derivability and localization
data for the actual constant coefficient, including its native derived functor
and `h : Φ.Derives coefficient`. Supply an actual weak replacement
`u : K ⟶ Φ(X)`, an original scalar map `f : Q ⟶ Q` and an integer degree `n`.
The result uses the already earned original computation map on the actual
native scalar class; no model isomorphism is supplied as input.

Source: derived here. -/
def modelScalarClass (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (f : Q ⟶ Q) (n : ℤ) :
    CohomologyClass (((coefficient C).totalRightDerived L W₂).obj (L.obj K))
      (((coefficient C).totalRightDerived L W₂).obj (L.obj K)) n :=
  CategoryTheory.Functor.totalRightDerivedResolutionHomComplexClassReader
    Φ (coefficient C) L h X X u hu u hu n (scalarClass f n)

/-- **The actual original-reader identity class is nonzero in every degree.**

**Hypotheses.** Use the supplied native right-derived data for the actual
constant coefficient and an actual weak replacement `u`. The reader of the
identity scalar class is nonzero for every integer degree, including positive
and negative degrees. The original comparison isomorphism is earned by the
public right-derivability theorem and preserves this concrete nonzero class.

Source: derived here. -/
theorem modelScalarIdentity_ne_zero (X : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) (n : ℤ) :
    modelScalarClass Φ L h X u hu (𝟙 Q) n ≠ 0 := by
  exact (CategoryTheory.Functor.totalRightDerivedResolutionHomComplexClassReader_ne_zero_iff
    Φ (coefficient C) L h X X u hu u hu (scalarClass (𝟙 Q) n)).mpr (scalarIdentity_ne_zero n)

/-- **The actual original-reader doubling class is nonzero in every degree.**

**Hypotheses.** Use the supplied native right-derived data and an actual
weak replacement `u`. The original-reader class of doubling on `ZMod 3`
is nonzero in every integer degree, retaining its original nonflat scalar map.

Source: derived here. -/
theorem modelScalarDouble_ne_zero (X : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) (n : ℤ) :
    modelScalarClass Φ L h X u hu NonflatZModThreeReaders.twice n ≠ 0 := by
  exact (CategoryTheory.Functor.totalRightDerivedResolutionHomComplexClassReader_ne_zero_iff
    Φ (coefficient C) L h X X u hu u hu (scalarClass NonflatZModThreeReaders.twice n)).mpr
      (scalarDouble_ne_zero n)

/-- **The original-reader doubling and identity classes remain distinct.**

**Hypotheses.** Use the supplied native right-derived data and an actual
weak replacement `u`, in any integer degree `n`. The original-reader scalar
classes of doubling and identity remain distinct by the actual reverse reader.

Source: derived here. -/
theorem modelScalarDouble_ne_identity (X : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) (n : ℤ) :
    modelScalarClass Φ L h X u hu NonflatZModThreeReaders.twice n ≠
      modelScalarClass Φ L h X u hu (𝟙 Q) n := by
  intro he
  have hc := CategoryTheory.Functor.totalRightDerivedResolutionHomComplexClassReader_injective
    Φ (coefficient C) L h X X u hu u hu n he
  exact scalarDouble_ne_identity n hc

end OriginalComparisons

/-- **The actual scalar family is natural on every independent indexing category.**

**Hypotheses.** Let `J` be any category with independent worlds. Let `f`
be an actual endomorphism of `ZMod 3` and `n` any integer degree. On the
constant diagram of the explicit scalar complex, the same scalar cochain
at every index is natural for every original index arrow.

Source: derived here. -/
theorem scalarCochain_natural {J : Type uJ} [Category.{vJ} J] (f : Q ⟶ Q) (n : ℤ) :
    Cochain.IsNatural (F := (Functor.const J).obj scalarComplex)
      (G := (Functor.const J).obj scalarComplex) (fun _ => scalarCochain f n) := by
  intro j k g
  change (Cochain.ofHom (𝟙 scalarComplex)).comp (scalarCochain f n) (zero_add n) =
    (scalarCochain f n).comp (Cochain.ofHom (𝟙 scalarComplex)) (add_zero n)
  rw [Cochain.id_comp, Cochain.comp_id]

end MathlibExtTest.NonflatGradedResolutionHomReaders

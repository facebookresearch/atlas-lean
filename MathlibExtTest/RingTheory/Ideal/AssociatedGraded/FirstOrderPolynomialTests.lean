/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Codex
module

public import MathlibExt.RingTheory.Ideal.AssociatedGraded.ModuleFirstOrder
public import MathlibExt.RingTheory.Ideal.AssociatedGraded.Standard
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Tactic.NormNum

/-!
# First-order multiplication for the polynomial ideal `(X)`

Let `R = ℤ[X]`, `I = (X)`, and take the flat regular module `R`.
The first-order multiplication equivalence sends `[1] ⊗ [X]` to `[X]`
and `[2] ⊗ [X]` to `[2X]` in `I/I²`. Both classes are nonzero, as
their coefficient of `X` is respectively one and two; elements of `(X²)`
have zero coefficient of `X`.

The inverse recovers the unit tensor, multiplication by `X` linearizes to
that tensor, and the next-order element `X²` has zero first-order class.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct Pointwise

namespace FirstOrderPolynomialTests

abbrev R := Polynomial ℤ
abbrev X : R := Polynomial.X
abbrev I : Ideal R := Ideal.span {X}
abbrev IM : Submodule R R := I • ⊤
abbrev Reduced := R ⧸ IM
abbrev Source := Reduced ⊗[R ⧸ I] I.Cotangent

abbrev iX : I := ⟨X, Ideal.mem_span_singleton_self X⟩

abbrev xElement : IM :=
  ⟨X, by
    simpa only [smul_eq_mul, mul_one] using
      (Submodule.smul_mem_smul iX.property
        (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R)))⟩

abbrev twoXElement : IM := (2 : R) • xElement
abbrev xClass : I.FirstOrderModuleLayer R := Submodule.Quotient.mk xElement
abbrev twoXClass : I.FirstOrderModuleLayer R := Submodule.Quotient.mk twoXElement
abbrev squareClass : I.FirstOrderModuleLayer R := Submodule.Quotient.mk (X • xElement)

abbrev sourceOne : Source :=
  Submodule.Quotient.mk (1 : R) ⊗ₜ[R ⧸ I] I.toCotangent iX

abbrev sourceTwo : Source :=
  Submodule.Quotient.mk (2 : R) ⊗ₜ[R ⧸ I] I.toCotangent iX

abbrev sourceX : Source :=
  Submodule.Quotient.mk X ⊗ₜ[R ⧸ I] I.toCotangent iX

abbrev E : Source ≃ₗ[R ⧸ I] I.FirstOrderModuleLayer R := I.firstOrderMulEquiv R
abbrev multiplyX : R →ₗ[R] R := X • LinearMap.id

private lemma equivalence_value (t : Source) : E t = I.firstOrderMul R t :=
  (congrFun (LinearEquiv.coe_toLinearMap E) t).symm.trans
    (LinearMap.congr_fun (Ideal.firstOrderMulEquiv_toLinearMap I R) t)

private lemma one_value : E sourceOne = xClass := by
  calc
    _ = I.firstOrderMul R sourceOne := equivalence_value sourceOne
    _ = Submodule.Quotient.mk
        (⟨iX.val • (1 : R), Submodule.smul_mem_smul iX.property Submodule.mem_top⟩ : IM) :=
      Ideal.firstOrderMul_mk_tmul_toCotangent I R (1 : R) iX
    _ = xClass :=
      congrArg (fun z : IM => (Submodule.Quotient.mk z : I.FirstOrderModuleLayer R))
        (Subtype.ext (by simp only [iX, smul_eq_mul, mul_one]))

private lemma two_value : E sourceTwo = twoXClass := by
  calc
    _ = I.firstOrderMul R sourceTwo := equivalence_value sourceTwo
    _ = Submodule.Quotient.mk
        (⟨iX.val • (2 : R), Submodule.smul_mem_smul iX.property Submodule.mem_top⟩ : IM) :=
      Ideal.firstOrderMul_mk_tmul_toCotangent I R (2 : R) iX
    _ = twoXClass :=
      congrArg (fun z : IM => (Submodule.Quotient.mk z : I.FirstOrderModuleLayer R))
        (Subtype.ext (by
          change X * (2 : R) = (2 : R) * X
          exact mul_comm _ _))

private lemma coeff_one_of_mem_square (f : R) (hf : f ∈ I ^ 2) : f.coeff 1 = 0 := by
  have hspan : f ∈ (Ideal.span {X ^ 2} : Ideal R) := by
    simpa only [I, Ideal.span_singleton_pow] using hf
  have hdiv : X ^ 2 ∣ f := Ideal.mem_span_singleton.mp hspan
  exact (Polynomial.X_pow_dvd_iff.mp hdiv) 1 (by decide)

private lemma coeff_one_of_class_zero (z : IM)
    (hz : (Submodule.Quotient.mk z : I.FirstOrderModuleLayer R) = 0) : z.val.coeff 1 = 0 := by
  have hmem : z ∈ I • (⊤ : Submodule R IM) :=
    (Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule R IM))).mp hz
  have hm : (z : R) ∈ I • IM :=
    (Submodule.mem_smul_top_iff (I := I) IM z).mp hmem
  have hs : I • IM = (I ^ 2 : Submodule R R) := by
    change I • (I • (⊤ : Ideal R)) = I ^ 2
    rw [Ideal.smul_eq_mul, Ideal.smul_eq_mul, Ideal.mul_top, pow_two]
  exact coeff_one_of_mem_square z.val (hs ▸ hm)

private lemma x_class_ne_zero : xClass ≠ 0 := by
  intro h
  have hc := coeff_one_of_class_zero xElement h
  have hOne : (1 : ℤ) = 0 := by simpa [xElement, X] using hc
  exact one_ne_zero hOne

private lemma two_x_class_ne_zero : twoXClass ≠ 0 := by
  intro h
  have hc := coeff_one_of_class_zero twoXElement h
  have hTwo : (2 : ℤ) = 0 := by
    simpa [twoXElement, xElement, smul_eq_mul, two_mul, X] using hc
  norm_num at hTwo

lemma range_multiplyX : LinearMap.range multiplyX ≤ IM := by
  rintro z ⟨r, rfl⟩
  change X • r ∈ I • (⊤ : Submodule R R)
  exact Submodule.smul_mem_smul iX.property Submodule.mem_top

/-- First-order multiplication sends `[1] ⊗ [X]` to `[X]` in `I/I²`. -/
example : E sourceOne = xClass := one_value

/-- The coefficient-two tensor is sent to the class of `2X`. -/
example : E sourceTwo = twoXClass := two_value

/-- The generator `X` has nonzero first-order class, detected by coefficient one. -/
example : xClass ≠ 0 := x_class_ne_zero

/-- The coefficient-two first-order class remains nonzero over the integers. -/
example : twoXClass ≠ 0 := two_x_class_ne_zero

/-- The tensor `[1] ⊗ [X]` is nonzero. -/
example : sourceOne ≠ 0 := by
  intro h
  have hx : xClass = 0 := one_value.symm.trans
    ((congrArg E h).trans (map_zero E))
  exact x_class_ne_zero hx

/-- The cotangent class of `X` is nonzero in `I/I²`. -/
example : I.toCotangent iX ≠ 0 := by
  intro h
  have hm : X ∈ I ^ 2 := (Ideal.toCotangent_eq_zero I iX).mp h
  have hc := coeff_one_of_mem_square X hm
  have hOne : (1 : ℤ) = 0 := by simpa [X] using hc
  exact one_ne_zero hOne

/-- The inverse first-order equivalence recovers `[1] ⊗ [X]` from the class of `X`. -/
example : E.symm xClass = sourceOne :=
  (congrArg E.symm one_value).symm.trans (E.symm_apply_apply sourceOne)

/-- The public inverse-layer API recovers the nonzero unit tensor from the class of `X`. -/
example : I.firstOrderLayerEquiv R xClass = sourceOne := by
  apply (I.firstOrderMulEquiv R).injective
  calc
    _ = I.firstOrderMul R (I.firstOrderLayerEquiv R xClass) := equivalence_value _
    _ = xClass := Ideal.firstOrderMul_firstOrderLayerEquiv I R xClass
    _ = E sourceOne := one_value.symm

/-- The tensor-to-product equivalence sends `X ⊗ 1` to the actual element `X` in `IR`. -/
example : I.tensorSMulEquiv R (iX ⊗ₜ[R] (1 : R)) = xElement := by
  rw [Ideal.tensorSMulEquiv_tmul]
  apply Subtype.ext
  simp only [iX, smul_eq_mul, mul_one]

/-- A first coefficient in `(X)` gives zero after first-order multiplication. -/
example : E sourceX = 0 := by
  have hx : (Submodule.Quotient.mk X : Reduced) = 0 :=
    (Submodule.Quotient.mk_eq_zero IM).mpr xElement.property
  have ht : sourceX = 0 := by
    change (Submodule.Quotient.mk X : Reduced) ⊗ₜ[R ⧸ I] I.toCotangent iX = 0
    rw [hx, TensorProduct.zero_tmul]
  exact (congrArg E ht).trans (map_zero E)

/-- The next-order representative `X²` has zero first-order class. -/
example : squareClass = 0 := by
  change (Submodule.Quotient.mk (X • xElement) : I.FirstOrderModuleLayer R) = 0
  exact (Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule R IM))).mpr
    (Submodule.smul_mem_smul iX.property
      (Submodule.mem_top : xElement ∈ (⊤ : Submodule R IM)))

/-- Multiplication by `X` has tensor-valued first-order linearization `[1] ↦ [1] ⊗ [X]`. -/
example : multiplyX.linearizationAtIdeal I range_multiplyX
    (Submodule.Quotient.mk (1 : R)) = sourceOne := by
  apply E.injective
  calc
    _ = I.firstOrderMul R (multiplyX.linearizationAtIdeal I range_multiplyX
        (Submodule.Quotient.mk (1 : R))) := equivalence_value _
    _ = Submodule.Quotient.mk
        (⟨multiplyX 1, range_multiplyX (LinearMap.mem_range_self multiplyX 1)⟩ : IM) :=
      LinearMap.firstOrderMul_linearizationAtIdeal_mk I multiplyX range_multiplyX 1
    _ = xClass :=
      congrArg (fun z : IM => (Submodule.Quotient.mk z : I.FirstOrderModuleLayer R))
        (Subtype.ext (by
          change X * (1 : R) = X
          exact mul_one _))
    _ = _ := one_value.symm


/- The public representative equation is consumed before any comparison is used to
construct a class. The input remains the original independently represented X class. -/

example :
    I.firstOrderModuleLayerEquivGradedPiece R xClass =
      I.initialFormModule R 1
        ⟨X, by simpa only [pow_one] using xElement.property⟩ :=
  Ideal.firstOrderModuleLayerEquivGradedPiece_mk I R xElement

private abbrev I2M : Submodule R R := I ^ 2 • ⊤

private lemma square_mem : X ^ 2 ∈ I ^ 2 := by
  rw [I, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

private abbrev squareElement : I2M :=
  ⟨(X ^ 2) • (1 : R), Submodule.smul_mem_smul square_mem Submodule.mem_top⟩

private abbrev twoSquareElement : I2M := (2 : R) • squareElement
private abbrev cubeElement : I2M := X • squareElement
private abbrev squareLayer : I.AssociatedGradedModulePiece R 2 :=
  I.initialFormModule R 2 squareElement
private abbrev twoSquareLayer : I.AssociatedGradedModulePiece R 2 :=
  I.initialFormModule R 2 twoSquareElement
private abbrev twice : R →ₗ[R] R := (2 : R) • LinearMap.id

private lemma degree_two_value :
    I.associatedGradedModuleMap twice 2 squareLayer = twoSquareLayer := by
  rw [squareLayer, Ideal.initialFormModule_apply,
    Ideal.associatedGradedModuleMap_initialFormModule]
  apply congrArg (I.initialFormModule R 2)
  apply Subtype.ext
  rfl

private lemma coeff_two_of_degree_two_zero (z : I2M)
    (hz : I.initialFormModule R 2 z = 0) : (z : R).coeff 2 = 0 := by
  have hm : (z : R) ∈ I ^ 3 • (⊤ : Submodule R R) :=
    (Ideal.initialFormModule_eq_zero_iff I R 2 z).mp hz
  have hs : I ^ 3 • (⊤ : Submodule R R) = (I ^ 3 : Submodule R R) := by
    change I ^ 3 • (⊤ : Ideal R) = I ^ 3
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hp : (z : R) ∈ (Ideal.span {X ^ 3} : Ideal R) := by
    rw [hs] at hm
    simpa only [I, Ideal.span_singleton_pow] using hm
  have hd : X ^ 3 ∣ (z : R) := Ideal.mem_span_singleton.mp hp
  exact (Polynomial.X_pow_dvd_iff.mp hd) 2 (by decide)

private lemma square_layer_ne_zero : squareLayer ≠ 0 := by
  intro h
  have hc := coeff_two_of_degree_two_zero squareElement h
  have hOne : (1 : ℤ) = 0 := by
    simpa [squareElement, smul_eq_mul, X] using hc
  exact one_ne_zero hOne

private lemma two_square_layer_ne_zero : twoSquareLayer ≠ 0 := by
  intro h
  have hc := coeff_two_of_degree_two_zero twoSquareElement h
  have hTwo : (2 : ℤ) = 0 := by
    simpa [twoSquareElement, squareElement, smul_eq_mul, two_mul, X] using hc
  norm_num at hTwo

/-- The actual degree-two module map doubles the independently represented X² class. -/
example : I.associatedGradedModuleMap twice 2 squareLayer = twoSquareLayer :=
  degree_two_value

/-- Coefficient two detects the nonzero degree-two source and its doubled image. -/
example : squareLayer ≠ 0 ∧ I.associatedGradedModuleMap twice 2 squareLayer ≠ 0 := by
  constructor
  · exact square_layer_ne_zero
  · rw [degree_two_value]
    exact two_square_layer_ne_zero

/-- The X³ representative is in the actual degree-two denominator. -/
example : I.initialFormModule R 2 cubeElement = 0 := by
  change (Submodule.Quotient.mk (X • squareElement) :
    I.AssociatedGradedModulePiece R 2) = 0
  exact (Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule R I2M))).mpr
    (Submodule.smul_mem_smul iX.property
      (Submodule.mem_top : squareElement ∈ (⊤ : Submodule R I2M)))

private abbrev generatorFamily : Fin 1 → R := fun _ => X

private lemma generatorFamily_spans : Ideal.span (Set.range generatorFamily) = I := by
  have hr : Set.range generatorFamily = {X} := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst r
      exact ⟨0, rfl⟩
  rw [hr]

private abbrev P := I.associatedGradedStandardPresentationOfSpan
  generatorFamily generatorFamily_spans

private abbrev gradedX : I.adicGradedPiece 1 :=
  I.adicSymbol 1 ⟨X, by simpa only [pow_one] using iX.property⟩

private lemma gradedX_ne_zero : gradedX ≠ 0 := by
  intro h
  have hm : X ∈ I ^ 2 :=
    (Ideal.adicSymbol_eq_zero_iff I 1
      ⟨X, by simpa only [pow_one] using iX.property⟩).mp h
  have hc := coeff_one_of_mem_square X hm
  have hOne : (1 : ℤ) = 0 := by simpa [X] using hc
  exact one_ne_zero hOne

private lemma presentation_generator_value :
    (P.generator (0 : Fin 1) : I.adicAssociatedGraded) =
      DirectSum.of I.adicGradedPiece 1 gradedX :=
  Ideal.coe_associatedGradedStandardPresentationOfSpan_generator
    I generatorFamily generatorFamily_spans 0

private lemma presentation_generator_ne_zero :
    (P.generator (0 : Fin 1) : I.adicAssociatedGraded) ≠ 0 := by
  rw [presentation_generator_value]
  intro h
  have hz : gradedX = 0 :=
    (DirectSum.of_injective (β := I.adicGradedPiece) (1 : ℕ))
      (h.trans (map_zero (DirectSum.of I.adicGradedPiece 1)).symm)
  exact gradedX_ne_zero hz

private lemma total_one_ne_zero : (1 : I.adicAssociatedGraded) ≠ 0 := by
  intro h
  apply presentation_generator_ne_zero
  calc
    _ = (1 : I.adicAssociatedGraded) * (P.generator (0 : Fin 1) : _) :=
      ((DirectSum.semiring I.adicGradedPiece).one_mul
        (P.generator (0 : Fin 1) : I.adicAssociatedGraded)).symm
    _ = 0 := by rw [h, zero_mul]

/-- The actual standard-presentation evaluation sends its variable to nonzero [X]. -/
example :
    P.polynomialAlgHom (MvPolynomial.X (0 : Fin 1)) =
        (P.generator (0 : Fin 1) : I.adicAssociatedGraded) ∧
      P.polynomialAlgHom (MvPolynomial.X (0 : Fin 1)) ≠ 0 := by
  constructor
  · exact P.polynomialAlgHom_X 0
  · rw [P.polynomialAlgHom_X]
    exact presentation_generator_ne_zero

/-- The same actual polynomial evaluation is unital with a nonzero target unit. -/
example : P.polynomialAlgHom (1 : MvPolynomial (Fin 1) (R ⧸ I)) =
    (1 : I.adicAssociatedGraded) ∧
    P.polynomialAlgHom (1 : MvPolynomial (Fin 1) (R ⧸ I)) ≠ 0 := by
  constructor
  · exact map_one _
  · rw [map_one]
    exact total_one_ne_zero

/-- Surjectivity is earned from this explicit one-generator presentation. -/
example : Function.Surjective P.polynomialAlgHom := P.polynomialAlgHom_surjective

private lemma ideal_finitelyGenerated : I.FG := by
  refine ⟨{X}, ?_⟩
  simpa only [Finset.coe_singleton] using (rfl : Ideal.span ({X} : Set R) = I)

/-- Noetherian coefficients suffice for the actual polynomial-ideal graded presentation. -/
example : IsNoetherianRing I.adicAssociatedGraded := P.isNoetherianRing

/-- The minimal-generator presentation exposes its canonical spanning family. -/
example :
    I.associatedGradedStandardPresentation ideal_finitelyGenerated =
      I.associatedGradedStandardPresentationOfSpan
        (I.associatedGradedSpanFinrankGenerators ideal_finitelyGenerated).1
        (I.associatedGradedSpanFinrankGenerators ideal_finitelyGenerated).2 ∧
      Ideal.span
        (Set.range (I.associatedGradedSpanFinrankGenerators
          ideal_finitelyGenerated).1) = I := by
  exact ⟨I.associatedGradedStandardPresentation_eq ideal_finitelyGenerated,
    I.associatedGradedSpanFinrankGenerators_span ideal_finitelyGenerated⟩

private abbrev minimalPresentation :=
  I.associatedGradedStandardPresentation ideal_finitelyGenerated

/-- The canonical minimal-generator presentation has a variable with nonzero image. -/
example : ∃ i : Fin I.spanFinrank,
    minimalPresentation.polynomialAlgHom (MvPolynomial.X i) ≠ 0 := by
  classical
  let g := (I.associatedGradedSpanFinrankGenerators ideal_finitelyGenerated).1
  have hg : Ideal.span (Set.range g) = I :=
    I.associatedGradedSpanFinrankGenerators_span ideal_finitelyGenerated
  have hP : minimalPresentation = I.associatedGradedStandardPresentationOfSpan g hg :=
    I.associatedGradedStandardPresentation_eq ideal_finitelyGenerated
  by_contra h
  have hzero : ∀ i : Fin I.spanFinrank,
      minimalPresentation.polynomialAlgHom (MvPolynomial.X i) = 0 := by
    simpa only [not_exists, not_not] using h
  have hmem (i : Fin I.spanFinrank) : g i ∈ I ^ 2 := by
    have hgi : g i ∈ I := hg.le (Ideal.subset_span ⟨i, rfl⟩)
    have hz : (minimalPresentation.generator i : I.adicAssociatedGraded) = 0 := by
      simpa only [minimalPresentation.polynomialAlgHom_X] using hzero i
    have hval : (minimalPresentation.generator i : I.adicAssociatedGraded) =
        DirectSum.of I.adicGradedPiece 1
          (I.adicSymbol 1 ⟨g i, by simpa only [pow_one] using hgi⟩) := by
      rw [hP]
      exact I.coe_associatedGradedStandardPresentationOfSpan_generator g hg i
    have hs : I.adicSymbol 1 ⟨g i, by simpa only [pow_one] using hgi⟩ = 0 :=
      (DirectSum.of_injective (β := I.adicGradedPiece) (1 : ℕ))
        ((hval.symm.trans hz).trans
          (map_zero (DirectSum.of I.adicGradedPiece 1)).symm)
    exact (Ideal.adicSymbol_eq_zero_iff I 1 _).mp hs
  have hspan : Ideal.span (Set.range g) ≤ I ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hle : I ≤ I ^ 2 := hg.ge.trans hspan
  have hc := coeff_one_of_mem_square X (hle iX.property)
  have hOne : (1 : ℤ) = 0 := by simpa [X] using hc
  exact one_ne_zero hOne

end FirstOrderPolynomialTests

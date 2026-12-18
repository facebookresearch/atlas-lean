/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AdditivePathCoefficientDetection
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Integer coefficients on an actual unbounded contractible path

Every term of the chosen zero-differential complex is the regular integer module.
The actual coefficient natural transformations are natural multiples of the identity
on the identity reader's cochain functor. Their constructed path transports retain
all integer natural coefficients; in particular, two and three give distinct nonzero maps.

The computation uses original path projections and no injective replacement or
K-injectivity hypothesis on the integer complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

namespace CategoryTheory.Functor

/-- In `C = ModuleCat.{0} ℤ`, let `Z` be the regular module `ModuleCat.of ℤ ℤ`.
This actual integer-indexed complex has `J.X q = Z` for every integer `q`, with every
adjacent differential equal to zero. Thus its defining differential-square condition
is verified directly, and its terms extend in both index directions.

Source: constructed here with the native `CochainComplex.of`. -/
def integerZeroDifferentialComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ : ℤ => ModuleCat.of ℤ ℤ) (fun _ => 0) (by
    intro q
    simp)

private abbrev integerCochainReader :=
  (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)

private def integerCoefficientEvaluation :
    (integerCochainReader ⟶ integerCochainReader) →+ ℤ where
  toFun θ := ((θ.app integerZeroDifferentialComplex).f 0).hom (1 : ℤ)
  map_zero' := rfl
  map_add' := by intro θ ψ; rfl

private theorem integerScalar_component_evaluation (n : ℕ) :
    (((n • 𝟙 integerCochainReader).app integerZeroDifferentialComplex).f 0).hom (1 : ℤ) =
      (n : ℤ) := by
  change integerCoefficientEvaluation (n • 𝟙 integerCochainReader) = (n : ℤ)
  rw [map_nsmul]
  change n • (1 : ℤ) = (n : ℤ)
  simp [nsmul_eq_mul]

private theorem integerScalar_app_injective :
    Function.Injective (fun n : ℕ =>
      (n • 𝟙 integerCochainReader).app integerZeroDifferentialComplex) := by
  intro n m h
  have h₀ := congrArg
    (fun f : integerCochainReader.obj integerZeroDifferentialComplex ⟶
        integerCochainReader.obj integerZeroDifferentialComplex => (f.f 0).hom (1 : ℤ)) h
  rw [integerScalar_component_evaluation n, integerScalar_component_evaluation m] at h₀
  exact congrArg Int.toNat h₀

/-- For `C = ModuleCat.{0} ℤ` and the chosen complex `J` with regular integer module
in every degree and zero differential, every actual term is nonzero:
\(\forall q\in\mathbb Z,\;J^q\not\simeq 0\). More precisely the conclusion is
`¬ IsZero (J.X q)` for each `q`; identity evaluated at `1` distinguishes it from zero.
There is therefore no term-support bound implicit in this client.

Source: derived here from the actual regular integer-module identity. -/
theorem integerZeroDifferentialComplex_term_not_isZero (q : ℤ) :
    ¬ IsZero (integerZeroDifferentialComplex.X q) := by
  intro h
  have hId : (𝟙 (integerZeroDifferentialComplex.X q) :
      integerZeroDifferentialComplex.X q ⟶ integerZeroDifferentialComplex.X q) = 0 :=
    h.eq_of_src _ _
  have hOne := congrArg
    (fun f : integerZeroDifferentialComplex.X q ⟶ integerZeroDifferentialComplex.X q =>
      f.hom (1 : ℤ)) hId
  change (1 : ℤ) = 0 at hOne
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hOne

/-- In `C = ModuleCat.{0} ℤ`, take the identity reader `F = 𝟭 C`, its actual cochain
functor `H`, and the chosen zero-differential unbounded complex `J` of regular integer
modules. For `n : ℕ`, let `θ_n = n • 𝟙 H`. This definition is the actual transported map
\(S_n : P(H(J))\to P(H(J))\) obtained from `θ_n` and the constructed additive path
comparisons, with the original projection retained.

Source: constructed here with `additivePathCoefficientMap`. -/
def integerPathScalarCoefficient (n : ℕ) :
    injectiveModelPath
        (((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)).obj
          integerZeroDifferentialComplex) ⟶
      injectiveModelPath
        (((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)).obj
          integerZeroDifferentialComplex) :=
  additivePathCoefficientMap (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ))
    (n • 𝟙 ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)))
    integerZeroDifferentialComplex

/-- For the regular integer complex `J` in `ModuleCat.{0} ℤ`, identity reader `F`,
actual cochain reader `H`, and original path `P(H(J))`, the transported natural
coefficient has its actual scalar value:
\(S_n=n\,\mathrm{id}_{P(H(J))}:P(H(J))\to P(H(J))\).
The coefficient natural transformation is `n • 𝟙 H`; no scalar comparison is assumed.

Source: derived here from the proved additive coefficient assignment. -/
theorem integerPathScalarCoefficient_value (n : ℕ) :
    integerPathScalarCoefficient n = n • 𝟙
      (injectiveModelPath
        (((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (.up ℤ)).obj
          integerZeroDifferentialComplex)) := by
  exact additivePathCoefficientMap_nsmul_id (𝟭 (ModuleCat.{0} ℤ))
    integerZeroDifferentialComplex n

/-- For the actual zero-differential complex of regular integer modules in every
degree, let `H` be the identity cochain reader and `S_n : P(H(J)) ⟶ P(H(J))` the
constructed scalar transport. The assignment is injective:
\(S_n=S_m\Longrightarrow n=m\). The original projection reflects equality to the
actual coefficient at `J`, whose degree-zero value at `1` is the integer coefficient.

Source: derived here from coefficient-component detection and actual evaluation. -/
theorem integerPathScalarCoefficient_injective :
    Function.Injective integerPathScalarCoefficient := by
  intro n m h
  apply integerScalar_app_injective
  exact additivePathCoefficientMap_app_eq_of_eq
    (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ))
    (n • 𝟙 integerCochainReader) (m • 𝟙 integerCochainReader)
    integerZeroDifferentialComplex h

/-- With `C = ModuleCat.{0} ℤ`, identity reader `H`, the chosen unbounded regular
integer complex `J`, and its original path, the actual scalar transport satisfies
\(S_n=0:P(H(J))\to P(H(J))\;\Longleftrightarrow\;n=0\).

Source: derived here from the actual scalar value and coefficient injectivity. -/
theorem integerPathScalarCoefficient_eq_zero_iff (n : ℕ) :
    integerPathScalarCoefficient n = 0 ↔ n = 0 := by
  have h₀ : integerPathScalarCoefficient 0 = 0 := by
    rw [integerPathScalarCoefficient_value]
    simp
  constructor
  · intro h
    exact integerPathScalarCoefficient_injective (h.trans h₀.symm)
  · rintro rfl
    exact h₀

/-- With `C = ModuleCat.{0} ℤ`, identity reader `H`, the chosen unbounded regular
integer complex `J`, and original path `P(H(J))`, the actual scalar transport satisfies
\(S_n=\mathrm{id}_{P(H(J))}\;\Longleftrightarrow\;n=1\).

Source: derived here from the actual scalar value and coefficient injectivity. -/
theorem integerPathScalarCoefficient_eq_id_iff (n : ℕ) :
    integerPathScalarCoefficient n = 𝟙 _ ↔ n = 1 := by
  have h₁ : integerPathScalarCoefficient 1 = 𝟙 _ := by
    rw [integerPathScalarCoefficient_value]
    simp
  constructor
  · intro h
    exact integerPathScalarCoefficient_injective (h.trans h₁.symm)
  · rintro rfl
    exact h₁

/-- In `ModuleCat.{0} ℤ`, for the actual unbounded zero-differential regular complex
`J`, identity cochain reader `H`, and original path `P(H(J))`, the two constructed maps
have the values `S₂ = 2 • 𝟙` and `S₃ = 3 • 𝟙`. They are both nonzero and distinct:
\(S_2=2\,\mathrm{id},\quad S_3=3\,\mathrm{id},\quad S_2\ne0,\quad S_3\ne0,\quad S_2\ne S_3\)
as endomorphisms of `P(H(J))`. These are actual coefficient transports on the same path.

Source: derived here from integer coefficient injectivity and the proved scalar values. -/
theorem integerPathScalarTwoThree_controls :
    integerPathScalarCoefficient 2 = (2 : ℕ) • 𝟙 _ ∧
      integerPathScalarCoefficient 3 = (3 : ℕ) • 𝟙 _ ∧
      integerPathScalarCoefficient 2 ≠ 0 ∧ integerPathScalarCoefficient 3 ≠ 0 ∧
      integerPathScalarCoefficient 2 ≠ integerPathScalarCoefficient 3 := by
  refine ⟨integerPathScalarCoefficient_value 2, integerPathScalarCoefficient_value 3,
    ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (2 : ℕ) ≠ 0) ((integerPathScalarCoefficient_eq_zero_iff 2).mp h)
  · intro h
    exact (by decide : (3 : ℕ) ≠ 0) ((integerPathScalarCoefficient_eq_zero_iff 3).mp h)
  · intro h
    exact (by decide : (2 : ℕ) ≠ 3) (integerPathScalarCoefficient_injective h)

end CategoryTheory.Functor

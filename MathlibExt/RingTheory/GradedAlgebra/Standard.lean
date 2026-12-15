/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Finite degree-one presentations of graded algebras

Let `S` be a commutative `A`-algebra with an internal grading by `ℕ`. A standard graded
presentation is a family of `r` elements in its degree-one submodule whose `A`-algebra adjoin
is all of `S`. The generators define a surjective `A`-algebra map from `MvPolynomial (Fin r) A`
to `S`, sending each variable to its chosen degree-one element.

Such a presentation makes `S` a finite-type `A`-algebra. If the coefficient ring `A` is
Noetherian, `S` is Noetherian. The number `r` records the supplied generating family; the
structure does not impose minimality.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GradedAlgebra

universe u v

/-- For commutative rings `A` and `S`, with `S` an `A`-algebra and an internal grading
`Sgrade : ℕ → Submodule A S`, a standard graded presentation consists of `r` degree-one
elements whose `A`-algebra adjoin is all of `S`. -/
structure StandardGradedPresentation
    (A : Type u) [CommRing A]
    (S : Type v) [CommRing S] [Algebra A S]
    (Sgrade : ℕ → Submodule A S) [GradedAlgebra Sgrade]
    (r : ℕ) where
  /-- The degree-one family `Fin r → Sgrade 1`. Its underlying elements generate `S` as an
`A`-algebra, by `adjoin_eq_top`. -/
  generator : Fin r → Sgrade 1
  adjoin_eq_top :
    Algebra.adjoin A (Set.range fun i => (generator i : S)) = ⊤

namespace StandardGradedPresentation

variable {A : Type u} [CommRing A]
variable {S : Type v} [CommRing S] [Algebra A S]
variable {Sgrade : ℕ → Submodule A S} [GradedAlgebra Sgrade]
variable {r : ℕ}

/-- A standard presentation by `r` degree-one generators makes `S` a finite-type `A`-algebra. -/
theorem finiteType
    (hstd : StandardGradedPresentation A S Sgrade r) :
    Algebra.FiniteType A S := by
  classical
  let s : Finset S :=
    Finset.univ.image fun i => (hstd.generator i : S)
  refine ⟨s, ?_⟩
  simpa [s] using hstd.adjoin_eq_top

/-- If `A` is Noetherian and `S` is generated as an `A`-algebra by finitely many
degree-one elements, then `S` is Noetherian. -/
theorem isNoetherianRing
    [IsNoetherianRing A]
    (hstd : StandardGradedPresentation A S Sgrade r) :
    IsNoetherianRing S := by
  let _ : Algebra.FiniteType A S := hstd.finiteType
  exact Algebra.FiniteType.isNoetherianRing A S

/-- The `A`-algebra homomorphism `MvPolynomial (Fin r) A →ₐ[A] S` that sends each variable
to its chosen degree-one generator and coefficients through `algebraMap A S`. -/
noncomputable def polynomialAlgHom
    (hstd : StandardGradedPresentation A S Sgrade r) :
    MvPolynomial (Fin r) A →ₐ[A] S :=
  MvPolynomial.aeval (R := A) fun i => (hstd.generator i : S)

/-- The polynomial presentation sends `MvPolynomial.X i` to `hstd.generator i`. -/
@[simp]
theorem polynomialAlgHom_X
    (hstd : StandardGradedPresentation A S Sgrade r) (i : Fin r) :
    hstd.polynomialAlgHom (MvPolynomial.X i) = hstd.generator i := by
  simp [polynomialAlgHom]

/-- The polynomial presentation is surjective because the chosen degree-one generators
generate the whole `A`-algebra. -/
theorem polynomialAlgHom_surjective
    (hstd : StandardGradedPresentation A S Sgrade r) :
    Function.Surjective hstd.polynomialAlgHom := by
  rw [← AlgHom.range_eq_top, polynomialAlgHom,
    ← Algebra.adjoin_range_eq_range_aeval]
  exact hstd.adjoin_eq_top

end StandardGradedPresentation

end GradedAlgebra

namespace HilbertSamuel

universe u v

/-- Legacy presentation name for the canonical finite degree-one generating data. -/
abbrev StandardGradedPresentation
    (A : Type u) [CommRing A] (S : Type v) [CommRing S] [Algebra A S]
    (Sgrade : ℕ → Submodule A S) [GradedAlgebra Sgrade] (r : ℕ) :=
  GradedAlgebra.StandardGradedPresentation A S Sgrade r

namespace StandardGradedPresentation

export GradedAlgebra.StandardGradedPresentation
  (mk generator adjoin_eq_top finiteType polynomialAlgHom polynomialAlgHom_X
    polynomialAlgHom_surjective)

variable {A : Type u} [CommRing A]
variable {S : Type v} [CommRing S] [Algebra A S]
variable {Sgrade : ℕ → Submodule A S} [GradedAlgebra Sgrade] {r : ℕ}

/-- The original Artinian criterion follows from the canonical Noetherian criterion. -/
theorem isNoetherianRing_of_isArtinianRing [IsArtinianRing A]
    (hstd : StandardGradedPresentation A S Sgrade r) : IsNoetherianRing S :=
  GradedAlgebra.StandardGradedPresentation.isNoetherianRing hstd

end StandardGradedPresentation

end HilbertSamuel

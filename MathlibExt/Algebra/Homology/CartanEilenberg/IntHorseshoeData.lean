/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeSequences
public import MathlibExt.Algebra.Homology.ProjectiveResolutionNormalization
public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality

/-!
# Integer-indexed nested horseshoes from ordinary resolutions

The first horseshoe resolves cycles from boundaries and homology. The second
resolves the original term and reuses that very cycle resolution. All choices
are ordinary object resolutions and the genuine horseshoe construction.
The injective specialization uses enough injectives through op-duality; it
does not require an additive objectwise injective replacement functor.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The two actual horseshoes in every original integer degree. -/
structure CartanEilenbergHorseshoesInt (A : ChainComplex C ℤ) where
  boundaryResolution (p : ℤ) : ProjectiveResolution (A.boundaries p)
  homologyResolution (p : ℤ) : ProjectiveResolution (A.homology p)
  cyclesHorseshoe (p : ℤ) : ProjectiveResolution.HorseshoeData
    (A.boundariesCyclesShortComplexInt_shortExact p)
    (boundaryResolution p) (homologyResolution p)
  cyclesSpec (p : ℤ) : (cyclesHorseshoe p).Spec
  termHorseshoe (p : ℤ) : ProjectiveResolution.HorseshoeData
    (A.cyclesTermBoundariesShortComplexInt_shortExact p)
    (cyclesHorseshoe p).middle (boundaryResolution (p - 1))
  termSpec (p : ℤ) : (termHorseshoe p).Spec

namespace CartanEilenbergHorseshoesInt

variable {A : ChainComplex C ℤ} (P : CartanEilenbergHorseshoesInt A)

abbrev cyclesResolution (p : ℤ) : ProjectiveResolution (A.cycles p) :=
  (P.cyclesHorseshoe p).middle

abbrev termResolution (p : ℤ) : ProjectiveResolution (A.X p) :=
  (P.termHorseshoe p).middle

/-- Choose the two horseshoes from supplied ordinary endpoint resolutions. -/
def ofResolutions (A : ChainComplex C ℤ)
    (PB : ∀ p : ℤ, ProjectiveResolution (A.boundaries p))
    (PH : ∀ p : ℤ, ProjectiveResolution (A.homology p)) :
    CartanEilenbergHorseshoesInt A := by
  let HC (p : ℤ) := (ProjectiveResolution.horseshoe_spec_nonempty
    (A.boundariesCyclesShortComplexInt_shortExact p) (PB p) (PH p)).some
  let HT (p : ℤ) := (ProjectiveResolution.horseshoe_spec_nonempty
    (A.cyclesTermBoundariesShortComplexInt_shortExact p)
    (HC p).1.middle (PB (p - 1))).some
  exact
    { boundaryResolution := PB
      homologyResolution := PH
      cyclesHorseshoe := fun p => (HC p).1
      cyclesSpec := fun p => (HC p).2
      termHorseshoe := fun p => (HT p).1
      termSpec := fun p => (HT p).2 }

/-- Normalize only the ordinary endpoint resolutions at zero objects. -/
def ofResolutionsNormalized (A : ChainComplex C ℤ)
    (PB : ∀ p : ℤ, ProjectiveResolution (A.boundaries p))
    (PH : ∀ p : ℤ, ProjectiveResolution (A.homology p)) :
    CartanEilenbergHorseshoesInt A :=
  ofResolutions A (fun p => (PB p).zeroNormalized)
    (fun p => (PH p).zeroNormalized)

/-- Ordinary projective resolutions suffice for the nested horseshoes. -/
def of [HasProjectiveResolutions C] (A : ChainComplex C ℤ) :
    CartanEilenbergHorseshoesInt A :=
  ofResolutionsNormalized A
    (fun p => projectiveResolution (A.boundaries p))
    (fun p => projectiveResolution (A.homology p))

/-- Enough injectives supplies the opposite nested horseshoes by native
ordinary injective resolutions. No strict resolution functor is assumed. -/
def ofEnoughInjectives [EnoughInjectives C] (A : CochainComplex C ℤ) :
    CartanEilenbergHorseshoesInt A.op :=
  ofResolutionsNormalized A.op
    (fun p => injectiveResolutionOpProj
      (InjectiveResolution.of (A.op.boundaries p).unop))
    (fun p => injectiveResolutionOpProj
      (InjectiveResolution.of (A.op.homology p).unop))

/-- The actual three endpoint coordinates of a resolved term. -/
def termXIso (p : ℤ) (n : ℕ) :
    (P.termResolution p).complex.X n ≅
      ((P.boundaryResolution p).complex.X n ⊞
        (P.homologyResolution p).complex.X n) ⊞
        (P.boundaryResolution (p - 1)).complex.X n :=
  (P.termSpec p).middleXIso n ≪≫
    biprod.mapIso ((P.cyclesSpec p).middleXIso n) (Iso.refl _)

private theorem zero_cycle (p : ℤ) (h : IsZero (A.X p)) :
    IsZero (A.cycles p) :=
  IsZero.of_mono (A.iCycles p) h

private theorem zero_boundary (p : ℤ) (h : IsZero (A.X p)) :
    IsZero (A.boundaries p) :=
  IsZero.of_mono (kernel.ι (A.homologyπ p)) (zero_cycle p h)

private theorem zero_homology (p : ℤ) (h : IsZero (A.X p)) :
    IsZero (A.homology p) :=
  IsZero.of_epi (A.homologyπ p) (zero_cycle p h)

private theorem zero_outgoing_boundary (p : ℤ) (h : IsZero (A.X p)) :
    IsZero (A.boundaries (p - 1)) :=
  IsZero.of_epi (A.toBoundariesInt p) h

/-- A zero original term has a zero resolved term in every resolution degree. -/
theorem ofResolutionsNormalized_term_X_isZero
    (A : ChainComplex C ℤ)
    (PB : ∀ p : ℤ, ProjectiveResolution (A.boundaries p))
    (PH : ∀ p : ℤ, ProjectiveResolution (A.homology p))
    (p : ℤ) (h : IsZero (A.X p)) (n : ℕ) :
    IsZero (((ofResolutionsNormalized A PB PH).termResolution p).complex.X n) := by
  let P := ofResolutionsNormalized A PB PH
  have hb : IsZero ((P.boundaryResolution p).complex.X n) :=
    (PB p).zeroNormalized_complex_X_isZero (zero_boundary p h) n
  have hh : IsZero ((P.homologyResolution p).complex.X n) :=
    (PH p).zeroNormalized_complex_X_isZero (zero_homology p h) n
  have ho : IsZero ((P.boundaryResolution (p - 1)).complex.X n) :=
    (PB (p - 1)).zeroNormalized_complex_X_isZero (zero_outgoing_boundary p h) n
  apply IsZero.of_iso _ (P.termXIso p n)
  rw [biprod_isZero_iff, biprod_isZero_iff]
  exact ⟨⟨hb, hh⟩, ho⟩

theorem of_term_X_isZero [HasProjectiveResolutions C]
    (A : ChainComplex C ℤ) (p : ℤ) (h : IsZero (A.X p)) (n : ℕ) :
    IsZero (((of A).termResolution p).complex.X n) :=
  ofResolutionsNormalized_term_X_isZero A _ _ p h n

theorem ofEnoughInjectives_term_X_isZero [EnoughInjectives C]
    (A : CochainComplex C ℤ) (p : ℤ) (h : IsZero (A.X p)) (n : ℕ) :
    IsZero (((ofEnoughInjectives A).termResolution p).complex.X n) :=
  ofResolutionsNormalized_term_X_isZero A.op _ _ p h.op n

end CartanEilenbergHorseshoesInt

end CategoryTheory

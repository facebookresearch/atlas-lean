/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.FunctorCohomologyNaturality
public import MathlibExt.Algebra.Category.ModuleCat.ScalarRestrictionIntertwiner

/-!
# Actual all-degree Hom-complex maps for ordered scalar intertwiners

For ring maps \(\sigma,\tau:R\to S\), the actual coefficient
\(\theta\sigma(r)=\tau(r)\theta\) gives native restricted complex maps.
Every original \(S\)-linear Hom-complex cochain therefore has a mixed
\(R\)-linear image from the \(\sigma\)-restricted source to the
\(\tau\)-restricted target. Its component is \(\theta x_{pq}\).
The differential retains this same coefficient map; a following coefficient
\(\phi\) has value \(\phi\theta\), with no commutativity or invertibility claim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CochainComplex.HomComplex

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    {K L : CochainComplex (ModuleCat.{v} S) ℤ} {n m : ℤ}

/-- **The actual all-degree cochain with an ordered scalar coefficient.**

Native restriction along \(\sigma\) maps the original cochain. Postcomposition
with the actual \(\theta\)-intertwiner gives an \(R\)-linear cochain from the
\(\sigma\)-restricted source to the \(\tau\)-restricted target.

Source: derived here.
-/
def scalarIntertwinerCochain (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (x : Cochain K L n) :
    Cochain (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj K)
      (((ModuleCat.restrictScalars τ).mapHomologicalComplex (.up ℤ)).obj L) n :=
  (x.map (ModuleCat.restrictScalars σ)).comp
    (Cochain.ofHom ((NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsIntertwiner σ τ θ hθ) (.up ℤ)).app L)) (add_zero n)

/-- **The original scalar cochain component is multiplication by \(\theta\).**

For the actual \(p+n=q\) component and original element \(z\in K^p\), the
value is \(\theta\,x_{pq}(z)\), with the displayed restricted module structures.

Source: derived here.
-/
theorem scalarIntertwinerCochain_v (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (x : Cochain K L n)
    (p q : ℤ) (hpq : p + n = q) (z : K.X p) :
    ((scalarIntertwinerCochain σ τ θ hθ x).v p q hpq).hom
        (show (ModuleCat.restrictScalars σ).obj (K.X p) from z) =
      (show (ModuleCat.restrictScalars τ).obj (L.X q) from θ • (x.v p q hpq).hom z) := by
  rw [scalarIntertwinerCochain, Cochain.comp_zero_cochain_v,
    Cochain.map_v, Cochain.ofHom_v]
  rfl

/-- **Precomposition gives the same actual mixed scalar cochain.**

The original \(S\)-linear component carries \(\theta z\) to
\(\theta x_{pq}(z)\). This is the native arbitrary coefficient square.

Source: derived here.
-/
theorem scalarIntertwinerCochain_precomp (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (x : Cochain K L n) :
    scalarIntertwinerCochain σ τ θ hθ x =
      (Cochain.ofHom ((NatTrans.mapHomologicalComplex
        (ModuleCat.restrictScalarsIntertwiner σ τ θ hθ) (.up ℤ)).app K)).comp
          (x.map (ModuleCat.restrictScalars τ)) (zero_add n) :=
  Cochain.map_coefficient_naturality
    (ModuleCat.restrictScalarsIntertwiner σ τ θ hθ) x

/-- **The actual mixed scalar cochain map is additive.**

The same original coefficient and native quotient-free cochain map are used
in every degree; only scalar restriction changes.

Source: derived here.
-/
def scalarIntertwinerCochainAddHom (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (K L : CochainComplex (ModuleCat.{v} S) ℤ)
    (n : ℤ) :
    Cochain K L n →+
      Cochain (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj K)
        (((ModuleCat.restrictScalars τ).mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := scalarIntertwinerCochain σ τ θ hθ
  map_zero' := by simp [scalarIntertwinerCochain, Cochain.zero_comp]
  map_add' x y := by simp [scalarIntertwinerCochain, Cochain.add_comp]

/-- **The actual mixed scalar map commutes with every Hom-complex differential.**

The coefficient complex map has degree zero and is closed. Native differential
mapping and composition retain the same \(\theta\)-image of \(\delta x\),
without a cocycle, flatness or comparison-isomorphism condition.

Source: derived here.
-/
theorem scalarIntertwinerCochain_differential (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (x : Cochain K L n) (m : ℤ) :
    δ n m (scalarIntertwinerCochain σ τ θ hθ x) =
      scalarIntertwinerCochain σ τ θ hθ (δ n m x) := by
  unfold scalarIntertwinerCochain
  rw [δ_comp_ofHom, δ_map]

/-- **An original native cocycle has the same mixed scalar representative.**

Its mapped cocycle is actual native postcomposition by the same coefficient
arrow, with no replacement complex or expected class chosen.

Source: derived here.
-/
def scalarIntertwinerCocycle (σ τ : R →+* S) (θ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ) (x : Cocycle K L n) :
    Cocycle (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj K)
      (((ModuleCat.restrictScalars τ).mapHomologicalComplex (.up ℤ)).obj L) n :=
  (Cocycle.functorMap (ModuleCat.restrictScalars σ) x).postcomp
    ((NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsIntertwiner σ τ θ hθ) (.up ℤ)).app L)

/-- **A following scalar coefficient retains its noncommutative product order.**

If \(\theta\sigma=\tau\theta\) and \(\phi\tau=\upsilon\phi\), postcomposing the
actual mixed \(\theta\)-cochain by the \(\phi\)-coefficient gives the mixed
\(\phi\theta\)-cochain.

Source: derived here.
-/
theorem scalarIntertwinerCochain_coeff_comp (σ τ υ : R →+* S) (θ φ : S)
    (hθ : ∀ r : R, θ * σ r = τ r * θ)
    (hφ : ∀ r : R, φ * τ r = υ r * φ) (x : Cochain K L n) :
    (scalarIntertwinerCochain σ τ θ hθ x).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex
          (ModuleCat.restrictScalarsIntertwiner τ υ φ hφ) (.up ℤ)).app L))
        (add_zero n) =
      scalarIntertwinerCochain σ υ (φ * θ)
        (ModuleCat.intertwiner_mul σ τ υ θ φ hθ hφ) x := by
  ext p q hpq
  subst q
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  apply ModuleCat.hom_ext
  ext z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change φ • (θ • (x.v p (p + n) rfl).hom (show K.X p from z)) =
    (φ * θ) • (x.v p (p + n) rfl).hom (show K.X p from z)
  exact (mul_smul φ θ _).symm

end CochainComplex.HomComplex


/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.WeightedCoordinates
public import MathlibExt.Algebra.Homology.GradedMixedCochainModels
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# The actual negative-cyclic model of a graded mixed module complex

For a graded mixed complex $G$, the categorical product construction gives
an integer cochain complex with terms $\prod_{i\geq0}G_{p+i}^{n-2i}$.
The module product isomorphism identifies those terms with the specified
module of weighted coefficients. Under this isomorphism, the constructed
differential is exactly the prescribed internal-plus-mixed differential.

Thus the negative-cyclic model is obtained from $G$ itself. Its term
isomorphisms are the actual product comparisons, and its differential
equation follows from the original weighted coordinates.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.NegativeCyclic

universe u

namespace MathlibExt.Algebra.Homology.GradedMixedCochainModels

variable {k : Type u} [CommRing k]

/-- **Constructed negative-cyclic cochain complex.**

The complex $\mathsf{NC}(G,p)$ is the actual weighted product with the
internal and incoming mixed differential.

Source: derived here. -/
def negativeCyclicComplex (G : GradedMixed k) (p : ℤ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  weightedProductComplex G.weight G.epsilon G.closed G.square p

/-- **Product identification of the negative-cyclic terms.**

The categorical product in degree $n$ is identified with the module of
coefficient functions $i\mapsto x_i$ in the original weighted degrees.

Source: derived here. -/
def negativeCyclicTermIso (G : GradedMixed k) (p n : ℤ) :
    (negativeCyclicComplex G p).X n ≅ term G p n :=
  ModuleCat.piIsoPi (weightedFamily G.weight p n)

/-- **Concrete weighted coefficient projection.**

The map extracts the original coefficient in column $i$ and total degree
$n$.

Source: derived here. -/
def coefficientProjection (G : GradedMixed k) (p n : ℤ) (i : ℕ) :
    term G p n ⟶ weightedFamily G.weight p n i :=
  ModuleCat.ofHom (LinearMap.proj i)

/-- **Term comparison and coefficient projection.**

The product comparison carries the concrete coefficient projection to the
original categorical product projection.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeCyclicTermIso_hom_projection (G : GradedMixed k) (p n : ℤ) (i : ℕ) :
    (negativeCyclicTermIso G p n).hom ≫ coefficientProjection G p n i =
      Pi.π (weightedFamily G.weight p n) i :=
  ModuleCat.piIsoPi_hom_ker_subtype _ _

/-- **Inverse term comparison and the product projection.**

The inverse comparison reads the concrete coefficient through the
corresponding categorical projection.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeCyclicTermIso_inv_π (G : GradedMixed k) (p n : ℤ) (i : ℕ) :
    (negativeCyclicTermIso G p n).inv ≫ Pi.π (weightedFamily G.weight p n) i =
      coefficientProjection G p n i :=
  ModuleCat.piIsoPi_inv_kernel_ι _ _

/-- **Concrete row of the prescribed differential.**

The first row is internal. Each successor row adds the incoming mixed
component from the preceding coefficient.

Source: derived here. -/
def coefficientRow (G : GradedMixed k) (p n : ℤ) :
    (i : ℕ) → term G p n ⟶ weightedFamily G.weight p (n + 1) i
  | 0 => coefficientProjection G p n 0 ≫ weightedInternal G.weight p n 0
  | i + 1 =>
    coefficientProjection G p n (i + 1) ≫ weightedInternal G.weight p n (i + 1) +
      coefficientProjection G p n i ≫ weightedMixed G.weight G.epsilon p n i

/-- **Specified differential on each concrete coefficient.**

The given module differential has exactly the two weighted coordinate
terms.

Source: derived here. -/
theorem differential_comp_projection (G : GradedMixed k) (p n : ℤ) (i : ℕ) :
    differential G p n ≫ coefficientProjection G p (n + 1) i = coefficientRow G p n i := by
  cases i with
  | zero =>
      ext x
      change (G.weight (p + (0 : ℤ))).d (n - 2 * (0 : ℤ))
          (n + 1 - 2 * (0 : ℤ)) (x 0) + 0 =
        (G.weight (p + (0 : ℤ))).d (n - 2 * (0 : ℤ))
          (n + 1 - 2 * (0 : ℤ)) (x 0)
      exact add_zero _
  | succ i =>
      ext x
      rfl

/-- **Term comparison of the weighted rows.**

The concrete coefficient row, precomposed with the term comparison, is the
original categorical two-band row.

Source: derived here. -/
theorem negativeCyclicTermIso_hom_row (G : GradedMixed k) (p n : ℤ) (i : ℕ) :
    (negativeCyclicTermIso G p n).hom ≫ coefficientRow G p n i =
      bandedRow (weightedFamily G.weight p) (weightedInternal G.weight p)
        (weightedMixed G.weight G.epsilon p) n i := by
  cases i <;>
    simp only [coefficientRow, bandedRow, Preadditive.comp_add, ← Category.assoc,
      negativeCyclicTermIso_hom_projection]

/-- **Actual differential comparison of the constructed complex.**

The constructed cochain differential agrees with the original prescribed
module differential under the two term isomorphisms.

Source: derived here. -/
theorem negativeCyclicComplex_differential (G : GradedMixed k) (p n : ℤ) :
    (negativeCyclicComplex G p).d n (n + 1) ≫ (negativeCyclicTermIso G p (n + 1)).hom =
      (negativeCyclicTermIso G p n).hom ≫ differential G p n := by
  change (weightedProductComplex G.weight G.epsilon G.closed G.square p).d n (n + 1) ≫
      (negativeCyclicTermIso G p (n + 1)).hom = _
  rw [weightedProductComplex_d]
  apply (cancel_mono (negativeCyclicTermIso G p (n + 1)).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Pi.hom_ext
  intro i
  rw [bandedDifferential_comp_π, Category.assoc, Category.assoc,
    negativeCyclicTermIso_inv_π, differential_comp_projection,
    negativeCyclicTermIso_hom_row]

/-- **Earned negative-cyclic model.**

The original graded mixed complex determines its cochain model, concrete
product terms and differential comparison.

Source: derived here. -/
def canonicalNegativeCyclicModel (G : GradedMixed k) (p : ℤ) : NegativeCyclicModel G p where
  complex := negativeCyclicComplex G p
  termIso := negativeCyclicTermIso G p
  differential_eq := negativeCyclicComplex_differential G p

/-- **Coefficient readout of the earned model.**

The term comparison reads a degree-$n$ element through its original
categorical product coordinate.

Source: derived here. -/
theorem canonicalNegativeCyclicModel_readout (G : GradedMixed k) (p n : ℤ)
    (x : (negativeCyclicComplex G p).X n) (i : ℕ) :
    ((canonicalNegativeCyclicModel G p).termIso n).hom x i =
      Pi.π (weightedFamily G.weight p n) i x :=
  congrArg (fun f => f x) (negativeCyclicTermIso_hom_projection G p n i)

end MathlibExt.Algebra.Homology.GradedMixedCochainModels

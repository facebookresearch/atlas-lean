/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.FiniteDecomposition
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Actual finite primary homology comparisons

Let $\rho:S\to\operatorname{End}(K)$ act on an arbitrary-shape complex of
$R$-modules, and let $a_i$ be finitely many pairwise-coprime labels. The actual
primary complex isomorphism and the native finite product-to-biproduct chart
give $K_{\prod_i a_i}\cong\bigoplus_i K_{a_i}$. Additivity of the native homology
functor then gives the genuine finite-biproduct homology comparison.
When the original product action is zero in every degree, these comparisons
apply to the whole original complex. No homology decomposition is input data.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.PrimaryOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {I : Type uI} {c : ComplexShape I}
variable (K : HomologicalComplex (ModuleCat.{uM} R) c) (ρ : S →+* End K)

/-- **Actual finite primary biproduct comparison of complexes.**
For pairwise-coprime labels $a_i$, the original primary complex isomorphism
followed by the native finite product-to-biproduct chart identifies the
actual product-kernel subcomplex with $\bigoplus_i K_{a_i}$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def finiteBiproductIso {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) :
    primaryKernel K ρ (∏ i, a i) ≅ ⨁ fun i => primaryKernel K ρ (a i) :=
  finiteDecompositionIso K ρ a h ≪≫
    (biproduct.isoProduct (fun i => primaryKernel K ρ (a i))).symm

/-- **The original finite primary complex comparison induces homology decomposition.**
For pairwise-coprime labels, the native homology functor sends the actual
complex comparison to an isomorphism with the finite biproduct of the actual
primary homology objects, using its native additive biproduct comparison.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def finiteHomologyIso {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I) :
    (primaryKernel K ρ (∏ i, a i)).homology j ≅
      ⨁ fun i => (primaryKernel K ρ (a i)).homology j :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{uM} R) c j).mapIso
      (finiteBiproductIso K ρ a h) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{uM} R) c j).mapBiproduct
      (fun i => primaryKernel K ρ (a i))

/-- **Every homology primary projection is induced by the actual complex projection.**
For pairwise-coprime labels and degree $j$, projection from the finite primary
homology comparison is the native homology map of the original complex
comparison followed by that primary biproduct projection.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
@[reassoc] theorem finiteHomologyIso_hom_π {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I) (i : Fin n) :
    (finiteHomologyIso K ρ a h j).hom ≫
      biproduct.π (fun k => (primaryKernel K ρ (a k)).homology j) i =
        HomologicalComplex.homologyMap
          ((finiteBiproductIso K ρ a h).hom ≫
            biproduct.π (fun k => primaryKernel K ρ (a k)) i) j := by
  dsimp only [finiteHomologyIso]
  rw [Iso.trans_hom, Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π]
  exact ((HomologicalComplex.homologyFunctor (ModuleCat.{uM} R) c j).map_comp _ _).symm

/-- **Every homology primary inclusion is induced by original complex addition.**
For pairwise-coprime labels and degree $j$, primary inclusion followed by the
inverse homology comparison is the native homology map of the primary complex
inclusion followed by the inverse actual complex comparison.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
@[reassoc] theorem ι_finiteHomologyIso_inv {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I) (i : Fin n) :
    biproduct.ι (fun k => (primaryKernel K ρ (a k)).homology j) i ≫
      (finiteHomologyIso K ρ a h j).inv =
        HomologicalComplex.homologyMap
          (biproduct.ι (fun k => primaryKernel K ρ (a k)) i ≫
            (finiteBiproductIso K ρ a h).inv) j := by
  dsimp only [finiteHomologyIso]
  rw [Iso.trans_inv, ← Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc]
  exact ((HomologicalComplex.homologyFunctor (ModuleCat.{uM} R) c j).map_comp _ _).symm

/-- **Degreewise zero product action gives decomposition of the whole original complex.**
For pairwise-coprime labels whose product acts by zero in every original
degree, the canonical whole-kernel comparison and actual finite primary
comparison give $K\cong\bigoplus_iK_{a_i}$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def wholeFiniteIso {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k)))
    (hz : ∀ j, degreeAction K ρ j (∏ i, a i) = 0) :
    K ≅ ⨁ fun i => primaryKernel K ρ (a i) :=
  (wholeKernelIso K ρ (∏ i, a i) hz).symm ≪≫ finiteBiproductIso K ρ a h

/-- **The whole-complex primary isomorphism induces the actual homology comparison.**
For pairwise-coprime labels with degreewise zero product action, native
homology of the original complex is the finite biproduct of the actual
primary homologies. This follows from the earned whole-complex isomorphism.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def wholeHomologyIso {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k)))
    (hz : ∀ j, degreeAction K ρ j (∏ i, a i) = 0) (j : I) :
    K.homology j ≅ ⨁ fun i => (primaryKernel K ρ (a i)).homology j :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{uM} R) c j).mapIso
      (wholeFiniteIso K ρ a h hz) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{uM} R) c j).mapBiproduct
      (fun i => primaryKernel K ρ (a i))

end HomologicalComplex.PrimaryOperators

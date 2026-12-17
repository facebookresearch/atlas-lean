/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.KernelDegrees
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Degree readouts of the native finite product of primary subcomplexes

Let $\rho:S\to\operatorname{End}(K)$ act on an arbitrary-shape complex of
$R$-modules, and let $a_i$ be finitely many labels. Form the actual categorical
product of the primary kernel subcomplexes. Evaluation, the native kernel
charts and the module product chart identify each degree with
$\prod_i\ker\rho_j(a_i)$. Under these charts, the differential is exactly
the original differential restricted separately to each primary component.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.PrimaryOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {I : Type uI} {c : ComplexShape I}
variable (K : HomologicalComplex (ModuleCat.{uM} R) c) (ρ : S →+* End K)

/-- **The native finite product of actual primary kernel subcomplexes.**
For a chain representation $\rho$ and finite labels $a_i$, take the actual
product $\prod_i K_{a_i}$ in the original category of complexes.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
abbrev primaryProduct {n : ℕ} (a : Fin n → S) :
    HomologicalComplex (ModuleCat.{uM} R) c :=
  ∏ᶜ fun i => primaryKernel K ρ (a i)

/-- **Canonical degree chart of the actual finite primary product.**
For $\prod_i K_{a_i}$, evaluation and the native primary kernel charts give
the original finite product of the degree kernels $\ker\rho_j(a_i)$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def productDegreeIso {n : ℕ} (a : Fin n → S) (j : I) :
    (primaryProduct K ρ a).X j ≅
      ModuleCat.of R ((i : Fin n) →
        LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) (a i)) :=
  PreservesProduct.iso (HomologicalComplex.eval (ModuleCat.{uM} R) c j)
      (fun i => primaryKernel K ρ (a i)) ≪≫
    Pi.mapIso (fun i => kernelDegreeIso K ρ (a i) j) ≪≫
      ModuleCat.piIsoPi (fun i =>
        ModuleCat.of R (LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) (a i)))

/-- **The degree chart preserves every actual primary product projection.**
For a chain representation $\rho$, finite labels $a_i$ and degree $j$, the
$i$th component of the degree chart is the original complex product projection
followed by the canonical degree chart of $K_{a_i}$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem productDegreeIso_hom_π {n : ℕ}
    (a : Fin n → S) (j : I) (i : Fin n) :
    (productDegreeIso K ρ a j).hom ≫ ModuleCat.ofHom
      (LinearMap.proj i : ((k : Fin n) →
        LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) (a k)) →ₗ[R]
          LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) (a i)) =
      (Pi.π (fun k => primaryKernel K ρ (a k)) i).f j ≫
        (kernelDegreeIso K ρ (a i) j).hom := by
  simp [productDegreeIso, PreservesProduct.iso_hom, Category.assoc]

/-- **Every actual product element has its original primary coordinate.**
For $x$ in degree $j$ of the native primary product, the $i$th coordinate
of its chart is the native product projection of $x$ read in the original
module kernel $\ker\rho_j(a_i)$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem productDegreeIso_apply {n : ℕ} (a : Fin n → S) (j : I)
    (x : (primaryProduct K ρ a).X j) (i : Fin n) :
    (productDegreeIso K ρ a j).hom x i =
      (kernelDegreeIso K ρ (a i) j).hom
        ((Pi.π (fun k => primaryKernel K ρ (a k)) i).f j x) :=
  congrArg (fun f => f x) (productDegreeIso_hom_π K ρ a j i)

/-- **The finite product differential is componentwise original transport.**
For a chain representation $\rho$, finite labels $a_i$ and degrees $j,k$,
the degree charts identify the native product differential with the original
$d_{jk}$ restricted separately to every primary kernel.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem productDegreeIso_d {n : ℕ} (a : Fin n → S) (j k : I)
    (x : (primaryProduct K ρ a).X j) :
    (productDegreeIso K ρ a k).hom ((primaryProduct K ρ a).d j k x) =
      LinearMap.CoprimeOperators.finiteKernelProductTransport
        (degreeAction K ρ j) (degreeAction K ρ k) (K.d j k).hom
        (fun b y => degreeAction_d K ρ b j k y) a
        ((productDegreeIso K ρ a j).hom x) := by
  funext i
  calc
    (productDegreeIso K ρ a k).hom ((primaryProduct K ρ a).d j k x) i =
        (kernelDegreeIso K ρ (a i) k).hom
          ((Pi.π (fun q => primaryKernel K ρ (a q)) i).f k
            ((primaryProduct K ρ a).d j k x)) :=
      productDegreeIso_apply K ρ a k _ i
    _ = (kernelDegreeIso K ρ (a i) k).hom
        ((primaryKernel K ρ (a i)).d j k
          ((Pi.π (fun q => primaryKernel K ρ (a q)) i).f j x)) :=
      congrArg (kernelDegreeIso K ρ (a i) k).hom
        (congrArg (fun f => f x)
          ((Pi.π (fun q => primaryKernel K ρ (a q)) i).comm j k)).symm
    _ = LinearMap.CoprimeOperators.kernelTransport
        (degreeAction K ρ j) (degreeAction K ρ k) (K.d j k).hom
        (fun b y => degreeAction_d K ρ b j k y) (a i)
          ((kernelDegreeIso K ρ (a i) j).hom
            ((Pi.π (fun q => primaryKernel K ρ (a q)) i).f j x)) :=
      kernelDegreeIso_d K ρ (a i) j k _
    _ = _ := congrArg
      (LinearMap.CoprimeOperators.kernelTransport
        (degreeAction K ρ j) (degreeAction K ρ k) (K.d j k).hom
        (fun b y => degreeAction_d K ρ b j k y) (a i))
      (productDegreeIso_apply K ρ a j x i).symm

end HomologicalComplex.PrimaryOperators

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.ProductDegrees

/-!
# Actual finite coprime primary decomposition of kernel subcomplexes

Let $\rho:S\to\operatorname{End}(K)$ act on an arbitrary-shape complex of
$R$-modules. For finitely many pairwise-coprime labels $a_i$, the original
finite primary projections give an actual complex isomorphism
$K_{\prod_i a_i}\cong\prod_i K_{a_i}$. The inverse adds the original primary
components in every degree. Differential commutation follows from semilinear
naturality of those actual module maps. Every recursive Bezout formula computes
the same original degree projections.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.PrimaryOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {I : Type uI} {c : ComplexShape I}
variable (K : HomologicalComplex (ModuleCat.{uM} R) c) (ρ : S →+* End K)

/-- **Actual degree isomorphism from the original finite primary maps.**
For pairwise-coprime labels $a_i$, the canonical kernel chart, the original
module primary equivalence and the native product chart identify degree $j$
of $K_{\prod_i a_i}$ with degree $j$ of $\prod_i K_{a_i}$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def degreeDecompositionIso {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I) :
    (primaryKernel K ρ (∏ i, a i)).X j ≅ (primaryProduct K ρ a).X j :=
  kernelDegreeIso K ρ (∏ i, a i) j ≪≫
    (LinearMap.CoprimeOperators.finiteKernelEquiv (degreeAction K ρ j) a h).toModuleIso ≪≫
      (productDegreeIso K ρ a j).symm

/-- **The forward degree map is the original finite primary projection.**
For pairwise-coprime labels, reading the actual degree isomorphism in the
native product chart gives the canonical finite primary components of the
original product-kernel element.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem degreeDecompositionIso_hom_apply {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I)
    (x : (primaryKernel K ρ (∏ i, a i)).X j) :
    (productDegreeIso K ρ a j).hom ((degreeDecompositionIso K ρ a h j).hom x) =
      LinearMap.CoprimeOperators.finiteKernelEquiv (degreeAction K ρ j) a h
        ((kernelDegreeIso K ρ (∏ i, a i) j).hom x) := by
  have he : (degreeDecompositionIso K ρ a h j).hom ≫ (productDegreeIso K ρ a j).hom =
      (kernelDegreeIso K ρ (∏ i, a i) j).hom ≫ ModuleCat.ofHom
        (LinearMap.CoprimeOperators.finiteKernelEquiv
          (degreeAction K ρ j) a h).toLinearMap := by
    simp [degreeDecompositionIso, Category.assoc]
  exact congrArg (fun f => f x) he

/-- **The inverse degree map is original addition of the finite components.**
For pairwise-coprime labels, the inverse degree isomorphism, read in the
actual kernel chart, is the original sum of every primary component in $K_j$.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem degreeDecompositionIso_inv_apply {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I)
    (x : (primaryProduct K ρ a).X j) :
    (kernelDegreeIso K ρ (∏ i, a i) j).hom
        ((degreeDecompositionIso K ρ a h j).inv x) =
      LinearMap.CoprimeOperators.finiteKernelJoin (degreeAction K ρ j) a
        ((productDegreeIso K ρ a j).hom x) := by
  have he : (degreeDecompositionIso K ρ a h j).inv ≫
      (kernelDegreeIso K ρ (∏ i, a i) j).hom =
        (productDegreeIso K ρ a j).hom ≫ ModuleCat.ofHom
          (LinearMap.CoprimeOperators.finiteKernelJoin (degreeAction K ρ j) a) := by
    simp [degreeDecompositionIso, Category.assoc]
  exact congrArg (fun f => f x) he

/-- **Original primary degree maps commute with the actual differentials.**
For a chain representation and pairwise-coprime finite labels, the degree
isomorphisms respect every original differential. The proof is precisely
finite primary naturality for the original differential as an intertwiner.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem degreeDecompositionIso_comm {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j k : I) :
    (degreeDecompositionIso K ρ a h j).hom ≫ (primaryProduct K ρ a).d j k =
      (primaryKernel K ρ (∏ i, a i)).d j k ≫
        (degreeDecompositionIso K ρ a h k).hom := by
  apply (cancel_mono (productDegreeIso K ρ a k).hom).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (productDegreeIso K ρ a k).hom
      ((primaryProduct K ρ a).d j k ((degreeDecompositionIso K ρ a h j).hom x)) =
    (productDegreeIso K ρ a k).hom
      ((degreeDecompositionIso K ρ a h k).hom
        ((primaryKernel K ρ (∏ i, a i)).d j k x))
  rw [productDegreeIso_d, degreeDecompositionIso_hom_apply,
    degreeDecompositionIso_hom_apply, kernelDegreeIso_d]
  exact (LinearMap.CoprimeOperators.finiteKernelEquiv_naturality
    (degreeAction K ρ j) (degreeAction K ρ k) (K.d j k).hom
    (fun b y => degreeAction_d K ρ b j k y) a h
      ((kernelDegreeIso K ρ (∏ i, a i) j).hom x)).symm

/-- **Actual finite primary decomposition as a complex isomorphism.**
For an arbitrary-shape module complex with an actual chain representation
and pairwise-coprime labels, original finite primary projection gives
$K_{\prod_i a_i}\cong\prod_iK_{a_i}$. The inverse is original degreewise addition.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def finiteDecompositionIso {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) :
    primaryKernel K ρ (∏ i, a i) ≅ primaryProduct K ρ a :=
  HomologicalComplex.isoOfComponents (degreeDecompositionIso K ρ a h)
    (fun i j _ => degreeDecompositionIso_comm K ρ a h i j)

/-- **The inverse actual complex isomorphism adds the original finite components.**

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$
a representation on an arbitrary-shape complex $K$ of $R$-modules.

For pairwise-coprime labels $a_i$, the inverse finite primary complex map,
read in the native degree kernel chart, is the original sum of the primary
module components of the input in every original degree of $K$.

Source: derived here.
-/
theorem finiteDecompositionIso_inv_sum {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I)
    (x : (primaryProduct K ρ a).X j) :
    ((kernelDegreeIso K ρ (∏ i, a i) j).hom
        ((finiteDecompositionIso K ρ a h).inv.f j x) : K.X j) =
      ∑ i, ((productDegreeIso K ρ a j).hom x i : K.X j) := by
  change ((kernelDegreeIso K ρ (∏ i, a i) j).hom
      ((degreeDecompositionIso K ρ a h j).inv x) : K.X j) = _
  rw [degreeDecompositionIso_inv_apply, LinearMap.CoprimeOperators.finiteKernelJoin_val]

/-- **Every recursive Bezout formula reads the actual complex projection.**
For pairwise-coprime labels on $\operatorname{Fin}(n+1)$ and
$u a_0+v\prod_{i>0}a_i=1$, the degree $j$ projection of the actual complex
isomorphism is the original recursive finite Bezout primary map.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem finiteDecompositionIso_hom_Bezout {n : ℕ} (a : Fin (n + 1) → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (u v : S)
    (huv : u * a 0 + v * (∏ i : Fin n, a i.succ) = 1) (j : I)
    (x : (primaryKernel K ρ (∏ i, a i)).X j) :
    (productDegreeIso K ρ a j).hom ((finiteDecompositionIso K ρ a h).hom.f j x) =
      LinearMap.CoprimeOperators.finiteKernelStep (degreeAction K ρ j) a h u v
        ((kernelDegreeIso K ρ (∏ i, a i) j).hom x) := by
  rw [show (finiteDecompositionIso K ρ a h).hom.f j =
      (degreeDecompositionIso K ρ a h j).hom from rfl,
    degreeDecompositionIso_hom_apply,
    LinearMap.CoprimeOperators.finiteKernelEquiv_step (degreeAction K ρ j) a h u v huv]

end HomologicalComplex.PrimaryOperators

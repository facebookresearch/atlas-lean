/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.Abelian.IdempotentImageSplits
public import MathlibExt.Algebra.Homology.LocallyFiniteSplitComplex
public import MathlibExt.Algebra.Homology.LocallyFiniteSplitHomology

/-!
# Locally finite decompositions by chain-idempotent images

Let C be an abelian category, K a complex of arbitrary shape c on ι,
and e_j : K → K, j ∈ ℕ, an orthogonal family of idempotents:
e_k ∘ e_j = e_j for j = k and zero for j ≠ k.
Write I_j = Im(e_j), with image inclusion i_j and factor p_j.
Then p_j ∘ i_j = id_(I_j), while p_k ∘ i_j = 0 for j ≠ k.

Let $N:\iota\to\mathbb N$ be a cutoff function. Suppose
∑_(j=0)^(N(n)) (e_j)_n = id_(K_n) in every degree $n\in\iota$.
Orthogonality and this completeness equation force (e_j)_n = 0 for j > N(n).
If C has countable coproducts, the image inclusions give
⨁_j I_j ≅ K as complexes. In degree n the inverse is the finite sum
∑_(j=0)^(N(n)) ι_(j,n) ∘ (p_j)_n.

The induced homology maps similarly give
⨁_j H_n(I_j) ≅ H_n(K), with inverse
∑_(j=0)^(N(n)) ι_j ∘ H_n(p_j).
Finite completeness and orthogonality derive the degreewise support bounds.
The object, morphism and index universes of C and ι are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasColimitsOfShape (Discrete ℕ) C]
  {ι : Type w} {c : ComplexShape ι}
  (K : HomologicalComplex C c) (e : ℕ → (K ⟶ K))
  (he : ∀ i j : ℕ, e i ≫ e j = if i = j then e i else 0)
  (N : ι → ℕ)
  (hsupport : ∀ n : ι, ∀ j : ℕ, N n < j → (e j).f n = 0)
  (hsum : ∀ n : ι, (∑ j : Fin (N n + 1), (e j.val).f n) = 𝟙 (K.X n))

include he hsum in
omit [HasColimitsOfShape (Discrete ℕ) C] in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K$ a
complex of shape $c$. Let $e_j:K\to K$, indexed by $j\in\mathbb N$, be chain endomorphisms with
$e_k\circ e_j=e_j$ for $j=k$ and $e_k\circ e_j=0$ for $j\ne k$, and let $N:\iota\to\mathbb N$ satisfy
$\sum_{j=0}^{N(n)}(e_j)_n=\operatorname{id}_{K_n}$ in every degree. Then $(e_j)_n=0$ whenever
$n\in\iota$ and $j>N(n)$. -/
theorem idempotentImage_support_of_sum (n : ι) (j : ℕ) (hj : N n < j) :
    (e j).f n = 0 := by
  rw [← Category.id_comp ((e j).f n), ← hsum n, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro k hk
  have hkj : k.val ≠ j := by
    have hkN := k.isLt
    omega
  rw [← HomologicalComplex.comp_f, he k.val j, ite_eq_right hkj,
    HomologicalComplex.zero_f]

include he in
omit [HasColimitsOfShape (Discrete ℕ) C] in
/-- In an abelian category C, let e_j be an orthogonal
idempotent family on a complex K of any shape. For every j, the
image inclusion i_j : Im(e_j) → K and factor p_j : K → Im(e_j)
satisfy p_j ∘ i_j = id_(Im(e_j)).
This identity does not require coproducts in C. -/
theorem idempotentImage_split (j : ℕ) :
    image.ι (e j) ≫ factorThruImage (e j) = 𝟙 (image (e j)) :=
  image_ι_factorThruImage_of_idempotent (e j) ((he j j).trans (ite_eq_left (rfl : j = j)))

include he in
omit [HasColimitsOfShape (Discrete ℕ) C] in
/-- In an abelian category C, let e_j be an orthogonal
idempotent family on a complex K of any shape. For j ≠ k, the map
Im(e_j) → K → Im(e_k), given by image inclusion and factor,
is zero. No coproduct assumption is needed. -/
theorem idempotentImage_cross (j k : ℕ) (hjk : j ≠ k) :
    image.ι (e j) ≫ factorThruImage (e k) = 0 :=
  image_ι_factorThruImage_of_comp_zero (e j) (e k) ((he j k).trans (ite_eq_right hjk))

include hsupport in
omit [HasColimitsOfShape (Discrete ℕ) C] in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K$ a
complex of shape $c$. Let $e_j:K\to K$, indexed by $j\in\mathbb N$, be chain endomorphisms and
$N:\iota\to\mathbb N$ a cutoff. Write $I_j=\operatorname{Im}(e_j)$, $i_j:I_j\to K$ for the image
inclusion, and $p_j:K\to I_j$ for the image factor. Assume $(e_j)_n=0$ whenever $j>N(n)$. For
$n\in\iota$ and $j>N(n)$, the image factor satisfies $(p_j)_n=0$. -/
theorem idempotentImage_factor_support (n : ι) (j : ℕ) (hj : N n < j) :
    (factorThruImage (e j)).f n = 0 := by
  apply (cancel_mono ((image.ι (e j)).f n)).mp
  have h := congrArg (fun f => f.f n) (image.fac (e j))
  simpa only [HomologicalComplex.comp_f, hsupport n j hj, zero_comp] using h

include hsum in
omit [HasColimitsOfShape (Discrete ℕ) C] in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K$ a
complex of shape $c$. Let $e_j:K\to K$, indexed by $j\in\mathbb N$, be chain endomorphisms and
$N:\iota\to\mathbb N$ a cutoff. Write $I_j=\operatorname{Im}(e_j)$, $i_j:I_j\to K$ for the image
inclusion, and $p_j:K\to I_j$ for the image factor. Assume
$\sum_{j=0}^{N(n)}(e_j)_n=\operatorname{id}_{K_n}$ in every degree. For every $n\in\iota$, the
image factorizations satisfy $\sum_{j=0}^{N(n)}(i_j)_n\circ(p_j)_n=\operatorname{id}_{K_n}$. -/
theorem idempotentImage_projector_sum (n : ι) :
    (∑ j : Fin (N n + 1), (factorThruImage (e j.val)).f n ≫ (image.ι (e j.val)).f n) =
      𝟙 (K.X n) := by
  simp only [← HomologicalComplex.comp_f, image.fac]
  exact hsum n

include he hsum in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K$ a
complex of shape $c$. Let $e_j:K\to K$, indexed by $j\in\mathbb N$, be chain endomorphisms and
$N:\iota\to\mathbb N$ a cutoff. Write $I_j=\operatorname{Im}(e_j)$, $i_j:I_j\to K$ for the image
inclusion, and $p_j:K\to I_j$ for the image factor. Assume $e_k\circ e_j=e_j$ for $j=k$ and
$e_k\circ e_j=0$ for $j\ne k$, and $\sum_{j=0}^{N(n)}(e_j)_n=\operatorname{id}_{K_n}$ in every
degree. Suppose $C$ has countable coproducts. The image inclusions give an isomorphism of complexes
$\coprod_{j\in\mathbb N}I_j\cong K$. -/
def locallyFiniteIdempotentImageComplexIso : (∐ (fun j : ℕ => image (e j))) ≅ K :=
  locallyFiniteSplitComplexCoproductIso K (fun j : ℕ => image (e j))
    (fun j => image.ι (e j)) (fun j => factorThruImage (e j))
    (idempotentImage_split K e he) (idempotentImage_cross K e he) N
    (idempotentImage_projector_sum K e N hsum)

include he hsum in
/-- Let $C$ be an abelian category, $\iota$ an index type, $c$ a complex shape on $\iota$, and $K$ a
complex of shape $c$. Let $e_j:K\to K$, indexed by $j\in\mathbb N$, be chain endomorphisms and
$N:\iota\to\mathbb N$ a cutoff. Write $I_j=\operatorname{Im}(e_j)$, $i_j:I_j\to K$ for the image
inclusion, and $p_j:K\to I_j$ for the image factor. Assume $e_k\circ e_j=e_j$ for $j=k$ and
$e_k\circ e_j=0$ for $j\ne k$, and $\sum_{j=0}^{N(n)}(e_j)_n=\operatorname{id}_{K_n}$ in every
degree. Suppose $C$ has countable coproducts, and fix $n\in\iota$. The homology inclusions give
$\coprod_jH_n(I_j)\cong H_n(K)$, with forward components $H_n(i_j)$ and inverse
$\sum_{j=0}^{N(n)}\kappa_j\circ H_n(p_j)$, where $\kappa_j$ are the homology-coproduct inclusions. -/
def locallyFiniteIdempotentImageHomologyIso (n : ι) :
    (∐ (fun j : ℕ => (image (e j)).homology n)) ≅ K.homology n :=
  finiteSplitHomologyCoproductIso K (fun j : ℕ => image (e j))
    (fun j => image.ι (e j)) (fun j => factorThruImage (e j))
    (idempotentImage_split K e he) (idempotentImage_cross K e he) n (N n)
    (idempotentImage_projector_sum K e N hsum n)

end HomologicalComplex

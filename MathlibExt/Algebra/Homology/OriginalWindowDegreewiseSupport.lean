/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalCochainTailBandProjectionCoordinates

/-!
# Actual degreewise cell support makes an original window component invertible

Fix an original tail cutoff $p$, an upper cutoff $N$, and a cochain degree $n$.
Suppose the actual product factors $X_{n,i}$ vanish for $i\ge N$. Zero extension
from the original band $[p,N)$ to the original absolute tail coordinates is then
a two-sided inverse to the actual band projection. This support hypothesis
concerns the original cells in the stated degree; it is neither a global
resolution-width assertion nor a cohomological-dimension assumption.

Composing that explicit inverse with the earned original tail-term chart proves
the actual cochain band-projection component is invertible. Any coefficient
functor preserves this earned component isomorphism. No exactness of the
coefficient functor or model comparison is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {I : Type uI}
  (X : I → ℕ → C) [∀ n, HasProduct (X n)] (p N : ℕ) (n : I)

local notation "A" => fun i : {i : ℕ // p ≤ i} => X n i.val
local notation "B" => fun i : Pi.finiteBandIndex p N => X n i.val.val

local instance originalSupportedTailCoordinateProduct : HasProduct A :=
  Pi.originalProductTailCoordinatesHasProduct (X n) p

/-- **Original band zero extension.** Let $C$ be the given abelian category,
$X_{n,i}$ its original factors in degree $n$, and $p,N\in\mathbb N$. Put
$T_n=\prod_{i\ge p}X_{n,i}$ and $B_n=\prod_{p\le i<N}X_{n,i}$. The original
map $s_n:B_n\to T_n$ is uniquely determined by
$\pi_i^T\circ s_n=\pi_i^B$ for $i<N$, and $\pi_i^T\circ s_n=0$ for $i\ge N$.
Here $\pi^T$ and $\pi^B$ are the original product projections.
The original full products of the given factor family are provided.

Source: derived here. -/
def originalAbsoluteTailBandZeroExtension : (∏ᶜ B) ⟶ ∏ᶜ A :=
  Pi.lift (fun i => if hi : i.val < N then
    Pi.π B ⟨⟨i.val, hi⟩, i.property⟩ else 0)

/-- **The original zero-extension coordinate equation.** For the given
abelian category $C$, original factors $X_{n,i}$ and cutoffs $p,N$, let
$s_n:\prod_{p\le j<N}X_{n,j}\to\prod_{j\ge p}X_{n,j}$ be original zero extension.
For every absolute index $i\ge p$, with original product projections $\pi_i$,
$\pi_i^T\circ s_n=\pi_i^B$ if $i<N$, and $\pi_i^T\circ s_n=0$ otherwise.
The original full products of the given factor family are provided.

Source: derived here. -/
@[reassoc]
lemma originalAbsoluteTailBandZeroExtension_π (i : {i : ℕ // p ≤ i}) :
    originalAbsoluteTailBandZeroExtension X p N n ≫ Pi.π A i =
      if hi : i.val < N then Pi.π B ⟨⟨i.val, hi⟩, i.property⟩ else 0 :=
  Pi.lift_comp_π _ _

/-- **Original band restriction after zero extension.** For original factors
$X_{n,i}$ in the given abelian category and cutoffs $p,N\in\mathbb N$, put
$T_n=\prod_{i\ge p}X_{n,i}$ and $B_n=\prod_{p\le i<N}X_{n,i}$. Let
$\rho_n:T_n\to B_n$ be original band restriction and $s_n:B_n\to T_n$ original
zero extension. Every retained band index lies below $N$, so
$\rho_n\circ s_n=\operatorname{id}_{B_n}$.
The original full products of the given factor family are provided.

Source: derived here. -/
lemma originalAbsoluteTailBandZeroExtension_projection :
    originalAbsoluteTailBandZeroExtension X p N n ≫
        originalAbsoluteTailFiniteBandProjection X p N n = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, originalAbsoluteTailFiniteBandProjection_π,
    originalAbsoluteTailBandZeroExtension_π, dif_pos i.val.isLt, Category.id_comp]

/-- **Actual vanishing factors give the other inverse equation.** For original
factors $X_{n,i}$ in the given abelian category and cutoffs $p,N$, define
$T_n=\prod_{i\ge p}X_{n,i}$ and $B_n=\prod_{p\le i<N}X_{n,i}$. Let
$\rho_n:T_n\to B_n$ and $s_n:B_n\to T_n$ be original restriction and zero extension.
Assume $\forall i\ge N,\ \operatorname{IsZero}(X_{n,i})$. Then
$s_n\circ\rho_n=\operatorname{id}_{T_n}$, including the original coordinates above $N$.
The original full products of the given factor family are provided.

Source: derived here. -/
lemma originalAbsoluteTailBandProjection_zeroExtension
    (hzero : ∀ i : ℕ, N ≤ i → IsZero (X n i)) :
    originalAbsoluteTailFiniteBandProjection X p N n ≫
        originalAbsoluteTailBandZeroExtension X p N n = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, originalAbsoluteTailBandZeroExtension_π]
  by_cases hi : i.val < N
  · rw [dif_pos hi, originalAbsoluteTailFiniteBandProjection_π, Category.id_comp]
  · rw [dif_neg hi, comp_zero, Category.id_comp]
    exact (hzero i.val (le_of_not_gt hi)).eq_of_tgt _ _

/-- **The actual supported original band isomorphism.** For original factors
$X_{n,i}$ in the given abelian category and cutoffs $p,N$, let
$T_n=\prod_{i\ge p}X_{n,i}$ and $B_n=\prod_{p\le i<N}X_{n,i}$. Assume
$\forall i\ge N,\ \operatorname{IsZero}(X_{n,i})$. The computed isomorphism is
$\theta_n:T_n\cong B_n$, with $\theta_n.\mathrm{hom}=\rho_n$ the original band
restriction and $\theta_n.\mathrm{inv}=s_n$ the original zero extension.
The original full products of the given factor family are provided.

Source: derived here. -/
def originalAbsoluteTailFiniteBandIso
    (hzero : ∀ i : ℕ, N ≤ i → IsZero (X n i)) : (∏ᶜ A) ≅ ∏ᶜ B where
  hom := originalAbsoluteTailFiniteBandProjection X p N n
  inv := originalAbsoluteTailBandZeroExtension X p N n
  hom_inv_id := originalAbsoluteTailBandProjection_zeroExtension X p N n hzero
  inv_hom_id := originalAbsoluteTailBandZeroExtension_projection X p N n

section ActualCochainComponent

variable {c : ComplexShape I} (K : HomologicalComplex C c)
  (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j k, X i k ⟶ X j k)
  (a : ∀ i j k, (l : Fin k) → X i l.val ⟶ X j k)
  (hrow : ∀ i j k, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) k =
    (χ i).hom ≫ (Pi.π (X i) k ≫ b i j k +
      ∑ l : Fin k, Pi.π (X i) l.val ≫ a i j k l))

/-- **Actual degree support makes the original window component invertible.**
Let $K$ be the given complex in the abelian category $C$, with original chart
$\chi_n:K^n\cong\prod_iX_{n,i}$ and triangular differential. For cutoffs $p,N$,
let $T^p$ be its original prefix-kernel tail, $B^{p,N}$ its original band complex,
and $q^{p,N}:T^p\to B^{p,N}$ the original projection. If
$\forall i\ge N,\ \operatorname{IsZero}(X_{n,i})$, then
$\operatorname{IsIso}(q_n^{p,N})$ in the original degree $n$.

Source: derived here. -/
lemma originalCochainBandProjection_isIso_f_of_support
    (hzero : ∀ i : ℕ, N ≤ i → IsZero (X n i)) :
    IsIso ((countableProductBandProjection K X χ b a hrow p N).f n) := by
  haveI : IsIso (originalAbsoluteTailFiniteBandProjection X p N n) :=
    inferInstanceAs (IsIso (originalAbsoluteTailFiniteBandIso X p N n hzero).hom)
  rw [originalCochainBandProjection_coordinate_chart]
  infer_instance

/-- **Arbitrary coefficient functors retain the supported original component.**
Let $K$ be the given complex in the abelian category $C$, with original product
factors $X_{n,i}$, chart and triangular differential. Let $q^{p,N}$ be the
original tail-to-band projection for cutoffs $p,N$, and $F:C\to D$ any functor
to the given category $D$. If $\forall i\ge N,\ \operatorname{IsZero}(X_{n,i})$, then
$\operatorname{IsIso}(F(q_n^{p,N}))$. No exactness or product-preservation property
of $F$ is required.

Source: derived here. -/
lemma originalFunctorMappedBandComponent_isIso_of_support
    {D : Type uD} [Category.{vD} D] (F : C ⥤ D)
    (hzero : ∀ i : ℕ, N ≤ i → IsZero (X n i)) :
    IsIso (F.map ((countableProductBandProjection K X χ b a hrow p N).f n)) := by
  haveI := originalCochainBandProjection_isIso_f_of_support X p N n K χ b a hrow hzero
  infer_instance

end ActualCochainComponent

end HomologicalComplex

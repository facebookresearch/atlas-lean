/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.RawKernelExactness
public import MathlibExt.Algebra.Homology.NegativeCyclic.RawRoosCoefficientNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# Original coefficient naturality of the raw Milnor obstructions

Let $C$ be Abelian with countable products, and let natural mixed cochains over a
category $J$ define the original completed models $N_p(j)$ and prefix products $P(j)$.
Write $C_n(j)=\operatorname{coker}(H^n(\Delta_j))$ for the raw Roos cokernel,
$g_j^n$ for the original homology-cone limit map, and $\chi_j^n$ for the native
product-homology comparison.

An arbitrary mixed coefficient morphism induces the actual raw-cokernel map and
maps of $\ker(g_j^n)$ and $\ker(\chi_j^n)$. These maps preserve the descended
connecting map, the comparison to the native sequential Roos term, and the original
completed-inclusion obstruction. No exact-products or comparison-Iso premise is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v uJ vJ

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {J : Type uJ} [Category.{vJ} J]
  (K : ℤ → J ⥤ CochainComplex C ℤ)
  (ε : ∀ (w : ℤ) (j : J), Cochain ((K w).obj j) ((K (w + 1)).obj j) (-1))
  (hc : ∀ (w : ℤ) (j : J), δ (-1) 0 (ε w j) = 0)
  (hs : ∀ (w : ℤ) (j : J),
    (ε w j).comp (ε (w + 1) j) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w : ℤ) (i j : J) (f : i ⟶ j) (a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w i).v a b h ≫ ((K (w + 1)).map f).f b =
      ((K w).map f).f a ≫ (ε w j).v a b h) (p : ℤ)

local notation "Kj" j => fun w : ℤ => (K w).obj j
local notation "εj" j => fun w : ℤ => ε w j
local notation "hcj" j => fun w : ℤ => hc w j
local notation "hsj" j => fun w : ℤ => hs w j
local notation "T" j => negativePrefixFunctor (Kj j) (εj j) p (hcj j) (hsj j)
local notation "L" j => negativePrefixOriginalToProduct (Kj j) (εj j) p (hcj j) (hsj j)
local notation "D" j => negativePrefixDifference (Kj j) (εj j) p (hcj j) (hsj j)
local notation "F" => weightedProductFunctor K ε hc hs hf p
local notation "α" f => negativePrefixTowerMap K ε hc hs hf p f
local notation "H" n => HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
local notation "Pmap" f n => HomologicalComplex.homologyMap (sequentialProductMap (α f)) n
local notation "χ" j n => negativePrefixRawHomologyComparison (Kj j) (εj j) p (hcj j) (hsj j) n
local notation "Coker" j n => negativePrefixRawCokernel (Kj j) (εj j) p (hcj j) (hsj j) n
local notation "κbar" j n => negativePrefixRawCokernelToCohomology (Kj j) (εj j) p (hcj j) (hsj j) n
local notation "q" j n => negativePrefixRawCokernelComparison (Kj j) (εj j) p (hcj j) (hsj j) n
local notation "g" j n => negativePrefixRawHomologyLimitMap K ε hc hs hf p j n
local notation "r" j n => negativePrefixRawKernelComparison (Kj j) (εj j) p (hcj j) (hsj j) n

local instance rawMilnorCoefficientHomologyLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

private theorem rawDifference_coefficient {i j : J} (f : i ⟶ j) (n : ℤ) :
    HomologicalComplex.homologyMap (D i) n ≫ Pmap f n =
      Pmap f n ≫ HomologicalComplex.homologyMap (D j) n := by
  have h := congrArg (fun m => HomologicalComplex.homologyMap m n)
    (negativePrefixRawCoefficientMap K ε hc hs hf p f).comm₂₃
  simpa only [HomologicalComplex.homologyMap_comp] using h.symm

/-- **Actual original coefficient map of raw Roos cokernels.**

For an arbitrary mixed coefficient morphism $f:i\to j$, the actual raw product map
$H^n(P\alpha_f)$ descends to $C_n(i)\to C_n(j)$. Its square uses the original
identity-minus-restriction homology differences.

Source: derived here. -/
def negativePrefixRawCokernelCoefficientMap {i j : J} (f : i ⟶ j) (n : ℤ) :
    Coker i n ⟶ Coker j n :=
  cokernel.map (HomologicalComplex.homologyMap (D i) n)
    (HomologicalComplex.homologyMap (D j) n) (Pmap f n) (Pmap f n)
    (rawDifference_coefficient K ε hc hs hf p f n)

/-- **Original projection readout of the raw-cokernel coefficient map.**

For the actual descended map $c_f:C_n(i)\to C_n(j)$, the original cokernel square
is $c_f\pi_i=\pi_jH^n(P\alpha_f)$. It preserves the same raw product maps.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawCokernelCoefficientMap_π {i j : J} (f : i ⟶ j) (n : ℤ) :
    cokernel.π (HomologicalComplex.homologyMap (D i) n) ≫
        negativePrefixRawCokernelCoefficientMap K ε hc hs hf p f n =
      Pmap f n ≫ cokernel.π (HomologicalComplex.homologyMap (D j) n) := by
  dsimp only [negativePrefixRawCokernelCoefficientMap, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- **Actual original connecting naturality on raw cokernels.**

For the actual raw-cokernel coefficient map, the descended connecting square is
$\bar\partial_jc_f=H^{n+1}(F_f)\bar\partial_i$. It follows from native raw
connecting naturality and the original cokernel projections.

Source: derived here. -/
@[reassoc]
theorem negativePrefixRawCokernelToCohomology_naturality {i j : J} (f : i ⟶ j) (n : ℤ) :
    negativePrefixRawCokernelCoefficientMap K ε hc hs hf p f n ≫ κbar j n =
      κbar i n ≫ HomologicalComplex.homologyMap (F.map f) (n + 1) := by
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap (D i) n))).1
  simp only [Category.assoc, negativePrefixRawCokernelCoefficientMap_π_assoc,
    negativePrefixRawCokernelCoefficientMap_π, negativePrefixRawCokernelToCohomology_π,
    negativePrefixRawCokernelToCohomology_π_assoc]
  exact (negativePrefixRawConnecting_naturality K ε hc hs hf p f n).symm

/-- **Actual coefficient square of the raw-to-native Roos cokernel comparison.**

For the original raw comparison $q_j^n:C_n(j)\to\varprojlim{}^1H^n(P_N(j))$,
$q_j^nc_f=\varprojlim{}^1H^n(\alpha_f)q_i^n$. The square retains the native Roos
cokernel maps, without a comparison-isomorphism premise.

Source: derived here. -/
@[reassoc]
theorem negativePrefixRawCokernelComparison_naturality {i j : J} (f : i ⟶ j) (n : ℤ) :
    negativePrefixRawCokernelCoefficientMap K ε hc hs hf p f n ≫ q j n =
      q i n ≫ sequentialLimOneMap (Functor.whiskerRight (α f) (H n)) := by
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap (D i) n))).1
  simp only [Category.assoc, negativePrefixRawCokernelCoefficientMap_π_assoc,
    negativePrefixRawCokernelCoefficientMap_π, negativePrefixRawCokernelComparison_π,
    negativePrefixRawCokernelComparison_π_assoc, sequentialLimOneπ_comp_map]
  simpa only [Category.assoc] using congrArg
    (fun m => m ≫ sequentialLimOneπ (T j ⋙ H n))
    (HomologicalComplex.sequentialCochainProductHomologyComparison_naturality (α f) n)

/-- **Actual coefficient map of the original homology-limit kernels.**

For $f:i\to j$, original cone naturality induces
$\ker(g_i^n)\to\ker(g_j^n)$ with completed component $H^n(F_f)$. Its native
kernel square is the original completed-to-prefix-limit coefficient square.

Source: derived here. -/
def negativePrefixRawLimitKernelCoefficientMap {i j : J} (f : i ⟶ j) (n : ℤ) :
    kernel (g i n) ⟶ kernel (g j n) :=
  kernel.map (g i n) (g j n) (HomologicalComplex.homologyMap (F.map f) n)
    (limMap (Functor.whiskerRight (α f) (H n)))
    (negativePrefixRawHomologyLimitMap_naturality K ε hc hs hf p f n).symm

/-- **Original completed-component readout of the limit-kernel coefficient map.**

For the actual kernel coefficient map $k_f$, the original square is
$\iota_{g_j}k_f=H^n(F_f)\iota_{g_i}$. No kernel or completed-model comparison is
introduced.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawLimitKernelCoefficientMap_ι {i j : J} (f : i ⟶ j) (n : ℤ) :
    negativePrefixRawLimitKernelCoefficientMap K ε hc hs hf p f n ≫ kernel.ι (g j n) =
      kernel.ι (g i n) ≫ HomologicalComplex.homologyMap (F.map f) n :=
  kernel.lift_ι _ _ _

/-- **Actual coefficient map of the raw product-comparison kernels.**

For the original product map, native comparison naturality induces
$\ker(\chi_i^n)\to\ker(\chi_j^n)$ with raw component $H^n(P\alpha_f)$. Both
comparison maps are actual maps of raw product-cochain homology.

Source: derived here. -/
def negativePrefixRawProductKernelCoefficientMap {i j : J} (f : i ⟶ j) (n : ℤ) :
    kernel (χ i n) ⟶ kernel (χ j n) :=
  kernel.map (χ i n) (χ j n) (Pmap f n)
    (sequentialProductMap (Functor.whiskerRight (α f) (H n)))
    (HomologicalComplex.sequentialCochainProductHomologyComparison_naturality (α f) n).symm

/-- **Original raw-component readout of the product-kernel coefficient map.**

For the actual product-comparison kernel map $t_f$, the original square is
$\iota_{\chi_j}t_f=H^n(P\alpha_f)\iota_{\chi_i}$, with the original raw product
and native kernel maps.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawProductKernelCoefficientMap_ι {i j : J} (f : i ⟶ j) (n : ℤ) :
    negativePrefixRawProductKernelCoefficientMap K ε hc hs hf p f n ≫ kernel.ι (χ j n) =
      kernel.ι (χ i n) ≫ Pmap f n :=
  kernel.lift_ι _ _ _

/-- **Actual coefficient naturality of the second raw Milnor obstruction.**

For $r_j^n:\ker(g_j^n)\to\ker(\chi_j^n)$, the actual original coefficient maps
satisfy $r_j^nk_f=t_fr_i^n$. This follows from the original completed-inclusion
coefficient square, preserving both comparison kernels.

Source: derived here. -/
@[reassoc]
theorem negativePrefixRawKernelComparison_naturality {i j : J} (f : i ⟶ j) (n : ℤ) :
    negativePrefixRawLimitKernelCoefficientMap K ε hc hs hf p f n ≫ r j n =
      r i n ≫ negativePrefixRawProductKernelCoefficientMap K ε hc hs hf p f n := by
  apply (cancel_mono (kernel.ι (χ j n))).1
  simp only [Category.assoc, negativePrefixRawKernelComparison_ι,
    negativePrefixRawKernelComparison_ι_assoc, negativePrefixRawLimitKernelCoefficientMap_ι_assoc,
    negativePrefixRawLimitKernelCoefficientMap_ι, negativePrefixRawProductKernelCoefficientMap_ι]
  have h := congrArg (fun m => HomologicalComplex.homologyMap m n)
    (negativePrefixRawCoefficientMap K ε hc hs hf p f).comm₁₂
  simpa only [Category.assoc, HomologicalComplex.homologyMap_comp] using
    congrArg (fun m => kernel.ι (g i n) ≫ m) h

end CochainComplex.NegativeCyclic

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.RawRoosHomologySequence
public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixNaturality
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
meta import Lean.Elab.Tactic.Omega

/-!
# Original raw Roos and ordinary negative-cyclic coefficient maps

Let $C$ be Abelian with countable products and let natural closed square-zero mixed
cochains on $K_w:J\to\operatorname{Coch}(C)$ define $N_p(j)$. Write $P_N(j)$ for its
original finite prefixes, $P(j)=\prod_NP_N(j)$, and $L_j,\Delta_j$ for the literal
Roos maps. For $f:i\to j$, write $F_f:N_p(i)\to N_p(j)$ and
$\alpha_f:(P_N(i))_N\to(P_N(j))_N$ for the original coefficient maps.

These maps give the actual cochain Roos morphism with components
$(F_f,P\alpha_f,P\alpha_f)$ and the native ordinary connecting square. The raw
homology sequence maps to the sequential-homology Roos sequence through the original
cone map and native product-homology comparison. Neither comparison is assumed to be
an isomorphism, and no exact countable products are a premise.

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
local notation "c" j => negativePrefixCone (Kj j) (εj j) p (hcj j) (hsj j)
local notation "F" => weightedProductFunctor K ε hc hs hf p
local notation "α" f => negativePrefixTowerMap K ε hc hs hf p f
local notation "S" j => negativePrefixOriginalRoos (Kj j) (εj j) p (hcj j) (hsj j)
local notation "hS" j => negativePrefixOriginalRoos_shortExact (Kj j) (εj j) p (hcj j) (hsj j)
local notation "H" n => HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
local notation "χ" j n => negativePrefixRawHomologyComparison (Kj j) (εj j) p (hcj j) (hsj j) n

local instance negativeRawCoefficientHomologyLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- **Actual original coefficient morphism of the cochain Roos sequences.**

For an arbitrary mixed coefficient map $f:i\to j$, the original cochain Roos morphism
has components $(F_f,P\alpha_f,P\alpha_f)$. Its first square is the original prefix
projection square and its second square preserves the literal difference.

Source: derived here. -/
def negativePrefixRawCoefficientMap {i j : J} (f : i ⟶ j) : S i ⟶ S j where
  τ₁ := F.map f
  τ₂ := sequentialProductMap (α f)
  τ₃ := sequentialProductMap (α f)
  comm₁₂ := by
    apply Pi.hom_ext
    intro N
    simp only [Category.assoc, negativePrefixOriginalToProduct_π,
      negativePrefixOriginalToProduct_π_assoc, sequentialProductMap_π]
    exact negativePrefixTowerMap_cone K ε hc hs hf p f N
  comm₂₃ := sequentialDifference_naturality (α f)

/-- **Original completed component of the raw coefficient morphism.**

For the actual Roos coefficient morphism, its first component is exactly
$F_f:N_p(i)\to N_p(j)$, the original negative-cyclic product coefficient map.

Source: derived here. -/
@[simp]
theorem negativePrefixRawCoefficientMap_τ₁ {i j : J} (f : i ⟶ j) :
    (negativePrefixRawCoefficientMap K ε hc hs hf p f).τ₁ = F.map f := rfl

/-- **Original product components of the raw coefficient morphism.**

For the actual Roos coefficient morphism, both product components are the same
original map $P\alpha_f:P(i)\to P(j)$. They are not chosen homology-product maps.

Source: derived here. -/
@[simp]
theorem negativePrefixRawCoefficientMap_τ₃ {i j : J} (f : i ⟶ j) :
    (negativePrefixRawCoefficientMap K ε hc hs hf p f).τ₃ = sequentialProductMap (α f) := rfl

/-- **Native ordinary raw connecting naturality for arbitrary mixed coefficients.**

For the original raw connecting maps, the exact coefficient square is
$H^{n+1}(F_f)\partial_i^n=\partial_j^nH^n(P\alpha_f)$. It is the native homology
sequence square for the actual cochain Roos morphism, without a product-exactness premise.

Source: derived here. -/
@[reassoc]
theorem negativePrefixRawConnecting_naturality {i j : J} (f : i ⟶ j) (n : ℤ) :
    negativePrefixRawConnecting (Kj i) (εj i) p (hcj i) (hsj i) n ≫
        HomologicalComplex.homologyMap (F.map f) (n + 1) =
      HomologicalComplex.homologyMap (sequentialProductMap (α f)) n ≫
        negativePrefixRawConnecting (Kj j) (εj j) p (hcj j) (hsj j) n := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (negativePrefixRawCoefficientMap K ε hc hs hf p f) (hS i) (hS j) n (n + 1) rfl

/-- **Actual original cone morphism induced by a mixed coefficient map.**

For $f:i\to j$, the original maps give a native cone morphism
$\alpha_{f,*}c_i\to c_j$ with point map $F_f$. Every component equation is the
original finite-prefix projection square.

Source: derived here. -/
def negativePrefixRawCoefficientConeMorphism {i j : J} (f : i ⟶ j) :
    (Cone.postcompose (α f)).obj (c i) ⟶ c j where
  hom := F.map f
  w N := negativePrefixTowerMap_cone K ε hc hs hf p f N.unop

/-- **Actual original cohomology-cone map to the sequential homology limit.**

For each original completed model $N_p(j)$, the homology of its prefix cone gives
$g_j^n:H^n(N_p(j))\to\varprojlim_NH^n(P_N(j))$. This is a native cone lift; its
construction does not assume a homology-limit isomorphism or epimorphy.

Source: derived here. -/
def negativePrefixRawHomologyLimitMap (j : J) (n : ℤ) :
    (F.obj j).homology n ⟶ limit (T j ⋙ H n) :=
  HomologicalComplex.sequentialCochainConeHomologyLimitMap (T j) (c j) n

/-- **Original finite-prefix readouts of the raw homology-limit map.**

For $g_j^n$, every original prefix satisfies
$\operatorname{ev}_Ng_j^n=H^n(p_N^j)$. The original completed and finite cochain
maps remain explicit before any Milnor identification.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawHomologyLimitMap_π (j : J) (n : ℤ) (N : ℕ) :
    negativePrefixRawHomologyLimitMap K ε hc hs hf p j n ≫
        limit.π (T j ⋙ H n) (op N) = HomologicalComplex.homologyMap ((c j).π.app (op N)) n :=
  HomologicalComplex.sequentialCochainConeHomologyLimitMap_π (T j) (c j) n N

/-- **Actual coefficient square of the raw homology-limit maps.**

For an arbitrary original mixed coefficient map $f:i\to j$,
$g_j^nH^n(F_f)=\varprojlim H^n(\alpha_f)g_i^n$. This is the homology of the actual
native cone morphism, without asserting preservation of the cone's limit by homology.

Source: derived here. -/
@[reassoc]
theorem negativePrefixRawHomologyLimitMap_naturality {i j : J} (f : i ⟶ j) (n : ℤ) :
    HomologicalComplex.homologyMap (F.map f) n ≫
        negativePrefixRawHomologyLimitMap K ε hc hs hf p j n =
      negativePrefixRawHomologyLimitMap K ε hc hs hf p i n ≫
        limMap (Functor.whiskerRight (α f) (H n)) :=
  HomologicalComplex.sequentialCochainConeHomologyLimitMap_naturality (α f) (c i) (c j)
    (negativePrefixRawCoefficientConeMorphism K ε hc hs hf p f) n

/-- **Actual raw homology sequence maps to the native sequential homology Roos sequence.**

For the original cochain Roos sequence at $j$, its degree-$n$ homology short complex
maps to the native sequential-homology Roos short complex with components
$(g_j^n,\chi_j^n,\chi_j^n)$. The first square is the original cone-product equation,
and the second square retains the native identity-minus-bond difference.

Source: derived here. -/
def negativePrefixRawToHomologyRoosMap (j : J) (n : ℤ) :
    (S j).map (H n) ⟶ sequentialLimitShortComplex (T j ⋙ H n) where
  τ₁ := negativePrefixRawHomologyLimitMap K ε hc hs hf p j n
  τ₂ := χ j n
  τ₃ := χ j n
  comm₁₂ := HomologicalComplex.sequentialCochainConeHomologyLimitMap_product (T j) (c j) n
  comm₂₃ := (HomologicalComplex.sequentialCochainProductHomologyComparison_difference (T j) n).symm

end CochainComplex.NegativeCyclic

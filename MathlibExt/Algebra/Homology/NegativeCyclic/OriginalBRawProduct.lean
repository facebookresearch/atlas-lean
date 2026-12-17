/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.RawRoosCoefficientNaturality
public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingHomology
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnOrdinaryNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# The original B map in raw product-cochain homology

Let $C$ be Abelian with countable products. Original closed square-zero mixed cochains
define $N_{p+1}$, its finite-prefix product $P=\prod_NP_N$, and its original inclusion
$L:N_{p+1}\to P$. The original ordinary connecting map
$B_p^n:H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$ gives the raw product map
$b_P^n=H^{n+1}(L)B_p^n:H^{n+2}(K_p)\to H^{n+1}(P)$.

Native shift readers identify this with the actual original B cochain followed by
$L[1]$. Its product readouts, coefficient squares, and zero composites with both the
raw difference and connecting map retain $H^{n+1}(P)$. No exact countable products or
homology-product isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v uJ vJ

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

section Original

variable (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "A" => weightedProductComplex K ε hc hs (p + 1)
local notation "P" => negativePrefixProduct K ε (p + 1) hc hs
local notation "L" => negativePrefixOriginalToProduct K ε (p + 1) hc hs
local notation "D" => negativePrefixDifference K ε (p + 1) hc hs
local notation "c" => negativePrefixCone K ε (p + 1) hc hs
local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "S₁" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)

/-- **Actual original B map into raw prefix-product homology.**

For the original ordinary connecting map and completed inclusion, the map is
$b_P^n=H^{n+1}(L)B_p^n:H^{n+2}(K_p)\to H^{n+1}(P)$. The target is the actual
cochain-product homology, without a product-preservation premise.

Source: derived here. -/
def originalBOrdinaryRawProduct (n : ℤ) :
    (K p).homology (n + 2) ⟶ P.homology (n + 1) :=
  negativeSBIConnecting K p ε hc hs n ≫ HomologicalComplex.homologyMap L (n + 1)

/-- **Native shift readout of the actual B cochain followed by the product inclusion.**

For $B:K_p[2]\to N_{p+1}[1]$ and the original $L:N_{p+1}\to P$, native shift readers
$e_2:H^n(K_p[2])\cong H^{n+2}(K_p)$ and $e_1:H^n(P[1])\cong H^{n+1}(P)$ satisfy
$b_P^ne_2=e_1H^n(L[1]B)$. The equality uses the original B and native shifts.

Source: derived here. -/
@[reassoc]
theorem originalBOrdinaryRawProduct_shift_readout (n : ℤ) :
    ((CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).app (K p)).hom ≫
        originalBOrdinaryRawProduct K ε p hc hs n =
      HomologicalComplex.homologyMap (B ≫ S₁.map L) n ≫
        ((CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).app P).hom := by
  have hL := (CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).hom.naturality L
  dsimp only [originalBOrdinaryRawProduct, negativeSBIConnecting]
  rw [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.homologyMap_comp,
    Category.assoc, hL, ← Category.assoc, originalConnectingMorphism_homologyMap]

/-- **Every original finite prefix retains the ordinary B product readout.**

For the original raw B map and finite-prefix leg $p_N:N_{p+1}\to P_N$,
$H^{n+1}(\pi_N)b_P^n=H^{n+1}(p_N)B_p^n$. Thus the product map has the original
finite B readouts before any inverse-limit comparison.

Source: derived here. -/
@[reassoc]
theorem originalBOrdinaryRawProduct_π (n : ℤ) (N : ℕ) :
    originalBOrdinaryRawProduct K ε p hc hs n ≫
        HomologicalComplex.homologyMap
          (Pi.π (fun N : ℕ => (negativePrefixFunctor K ε (p + 1) hc hs).obj (op N)) N) (n + 1) =
      negativeSBIConnecting K p ε hc hs n ≫
        HomologicalComplex.homologyMap (c.π.app (op N)) (n + 1) := by
  rw [originalBOrdinaryRawProduct, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    negativePrefixOriginalToProduct_π]

/-- **The original B product class is killed by the raw difference.**

For the original raw product map, $H^{n+1}(\Delta)b_P^n=0$. This follows from the
original cone equation $\Delta L=0$ and retains raw product-cochain homology.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalBOrdinaryRawProduct_difference (n : ℤ) :
    originalBOrdinaryRawProduct K ε p hc hs n ≫ HomologicalComplex.homologyMap D (n + 1) = 0 := by
  rw [originalBOrdinaryRawProduct, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    negativePrefixOriginalToProduct_difference, HomologicalComplex.homologyMap_zero,
    CategoryTheory.Limits.comp_zero]

/-- **The original B product class is killed by the raw Roos connecting map.**

For the original raw product map, $\partial^{n+1}b_P^n=0$. The zero equation uses
the explicit weighted-cone lift of the original inclusion through the difference;
it does not assert that $b_P^n$ or the connecting map vanishes.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalBOrdinaryRawProduct_connecting (n : ℤ) :
    originalBOrdinaryRawProduct K ε p hc hs n ≫
        negativePrefixRawConnecting K ε (p + 1) hc hs (n + 1) = 0 := by
  rw [originalBOrdinaryRawProduct, Category.assoc,
    negativePrefixOriginalInclusion_comp_rawConnecting, CategoryTheory.Limits.comp_zero]

end Original

section Coefficients

variable {J : Type uJ} [Category.{vJ} J]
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
local notation "L" j => negativePrefixOriginalToProduct (Kj j) (εj j) (p + 1) (hcj j) (hsj j)
local notation "F" => weightedProductFunctor K ε hc hs hf (p + 1)
local notation "α" f => negativePrefixTowerMap K ε hc hs hf (p + 1) f

/-- **Arbitrary coefficient naturality of the original ordinary B product map.**

For an actual mixed coefficient map $f:i\to j$, the raw product square is
$H^{n+1}(P\alpha_f)b_{P,i}^n=b_{P,j}^nH^{n+2}(K_p(f))$. It is obtained from the
original ordinary B square and original Roos inclusion square, without an Iso premise.

Source: derived here. -/
@[reassoc]
theorem originalBOrdinaryRawProduct_naturality {i j : J} (f : i ⟶ j) (n : ℤ) :
    originalBOrdinaryRawProduct (Kj i) (εj i) p (hcj i) (hsj i) n ≫
        HomologicalComplex.homologyMap (sequentialProductMap (α f)) (n + 1) =
      HomologicalComplex.homologyMap ((K p).map f) (n + 2) ≫
        originalBOrdinaryRawProduct (Kj j) (εj j) p (hcj j) (hsj j) n := by
  have hL : HomologicalComplex.homologyMap (L i) (n + 1) ≫
      HomologicalComplex.homologyMap (sequentialProductMap (α f)) (n + 1) =
      HomologicalComplex.homologyMap (F.map f) (n + 1) ≫
        HomologicalComplex.homologyMap (L j) (n + 1) := by
    have h := congrArg (fun g => HomologicalComplex.homologyMap g (n + 1))
      (negativePrefixRawCoefficientMap K ε hc hs hf (p + 1) f).comm₁₂
    simpa only [HomologicalComplex.homologyMap_comp] using h.symm
  have hB := negativeSBIConnecting_naturality (Kj i) (Kj j) p (εj i) (εj j)
    (fun w => (K w).map f) (hcj i) (hsj i) (hcj j) (hsj j)
    (fun w a b h => hf w i j f a b h) n
  dsimp only [originalBOrdinaryRawProduct]
  calc
    (negativeSBIConnecting (Kj i) p (εj i) (hcj i) (hsj i) n ≫
        HomologicalComplex.homologyMap (L i) (n + 1)) ≫
        HomologicalComplex.homologyMap (sequentialProductMap (α f)) (n + 1) =
      negativeSBIConnecting (Kj i) p (εj i) (hcj i) (hsj i) n ≫
        (HomologicalComplex.homologyMap (F.map f) (n + 1) ≫
          HomologicalComplex.homologyMap (L j) (n + 1)) := by
            rw [Category.assoc, hL]
    _ = (HomologicalComplex.homologyMap ((K p).map f) (n + 2) ≫
        negativeSBIConnecting (Kj j) p (εj j) (hcj j) (hsj j) n) ≫
        HomologicalComplex.homologyMap (L j) (n + 1) := by
      simpa only [Category.assoc] using congrArg
        (fun g => g ≫ HomologicalComplex.homologyMap (L j) (n + 1)) hB
    _ = _ := Category.assoc _ _ _

end Coefficients

end CochainComplex.NegativeCyclic

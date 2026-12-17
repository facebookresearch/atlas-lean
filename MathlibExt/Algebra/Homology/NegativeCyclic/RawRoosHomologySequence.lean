/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixRoosOriginal
public import MathlibExt.Algebra.Homology.SequentialCochainRawHomologyProducts
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConeDifferenceLift
public import Mathlib.Algebra.Homology.HomologySequence
meta import Lean.Elab.Tactic.Omega

/-!
# The raw original negative-cyclic Roos long exact sequence

Let $C$ be Abelian with countable products and let original closed square-zero mixed
cochains define $N_p$. Write $P_N$ for its actual finite prefixes, $P=\prod_NP_N$,
$L:N_p\to P$ for the original completed inclusion, and
$\Delta:P\to P$ for the identity-minus-restriction difference.

The original graded prefix sections make the cochain sequence
$0\to N_p\xrightarrow{L}P\xrightarrow{\Delta}P\to0$ short exact. Its native homology
sequence consequently retains $H^n(P)$ and has the original connecting map
$\partial^n:H^n(P)\to H^{n+1}(N_p)$. No exact countable products or identification
$H^n(P)\cong\prod_NH^n(P_N)$ is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "N" => weightedProductComplex K ε hc hs p
local notation "P" => negativePrefixProduct K ε p hc hs
local notation "L" => negativePrefixOriginalToProduct K ε p hc hs
local notation "D" => negativePrefixDifference K ε p hc hs
local notation "S" => negativePrefixOriginalRoos K ε p hc hs
local notation "hS" => negativePrefixOriginalRoos_shortExact K ε p hc hs

/-- **Actual connecting map of the raw original negative-cyclic Roos sequence.**

For the original cochain short exact sequence $0\to N_p\to P\to P\to0$, the native
connecting map is $\partial^n:H^n(P)\to H^{n+1}(N_p)$. The cochain difference retains
its original identity-minus-restriction sign and raw product object.

Source: derived here. -/
def negativePrefixRawConnecting (n : ℤ) : P.homology n ⟶ N.homology (n + 1) :=
  hS.δ n (n + 1) rfl

/-- **The raw connecting map is killed by the original completed inclusion.**

For the native raw connecting map and original completed inclusion,
$H^{n+1}(L)\partial^n=0$. This is a relation in the actual raw product-cochain
homology, without replacing that object by a product of homology objects.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawConnecting_comp_inclusion (n : ℤ) :
    negativePrefixRawConnecting K ε p hc hs n ≫ HomologicalComplex.homologyMap L (n + 1) = 0 :=
  hS.δ_comp n (n + 1) rfl

/-- **The original difference is killed by the raw connecting map.**

For the actual identity-minus-restriction difference,
$\partial^nH^n(\Delta)=0$. Both maps belong to the same original Roos cochain
sequence and use its native connecting convention.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixDifference_comp_rawConnecting (n : ℤ) :
    HomologicalComplex.homologyMap D n ≫ negativePrefixRawConnecting K ε p hc hs n = 0 :=
  hS.comp_δ n (n + 1) rfl

/-- **The original completed inclusion has an actual cochain lift through the difference.**

For the original prefix cone, the maps $-Np_N$ define
$R:N_p\to P$ with $\Delta R=L$. The equality uses the same original cone legs and
the identity-minus-restriction difference; no product-exactness hypothesis is needed.

Source: derived here. -/
@[reassoc]
theorem negativePrefixOriginalConeDifferenceLift :
    sequentialConeDifferenceLift (negativePrefixFunctor K ε p hc hs)
        (negativePrefixCone K ε p hc hs) ≫ D = L :=
  sequentialConeDifferenceLift_comp_difference _ _

/-- **The raw connecting map kills the original completed product inclusion.**

For the actual completed inclusion and raw connecting map,
$\partial^nH^n(L)=0$. This follows from the explicit original lift
$L=\Delta R$, and does not make the whole raw connecting map or Roos term vanish.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixOriginalInclusion_comp_rawConnecting (n : ℤ) :
    HomologicalComplex.homologyMap L n ≫ negativePrefixRawConnecting K ε p hc hs n = 0 := by
  rw [← negativePrefixOriginalConeDifferenceLift K ε p hc hs,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    negativePrefixDifference_comp_rawConnecting, CategoryTheory.Limits.comp_zero]

/-- **Exactness at the first raw product-homology object.**

For the original Roos sequence, $H^n(N_p)\xrightarrow{H^n(L)}H^n(P)
\xrightarrow{H^n(\Delta)}H^n(P)$ is exact in every integer degree. Its middle
object remains the homology of the actual cochain product.

Source: derived here. -/
theorem negativePrefixRawHomology_exact (n : ℤ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap L n) (HomologicalComplex.homologyMap D n)
      (by rw [← HomologicalComplex.homologyMap_comp,
        negativePrefixOriginalToProduct_difference, HomologicalComplex.homologyMap_zero])).Exact :=
  hS.homology_exact₂ n

/-- **Exactness at the second raw product-homology object.**

For the original native connecting map, the sequence
$H^n(P)\xrightarrow{H^n(\Delta)}H^n(P)\xrightarrow{\partial^n}H^{n+1}(N_p)$
is exact. No surjectivity or homology-product comparison is imposed on either term.

Source: derived here. -/
theorem negativePrefixDifference_rawConnecting_exact (n : ℤ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap D n)
      (negativePrefixRawConnecting K ε p hc hs n)
      (negativePrefixDifference_comp_rawConnecting K ε p hc hs n)).Exact :=
  hS.homology_exact₃ n (n + 1) rfl

/-- **Exactness at the original completed negative-cyclic homology object.**

For the actual completed product, the sequence
$H^n(P)\xrightarrow{\partial^n}H^{n+1}(N_p)\xrightarrow{H^{n+1}(L)}H^{n+1}(P)$
is exact. The statement retains the original completed model and raw product object.

Source: derived here. -/
theorem negativePrefixRawConnecting_inclusion_exact (n : ℤ) :
    (ShortComplex.mk (negativePrefixRawConnecting K ε p hc hs n)
      (HomologicalComplex.homologyMap L (n + 1))
      (negativePrefixRawConnecting_comp_inclusion K ε p hc hs n)).Exact :=
  hS.homology_exact₁ n (n + 1) rfl

/-- **Native cycle and opcycle readout of the original raw connecting map.**

For $x:X\to H^n(P)$, $y:X\to\operatorname{OpCyc}^n(P)$, and
$z:X\to Z^{n+1}(N_p)$, assume their original native squares identify $y$ with $x$
under the difference and identify its differential with $z$ under the completed inclusion.
Then $\partial^nx=[z]$. All cycle and opcycle objects are those of the original complexes.

Source: derived here. -/
theorem negativePrefixRawConnecting_cycle_readout (n : ℤ) {X : C}
    (x : X ⟶ P.homology n) (y : X ⟶ P.opcycles n) (z : X ⟶ N.cycles (n + 1))
    (hy : y ≫ HomologicalComplex.opcyclesMap D n = x ≫ P.homologyι n)
    (hz : z ≫ HomologicalComplex.cyclesMap L (n + 1) = y ≫ P.opcyclesToCycles n (n + 1)) :
    x ≫ negativePrefixRawConnecting K ε p hc hs n = z ≫ N.homologyπ (n + 1) :=
  hS.δ_eq' n (n + 1) rfl x y z hy hz

/-- **Canonical raw product-homology comparison for original negative-cyclic prefixes.**

For $P=\prod_NP_N$, the actual native comparison is
$\chi_p^n:H^n(P)\to\prod_NH^n(P_N)$. It is a map with original projection
readouts, without a product-preservation or exactness premise.

Source: derived here. -/
def negativePrefixRawHomologyComparison (n : ℤ) : P.homology n ⟶
    sequentialProduct (negativePrefixFunctor K ε p hc hs ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) :=
  HomologicalComplex.sequentialCochainProductHomologyComparison
    (negativePrefixFunctor K ε p hc hs) n

end CochainComplex.NegativeCyclic

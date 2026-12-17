/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.RawRoosHomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Exact
meta import Lean.Elab.Tactic.Omega

/-!
# Raw Roos cokernels and the two original negative-cyclic limit obstructions

Let $C$ be Abelian with countable products. For the original finite-prefix tower of
$N_p$, put $P=\prod_NP_N$, $D_H^n=H^n(\Delta)$, and
$C_n=\operatorname{coker}(D_H^n)$. The raw Roos connecting map induces a monomorphism
$\bar\partial_n:C_n\to H^{n+1}(N_p)$ whose image has zero original homology-limit map.

The native product-homology comparison gives an actual map
$C_n\to\varprojlim{}^1H^n(P_N)$; it is not assumed to be an isomorphism. For the
original cone map $g_n:H^n(N_p)\to\varprojlim H^n(P_N)$, the completed inclusion
induces $\ker(g_n)\to\ker(\chi_p^n)$. These maps preserve the raw cokernel, the
original completed complex, and both potential comparison obstructions without exact
countable products or vanishing premises.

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
local notation "T" => negativePrefixFunctor K ε p hc hs
local notation "c" => negativePrefixCone K ε p hc hs
local notation "L" => negativePrefixOriginalToProduct K ε p hc hs
local notation "D" => negativePrefixDifference K ε p hc hs
local notation "κ" n => negativePrefixRawConnecting K ε p hc hs n
local notation "χ" n => negativePrefixRawHomologyComparison K ε p hc hs n
local notation "H" n => HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
local notation "g" n => HomologicalComplex.sequentialCochainConeHomologyLimitMap T c n

local instance negativeRawObstructionHomologyLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- **Actual raw product-homology Roos cokernel.**

For the original identity-minus-restriction difference, define
$C_n=\operatorname{coker}(H^n(\Delta))$. This object retains the homology of the actual
cochain product, without identifying it with the native homology-tower Roos cokernel.

Source: derived here. -/
abbrev negativePrefixRawCokernel (n : ℤ) : C :=
  cokernel (HomologicalComplex.homologyMap D n)

/-- **Actual raw connecting map descended to its original cokernel.**

For the original raw connecting map $\partial^n$, the relation
$\partial^nH^n(\Delta)=0$ induces $\bar\partial_n:C_n\to H^{n+1}(N_p)$. The
construction uses the native cokernel of the same raw homology difference.

Source: derived here. -/
def negativePrefixRawCokernelToCohomology (n : ℤ) :
    negativePrefixRawCokernel K ε p hc hs n ⟶ N.homology (n + 1) :=
  cokernel.desc (HomologicalComplex.homologyMap D n) (κ n)
    (negativePrefixDifference_comp_rawConnecting K ε p hc hs n)

/-- **Original projection readout of the descended raw connecting map.**

For $\bar\partial_n$, the original cokernel projection satisfies
$\bar\partial_n\pi_{D_H}=\partial^n$. The actual raw connecting map is retained.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawCokernelToCohomology_π (n : ℤ) :
    cokernel.π (HomologicalComplex.homologyMap D n) ≫
        negativePrefixRawCokernelToCohomology K ε p hc hs n = κ n :=
  cokernel.π_desc _ _ _

/-- **Monicity of the actual descended raw connecting map.**

For the original raw long exact sequence, exactness of
$H^n(P)\to H^n(P)\to H^{n+1}(N_p)$ makes
$\bar\partial_n:C_n\to H^{n+1}(N_p)$ monic. This is a statement about the raw cokernel.

Source: derived here. -/
theorem negativePrefixRawCokernelToCohomology_mono (n : ℤ) :
    Mono (negativePrefixRawCokernelToCohomology K ε p hc hs n) := by
  let S := ShortComplex.mk (HomologicalComplex.homologyMap D n) (κ n)
    (negativePrefixDifference_comp_rawConnecting K ε p hc hs n)
  have hS : S.Exact := negativePrefixDifference_rawConnecting_exact K ε p hc hs n
  exact (S.exact_iff_mono_cokernel_desc).1 hS

/-- **Actual raw-cokernel map to the native sequential homology Roos term.**

For the original comparison $\chi_p^n$, its difference square induces
$C_n\to\varprojlim{}^1H^n(P_N)$. This is an actual cokernel map; neither its
monicity, epimorphy, nor invertibility is a premise.

Source: derived here. -/
def negativePrefixRawCokernelComparison (n : ℤ) :
    negativePrefixRawCokernel K ε p hc hs n ⟶ sequentialLimOne (T ⋙ H n) :=
  cokernel.map (HomologicalComplex.homologyMap D n) (sequentialDifference (T ⋙ H n))
    (χ n) (χ n)
    (HomologicalComplex.sequentialCochainProductHomologyComparison_difference T n)

/-- **Original projection square of the raw-cokernel comparison.**

For the actual raw-cokernel comparison $q_n$, the original projections satisfy
$q_n\pi_{D_H}=\pi_{D_{H(T)}}\chi_p^n$. All maps remain the original raw comparison
and native sequential Roos projections.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawCokernelComparison_π (n : ℤ) :
    cokernel.π (HomologicalComplex.homologyMap D n) ≫
        negativePrefixRawCokernelComparison K ε p hc hs n =
      χ n ≫ sequentialLimOneπ (T ⋙ H n) := by
  dsimp only [negativePrefixRawCokernelComparison, sequentialLimOneπ, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- **Raw connecting classes have zero original homology-limit image.**

For the original cone map $g_{n+1}$, every raw connecting class satisfies
$g_{n+1}\partial^n=0$. Each original finite prefix kills that class because
$H^{n+1}(L)\partial^n=0$ in the same raw long exact sequence.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawConnecting_limit_zero (n : ℤ) : κ n ≫ g (n + 1) = 0 := by
  apply limit.hom_ext
  rintro ⟨M⟩
  rw [Category.assoc, HomologicalComplex.sequentialCochainConeHomologyLimitMap_π]
  have hπ : HomologicalComplex.homologyMap L (n + 1) ≫
      HomologicalComplex.homologyMap (Pi.π (fun M : ℕ => T.obj (op M)) M) (n + 1) =
      HomologicalComplex.homologyMap (c.π.app (op M)) (n + 1) := by
    rw [← HomologicalComplex.homologyMap_comp, negativePrefixOriginalToProduct_π]
  rw [← hπ, ← Category.assoc, negativePrefixRawConnecting_comp_inclusion,
    CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.zero_comp]

/-- **The descended raw connecting map retains zero original limit image.**

For $\bar\partial_n:C_n\to H^{n+1}(N_p)$, the actual cone map satisfies
$g_{n+1}\bar\partial_n=0$. This follows from the original cokernel projection and
native raw connecting relation, without a vanishing assumption on $C_n$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawCokernelToCohomology_limit_zero (n : ℤ) :
    negativePrefixRawCokernelToCohomology K ε p hc hs n ≫ g (n + 1) = 0 := by
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap D n))).1
  rw [CategoryTheory.Limits.comp_zero, ← Category.assoc,
    negativePrefixRawCokernelToCohomology_π, negativePrefixRawConnecting_limit_zero]

/-- **Actual raw-cokernel inclusion into the original limit-map kernel.**

For the original cone map, the descended connecting map induces
$C_n\to\ker(g_{n+1})$. Its composite with the kernel inclusion is
$\bar\partial_n$, so the original completed cohomology map is retained.

Source: derived here. -/
def negativePrefixRawCokernelToKernel (n : ℤ) :
    negativePrefixRawCokernel K ε p hc hs n ⟶ kernel (g (n + 1)) :=
  kernel.lift (g (n + 1)) (negativePrefixRawCokernelToCohomology K ε p hc hs n)
    (negativePrefixRawCokernelToCohomology_limit_zero K ε p hc hs n)

/-- **Original kernel-inclusion readout of the raw-cokernel map.**

For the actual map $C_n\to\ker(g_{n+1})$, composing with the native kernel inclusion
gives exactly $\bar\partial_n:C_n\to H^{n+1}(N_p)$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawCokernelToKernel_ι (n : ℤ) :
    negativePrefixRawCokernelToKernel K ε p hc hs n ≫ kernel.ι (g (n + 1)) =
      negativePrefixRawCokernelToCohomology K ε p hc hs n :=
  kernel.lift_ι _ _ _

/-- **The original completed inclusion detects the remaining product-comparison kernel.**

For $g_n:H^n(N_p)\to\varprojlim H^n(P_N)$, the original completed inclusion induces
$r_n:\ker(g_n)\to\ker(\chi_p^n)$. The equation $L_Hg_n=\chi_p^nH^n(L)$ supplies
the native kernel test, preserving the actual raw product comparison.

Source: derived here. -/
def negativePrefixRawKernelComparison (n : ℤ) : kernel (g n) ⟶ kernel (χ n) :=
  kernel.lift (χ n) (kernel.ι (g n) ≫ HomologicalComplex.homologyMap L n) (by
    rw [Category.assoc, ← HomologicalComplex.sequentialCochainConeHomologyLimitMap_product T c n,
      ← Category.assoc, kernel.condition, CategoryTheory.Limits.zero_comp])

/-- **Original completed-inclusion readout of the kernel comparison.**

For $r_n:\ker(g_n)\to\ker(\chi_p^n)$, its composite with the product-comparison
kernel inclusion equals $H^n(L)\iota_{g_n}$. No comparison-map epimorphy is imposed.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixRawKernelComparison_ι (n : ℤ) :
    negativePrefixRawKernelComparison K ε p hc hs n ≫ kernel.ι (χ n) =
      kernel.ι (g n) ≫ HomologicalComplex.homologyMap L n :=
  kernel.lift_ι _ _ _

end CochainComplex.NegativeCyclic

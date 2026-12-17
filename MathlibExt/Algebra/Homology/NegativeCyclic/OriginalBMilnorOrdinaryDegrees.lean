/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBMilnorReadout
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnOrdinarySBI
meta import Lean.Elab.Tactic.Omega

/-!
# Ordinary-degree B into the original negative-cyclic Milnor limit

Native homology-shift readers identify the actual B cochain map
$H^n(K_p[2])\to H^n(N_{p+1}[1])$ with the ordinary map
$H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$. The target native Milnor right map
then retains the original unshifted finite-prefix projections.

Every coordinate is the ordinary cohomology of the original B-prefix
map, through native shift readers. No homology-limit comparison or
derived-limit vanishing is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "Q" => (negativeColumnSequence K p ε hc hs).X₃
local notation "A" => weightedProductComplex K ε hc hs (p + 1)
local notation "T" => negativePrefixFunctor K ε (p + 1) hc hs
local notation "c" => negativePrefixCone K ε (p + 1) hc hs
local notation "lc" => negativePrefixConeIsLimit K ε (p + 1) hc hs
local notation "s" => negativePrefixDegreeSection K ε (p + 1) hc hs
local notation "sh" => negativePrefixDegreeSection_comp K ε (p + 1) hc hs
local notation "B" => originalConnectingMorphism K p ε hc hs

local instance originalBOrdinaryHomologyLimit (U : ℕᵒᵖ ⥤ C) : HasLimit U :=
  hasLimit_of_sequential_product_and_kernel U

local instance originalBOrdinaryPrefixLimit : HasLimit T :=
  negativePrefixHasLimit K ε (p + 1) hc hs

/-- **Actual ordinary-degree original B cohomology map.**

For original mixed cochains over an Abelian category with exact countable
products, let $B:K_p[2]\to N_{p+1}[1]$ be the actual original cochain map.
Native shift readers define
$B_{\mathrm{ord}}^n:H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$ from $H^n(B)$.

Source: derived here. -/
def originalBOrdinaryHomology (n : ℤ) :
    (K p).homology (n + 2) ⟶ A.homology (n + 1) :=
  ((CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).app (K p)).inv ≫
    HomologicalComplex.homologyMap B n ≫
    ((CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).app A).hom

/-- **Actual original B cohomology agrees with the ordinary SBI connecting map.**

For the original completed column sequence, the actual cochain B map in
ordinary degrees equals the same native SBI connecting morphism:
$B_{\mathrm{ord}}^n=B_p^n:H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$.

Source: derived here. -/
theorem originalBOrdinaryHomology_eq_SBI (n : ℤ) :
    originalBOrdinaryHomology K ε p hc hs n = negativeSBIConnecting K p ε hc hs n := by
  rw [originalBOrdinaryHomology, originalConnectingMorphism_homologyMap]
  rfl

/-- **Actual ordinary-degree B map into the original Milnor inverse limit.**

For the original ordinary B map and original negative-cyclic prefixes
$P_N$ of $N_{p+1}$, let $g_{n+1}:H^{n+1}(N_{p+1})\to\lim H^{n+1}(P_N)$
be the native Milnor right map. Their actual composite is
$G_{\mathrm{ord}}^n=g_{n+1}B_{\mathrm{ord}}^n$.

Source: derived here. -/
def originalBOrdinaryMilnorLimit (n : ℤ) :
    (K p).homology (n + 2) ⟶ limit (HomologicalComplex.sequentialCochainHomologyTower T (n + 1)) :=
  originalBOrdinaryHomology K ε p hc hs n ≫
    (HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc (n + 1)).g

/-- **Actual ordinary B prefix-readout map.**

For the original B cochain and original prefix projection $p_N:N_{p+1}\to P_N$,
native shift readers give
$b_N^n:H^{n+2}(K_p)\to H^{n+1}(P_N)$ from the actual finite map $B_N=p_N[1]B$.

Source: derived here. -/
def originalBOrdinaryPrefixHomology (n : ℤ) (N : ℕ) :
    (K p).homology (n + 2) ⟶ (T.obj (op N)).homology (n + 1) :=
  ((CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).app (K p)).inv ≫
    HomologicalComplex.homologyMap (originalBPrefixComponent K ε p hc hs N) n ≫
    ((CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).app (T.obj (op N))).hom

/-- **Actual finite-prefix readout of ordinary B and the original Milnor map.**

For the original ordinary B/Milnor map and every original prefix $N$,
the exact coordinate formula is
$\operatorname{ev}_NG_{\mathrm{ord}}^n=b_N^n$.
All maps are the same original cochain B, prefix and native shift readers.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalBOrdinaryMilnorLimit_π (n : ℤ) (N : ℕ) :
    originalBOrdinaryMilnorLimit K ε p hc hs n ≫
      limit.π (HomologicalComplex.sequentialCochainHomologyTower T (n + 1)) (op N) =
    originalBOrdinaryPrefixHomology K ε p hc hs n N := by
  rw [originalBOrdinaryMilnorLimit, Category.assoc,
    HomologicalComplex.sequentialCochainMilnorOriginal_g_π]
  have hn := (CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).hom.naturality
    (c.π.app (op N))
  change HomologicalComplex.homologyMap
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map (c.π.app (op N))) n ≫
      ((CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).app (T.obj (op N))).hom =
    ((CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)).app A).hom ≫
      HomologicalComplex.homologyMap (c.π.app (op N)) (n + 1) at hn
  simp only [originalBOrdinaryHomology, originalBOrdinaryPrefixHomology, Category.assoc]
  rw [← hn, ← HomologicalComplex.homologyMap_comp_assoc]
  rfl

end CochainComplex.NegativeCyclic

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnConnecting
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Ordinary-degree maps of the completed negative-cyclic SBI sequence

Let $C$ be Abelian with countable products. Original closed square-zero
mixed cochains give $N_p^i=\prod_{a\ge0}K_{p+a}^{i-2a}$. The actual
column sequence $N_{p+1}\to N_p[2]\to K_p[2]$ has a native homology
sequence. Native homology-shift comparisons identify its three maps with
$H^n(N_{p+1})\to H^{n+2}(N_p)\to H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$.

All three exact rows are obtained from the same original column sequence;
no connective bound or homology-comparison isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "N" q => weightedProductComplex K ε hc hs q
local notation "S" => negativeColumnSequence K p ε hc hs
local notation "e" n Z => (CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).app Z

/-- **Original column map in ordinary cohomological degrees.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, let $N_p$ be the completed weighted complex.
The map $S_p^n:H^n(N_{p+1})\to H^{n+2}(N_p)$ is induced by the original
column insertion and the native homology-shift comparison.

Source: derived here. -/
def negativeSBIColumn (n : ℤ) : (N (p + 1)).homology n ⟶ (N p).homology (n + 2) :=
  HomologicalComplex.homologyMap S.f n ≫ (e n (N p)).hom

/-- **Original initial-weight projection in ordinary degrees.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, let $\pi_p:N_p\to K_p$ be the initial projection.
The map $I_p^n:H^{n+2}(N_p)\to H^{n+2}(K_p)$ is exactly $H^{n+2}(\pi_p)$.

Source: derived here. -/
def negativeSBIProjection (n : ℤ) : (N p).homology (n + 2) ⟶ (K p).homology (n + 2) :=
  HomologicalComplex.homologyMap (weightedProjection K ε hc hs p) (n + 2)

/-- **Original connecting map in ordinary cohomological degrees.**

For the original completed column sequence over an Abelian category with
countable products, the map $B_p^n:H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$
is the inverse native shift reader followed by the actual connecting map.

Source: derived here. -/
def negativeSBIConnecting (n : ℤ) :
    (K p).homology (n + 2) ⟶ (N (p + 1)).homology (n + 1) :=
  (e n (K p)).inv ≫ negativeColumnConnecting K p ε hc hs n (n + 1) rfl

/-- **Native forward shift square for the original initial projection.**

For the original $\pi_p:N_p\to K_p$, let
$e_Z^n:H^n(Z[2])\cong H^{n+2}(Z)$ be the native shift reader.
Then $e_{K_p}^nH^n(\pi_p[2])=H^{n+2}(\pi_p)e_{N_p}^n$.

Source: derived here. -/
@[reassoc]
theorem negativeColumnShift_projection (n : ℤ) :
    HomologicalComplex.homologyMap S.g n ≫ (e n (K p)).hom =
      (e n (N p)).hom ≫ negativeSBIProjection K p ε hc hs n := by
  exact (CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).hom.naturality
    (weightedProjection K ε hc hs p)

/-- **Native inverse shift square for the original initial projection.**

For the original $\pi_p:N_p\to K_p$ and native shift readers $e_Z^n$,
the inverse square is
$(e_{K_p}^n)^{-1}H^{n+2}(\pi_p)=H^n(\pi_p[2])(e_{N_p}^n)^{-1}$.

Source: derived here. -/
@[reassoc]
theorem negativeColumnShift_projection_inv (n : ℤ) :
    negativeSBIProjection K p ε hc hs n ≫ (e n (K p)).inv =
      (e n (N p)).inv ≫ HomologicalComplex.homologyMap S.g n := by
  exact (CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).inv.naturality
    (weightedProjection K ε hc hs p)

/-- **Zero composition of the original column and projection maps.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, $I_p^nS_p^n=0$ in every integer degree $n$.
These are the original column and initial-weight maps in ordinary degrees.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeSBIColumn_projection (n : ℤ) :
    negativeSBIColumn K p ε hc hs n ≫ negativeSBIProjection K p ε hc hs n = 0 := by
  simp only [negativeSBIColumn, Category.assoc]
  rw [← negativeColumnShift_projection, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero,
    CategoryTheory.Limits.zero_comp]

/-- **Zero composition of the original projection and connecting maps.**

For the same original completed column sequence over an Abelian category
with countable products, $B_p^nI_p^n=0$ for every $n\in\mathbb Z$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeSBIProjection_connecting (n : ℤ) :
    negativeSBIProjection K p ε hc hs n ≫ negativeSBIConnecting K p ε hc hs n = 0 := by
  rw [negativeSBIConnecting, ← Category.assoc, negativeColumnShift_projection_inv,
    Category.assoc, negativeColumnProjection_comp_connecting, CategoryTheory.Limits.comp_zero]

/-- **Zero composition of the original connecting and next column maps.**

For the same original completed column sequence over an Abelian category
with countable products, $S_p^{n+1}B_p^n=0$ for every $n\in\mathbb Z$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeSBIConnecting_column (n : ℤ) :
    negativeSBIConnecting K p ε hc hs n ≫ negativeSBIColumn K p ε hc hs (n + 1) = 0 := by
  simp only [negativeSBIConnecting, negativeSBIColumn, Category.assoc,
    negativeColumnConnecting_comp_assoc, CategoryTheory.Limits.comp_zero]

/-- **Original ordinary-degree column–projection row.**

For original mixed cochains over an Abelian category with countable
products, this is the actual short complex
$H^n(N_{p+1})\xrightarrow{S_p^n}H^{n+2}(N_p)\xrightarrow{I_p^n}H^{n+2}(K_p)$.

Source: derived here. -/
def negativeSBIRow₁ (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (negativeSBIColumn K p ε hc hs n) (negativeSBIProjection K p ε hc hs n)
    (negativeSBIColumn_projection K p ε hc hs n)

/-- **Original ordinary-degree projection–connecting row.**

For the original completed column sequence over an Abelian category with
countable products, this is
$H^{n+2}(N_p)\xrightarrow{I_p^n}H^{n+2}(K_p)\xrightarrow{B_p^n}H^{n+1}(N_{p+1})$.

Source: derived here. -/
def negativeSBIRow₂ (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (negativeSBIProjection K p ε hc hs n) (negativeSBIConnecting K p ε hc hs n)
    (negativeSBIProjection_connecting K p ε hc hs n)

/-- **Original ordinary-degree connecting–column row.**

For the original completed column sequence over an Abelian category with
countable products, this is
$H^{n+2}(K_p)\xrightarrow{B_p^n}H^{n+1}(N_{p+1})\xrightarrow{S_p^{n+1}}H^{n+3}(N_p)$.

Source: derived here. -/
def negativeSBIRow₃ (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (negativeSBIConnecting K p ε hc hs n)
    (negativeSBIColumn K p ε hc hs (n + 1)) (negativeSBIConnecting_column K p ε hc hs n)

/-- **Earned shift comparison for the original column–projection row.**

For the original column sequence $S_p$, its degree-$n$ homology row is
isomorphic to the ordinary row $(S_p^n,I_p^n)$ through the actual native
shift readers $e_{N_p}^n,e_{K_p}^n$ and the identity on $H^n(N_{p+1})$.

Source: derived here. -/
def negativeSBIRow₁Iso (n : ℤ) :
    S.map (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) ≅
      negativeSBIRow₁ K p ε hc hs n := by
  refine ShortComplex.isoMk (Iso.refl _) (e n (N p)) (e n (K p)) ?_ ?_
  · change 𝟙 _ ≫ (HomologicalComplex.homologyMap S.f n ≫ (e n (N p)).hom) = _
    exact Category.id_comp _
  · exact (negativeColumnShift_projection K p ε hc hs n).symm

/-- **Earned shift comparison for the original projection–connecting row.**

For the original column sequence $S_p$, the native exact row before its
connecting map is isomorphic to $(I_p^n,B_p^n)$ through
$e_{N_p}^n,e_{K_p}^n$ and the identity on $H^{n+1}(N_{p+1})$.

Source: derived here. -/
def negativeSBIRow₂Iso (n : ℤ) :
    ShortComplex.mk (HomologicalComplex.homologyMap S.g n)
      (negativeColumnConnecting K p ε hc hs n (n + 1) rfl)
      (negativeColumnProjection_comp_connecting K p ε hc hs n (n + 1) rfl) ≅
    negativeSBIRow₂ K p ε hc hs n := by
  refine ShortComplex.isoMk (e n (N p)) (e n (K p)) (Iso.refl _) ?_ ?_
  · exact (negativeColumnShift_projection K p ε hc hs n).symm
  · simp only [negativeSBIRow₂, negativeSBIConnecting, Category.assoc,
      Iso.hom_inv_id_assoc, Category.comp_id]

/-- **Earned shift comparison for the original connecting–column row.**

For the original column sequence $S_p$, the native exact row after its
connecting map is isomorphic to $(B_p^n,S_p^{n+1})$ through
$e_{K_p}^n$, identity on $H^{n+1}(N_{p+1})$, and $e_{N_p}^{n+1}$.

Source: derived here. -/
def negativeSBIRow₃Iso (n : ℤ) :
    ShortComplex.mk (negativeColumnConnecting K p ε hc hs n (n + 1) rfl)
      (HomologicalComplex.homologyMap S.f (n + 1))
      (negativeColumnConnecting_comp K p ε hc hs n (n + 1) rfl) ≅
    negativeSBIRow₃ K p ε hc hs n := by
  refine ShortComplex.isoMk (e n (K p)) (Iso.refl _) (e (n + 1) (N p)) ?_ ?_
  · simp only [negativeSBIRow₃, negativeSBIConnecting, Category.assoc,
      Iso.hom_inv_id_assoc, Category.comp_id]
  · change 𝟙 _ ≫ (HomologicalComplex.homologyMap S.f (n + 1) ≫
      (e (n + 1) (N p)).hom) = _
    exact Category.id_comp _

/-- **Exactness of the original ordinary column–projection row.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, $(S_p^n,I_p^n)$ is exact for every integer $n$.

Source: derived here. -/
theorem negativeSBIRow₁_exact (n : ℤ) : (negativeSBIRow₁ K p ε hc hs n).Exact :=
  ShortComplex.exact_of_iso (negativeSBIRow₁Iso K p ε hc hs n).symm
    (negativeColumn_homology_exact₂ K p ε hc hs n)

/-- **Exactness of the original ordinary projection–connecting row.**

For the original completed column sequence over an Abelian category with
countable products, $(I_p^n,B_p^n)$ is exact for every integer $n$.

Source: derived here. -/
theorem negativeSBIRow₂_exact (n : ℤ) : (negativeSBIRow₂ K p ε hc hs n).Exact :=
  ShortComplex.exact_of_iso (negativeSBIRow₂Iso K p ε hc hs n).symm
    (negativeColumn_homology_exact₃ K p ε hc hs n (n + 1) rfl)

/-- **Exactness of the original ordinary connecting–column row.**

For the original completed column sequence over an Abelian category with
countable products, $(B_p^n,S_p^{n+1})$ is exact for every integer $n$.

Source: derived here. -/
theorem negativeSBIRow₃_exact (n : ℤ) : (negativeSBIRow₃ K p ε hc hs n).Exact :=
  ShortComplex.exact_of_iso (negativeSBIRow₃Iso K p ε hc hs n).symm
    (negativeColumn_homology_exact₁ K p ε hc hs n (n + 1) rfl)

end CochainComplex.NegativeCyclic

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnOrdinarySBI
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnNaturality

/-!
# Original coefficient squares in the ordinary negative-cyclic SBI sequence

Let $C$ be Abelian with countable products. Compatible maps $f_w:K_w\to L_w$
of original closed square-zero graded mixed cochains induce the original
product maps $m_q:N_q(K)\to N_q(L)$. The ordinary-degree column, initial
projection and connecting maps commute with these same coefficients.

The two native shift-reader squares and native connecting-map naturality
prove the diagrams. No coefficient map is required to be invertible.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K L : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (η : ∀ w : ℤ, Cochain (L w) (L (w + 1)) (-1))
  (f : ∀ w : ℤ, K w ⟶ L w)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
  (hs' : ∀ w : ℤ,
    (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)

local notation "M" q => weightedProductComplexMap K L ε η f hc hs hc' hs' hf q
local notation "NK" q => weightedProductComplex K ε hc hs q
local notation "NL" q => weightedProductComplex L η hc' hs' q
local notation "e" n Z => (CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).app Z
local notation "S₂" => CochainComplex.shiftFunctor C (2 : ℤ)

/-- **Original forward shift-reader coefficient square.**

For an Abelian category $C$ with countable products and compatible
original mixed-cochain maps, let $m_p:N_p(K)\to N_p(L)$ be the product map
and $e_Z^n:H^n(Z[2])\cong H^{n+2}(Z)$ the native shift reader.
Then $e_{N_p(L)}^nH^n(m_p[2])=H^{n+2}(m_p)e_{N_p(K)}^n$.

Source: derived here. -/
@[reassoc]
theorem negativeSBIShift_coefficient (n : ℤ) :
    HomologicalComplex.homologyMap (S₂.map (M p)) n ≫ (e n (NL p)).hom =
      (e n (NK p)).hom ≫ HomologicalComplex.homologyMap (M p) (n + 2) :=
  (CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).hom.naturality (M p)

/-- **Original inverse shift-reader coefficient square.**

For compatible original mixed-cochain maps over an Abelian category with
countable products, the original weight map $f_p:K_p\to L_p$ and native
readers $e_Z^n$ satisfy
$(e_{L_p}^n)^{-1}H^{n+2}(f_p)=H^n(f_p[2])(e_{K_p}^n)^{-1}$.

Source: derived here. -/
@[reassoc]
theorem negativeSBIShift_inverse_coefficient (n : ℤ) :
    HomologicalComplex.homologyMap (f p) (n + 2) ≫ (e n (L p)).inv =
      (e n (K p)).inv ≫ HomologicalComplex.homologyMap (S₂.map (f p)) n :=
  (CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).inv.naturality (f p)

/-- **Original noninvertible coefficient square for the ordinary column map.**

For compatible original mixed-cochain maps over an Abelian category with
countable products, let $S_K^n,S_L^n$ be the actual ordinary column maps.
Then $S_L^nH^n(m_{p+1})=H^{n+2}(m_p)S_K^n$, with the same original
coefficient maps in both degrees.

Source: derived here. -/
@[reassoc]
theorem negativeSBIColumn_naturality (n : ℤ) :
    HomologicalComplex.homologyMap (M (p + 1)) n ≫ negativeSBIColumn L p η hc' hs' n =
      negativeSBIColumn K p ε hc hs n ≫ HomologicalComplex.homologyMap (M p) (n + 2) := by
  have h := congrArg (fun u => HomologicalComplex.homologyMap u n ≫ (e n (NL p)).hom)
    (weightedColumnShiftHom_naturality K L f p ε η hc hs hc' hs' hf)
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc] at h
  rw [negativeSBIShift_coefficient] at h
  simpa only [negativeSBIColumn, Category.assoc] using h.symm

/-- **Original coefficient square for the ordinary initial projection.**

For compatible original mixed-cochain maps over an Abelian category with
countable products, let $I_K^n,I_L^n$ be the actual initial-weight maps.
The original square is $I_L^nH^{n+2}(m_p)=H^{n+2}(f_p)I_K^n$.

Source: derived here. -/
@[reassoc]
theorem negativeSBIProjection_naturality (n : ℤ) :
    HomologicalComplex.homologyMap (M p) (n + 2) ≫ negativeSBIProjection L p η hc' hs' n =
      negativeSBIProjection K p ε hc hs n ≫ HomologicalComplex.homologyMap (f p) (n + 2) := by
  simpa only [HomologicalComplex.homologyMap_comp, negativeSBIProjection] using
    congrArg (fun u => HomologicalComplex.homologyMap u (n + 2))
      (weightedProjection_naturality K L ε η f hc hs hc' hs' hf p)

/-- **Original noninvertible coefficient square for the ordinary connecting map.**

For compatible original mixed-cochain maps over an Abelian category with
countable products, let $B_K^n,B_L^n$ be the actual ordinary connecting maps.
The original square is $H^{n+1}(m_{p+1})B_K^n=B_L^nH^{n+2}(f_p)$,
with no invertibility or preservation outcome hypothesis.

Source: derived here. -/
@[reassoc]
theorem negativeSBIConnecting_naturality (n : ℤ) :
    negativeSBIConnecting K p ε hc hs n ≫ HomologicalComplex.homologyMap (M (p + 1)) (n + 1) =
      HomologicalComplex.homologyMap (f p) (n + 2) ≫ negativeSBIConnecting L p η hc' hs' n := by
  simp only [negativeSBIConnecting, Category.assoc]
  rw [negativeColumnConnecting_naturality, ← Category.assoc,
    ← negativeSBIShift_inverse_coefficient, Category.assoc]

end CochainComplex.NegativeCyclic

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnConnecting
public import MathlibExt.Algebra.Homology.NegativeCyclic.Functor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Original coefficient naturality of the completed column sequence

Compatible maps of the original graded mixed cochains give an actual
morphism of $N_{p+1}\to N_p[2]\to K_p[2]$. Its components are the
original product map, its native two-degree shift and the original
weight-$p$ map. The native connecting map is natural for those same
components, without an invertibility assumption on the coefficients.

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
local notation "SK" => negativeColumnSequence K p ε hc hs
local notation "SL" => negativeColumnSequence L p η hc' hs'
local notation "S₂" => CochainComplex.shiftFunctor C (2 : ℤ)

/-- **Actual coefficient morphism of the original completed column sequence.**

Let $C$ be Abelian with countable products. Closed square-zero mixed
cochains $K,L$ and compatible maps $f_w:K_w\to L_w$ give product maps
$m_q:N_q(K)\to N_q(L)$. The actual morphism between their column
sequences has components $(m_{p+1},m_p[2],f_p[2])$.

Source: derived here. -/
def negativeColumnSequenceMap : SK ⟶ SL where
  τ₁ := M (p + 1)
  τ₂ := S₂.map (M p)
  τ₃ := S₂.map (f p)
  comm₁₂ := (weightedColumnShiftHom_naturality K L f p ε η hc hs hc' hs' hf).symm
  comm₂₃ := by
    simpa only [Functor.map_comp] using congrArg S₂.map
      (weightedProjection_naturality K L ε η f hc hs hc' hs' hf p)

/-- **Original left coefficient component of the column-sequence morphism.**

For compatible original mixed-cochain maps $f_w:K_w\to L_w$ over an
Abelian category with countable products, let $m_q:N_q(K)\to N_q(L)$
be the original product map. The left component is exactly $m_{p+1}$.

Source: derived here. -/
@[simp]
theorem negativeColumnSequenceMap_τ₁ :
    (negativeColumnSequenceMap K L p ε η f hc hs hc' hs' hf).τ₁ = M (p + 1) :=
  rfl

/-- **Original middle coefficient component of the column-sequence morphism.**

For compatible original mixed-cochain maps $f_w:K_w\to L_w$ over an
Abelian category with countable products, let $m_p:N_p(K)\to N_p(L)$
be the original product map. The middle component is exactly $m_p[2]$.

Source: derived here. -/
@[simp]
theorem negativeColumnSequenceMap_τ₂ :
    (negativeColumnSequenceMap K L p ε η f hc hs hc' hs' hf).τ₂ = S₂.map (M p) :=
  rfl

/-- **Original weight component of the column-sequence morphism.**

For compatible original mixed-cochain maps $f_w:K_w\to L_w$ over an
Abelian category with countable products, the quotient component is
exactly the native shift $f_p[2]:K_p[2]\to L_p[2]$.

Source: derived here. -/
@[simp]
theorem negativeColumnSequenceMap_τ₃ :
    (negativeColumnSequenceMap K L p ε η f hc hs hc' hs' hf).τ₃ = S₂.map (f p) :=
  rfl

/-- **Original noninvertible coefficient square for the connecting map.**

Let $C$ be Abelian with countable products and let $f_w:K_w\to L_w$
commute with original closed square-zero mixed operators. For $n+1=m$,
the actual connecting maps satisfy
$H^m(m_{p+1})\delta_K^{n,m}=\delta_L^{n,m}H^n(f_p[2])$.

Source: derived here. -/
@[reassoc]
theorem negativeColumnConnecting_naturality (n m : ℤ) (hnm : n + 1 = m) :
    negativeColumnConnecting K p ε hc hs n m hnm ≫
        HomologicalComplex.homologyMap (M (p + 1)) m =
      HomologicalComplex.homologyMap (S₂.map (f p)) n ≫
        negativeColumnConnecting L p η hc' hs' n m hnm :=
  HomologicalComplex.HomologySequence.δ_naturality
    (negativeColumnSequenceMap K L p ε η f hc hs hc' hs' hf)
    (negativeColumnSequence_shortExact K p ε hc hs)
    (negativeColumnSequence_shortExact L p η hc' hs') n m hnm

end CochainComplex.NegativeCyclic

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBMilnorOrdinaryDegrees
meta import Lean.Elab.Tactic.Omega

/-!
# Native shift readers of the original B/Milnor inverse limit

For original mixed cochains over an Abelian category with countable products, write $P_N$
for the original prefixes of $N_{p+1}$. Native homology-shift readers give an actual natural
isomorphism $(H^n(P_N[1]))_N\cong(H^{n+1}(P_N))_N$ and therefore an actual isomorphism of
their sequential limits. Its map is the native limit map of those same readers.

With exact countable products, the shifted and ordinary native Milnor right maps commute
with this reader. Applying it to the original B cochain gives exactly the ordinary-degree
B/Milnor map. No limiting-point or homology-limit comparison is supplied as data.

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

local notation "T" => negativePrefixFunctor K ε (p + 1) hc hs
local notation "T₁" => originalBTargetPrefixTower K ε p hc hs
local notation "A" => weightedProductComplex K ε hc hs (p + 1)
local notation "c" => negativePrefixCone K ε (p + 1) hc hs
local notation "lc" => negativePrefixConeIsLimit K ε (p + 1) hc hs
local notation "s" => negativePrefixDegreeSection K ε (p + 1) hc hs
local notation "sh" => negativePrefixDegreeSection_comp K ε (p + 1) hc hs
local notation "S₁" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)
local notation "e₁" n => CochainComplex.ShiftSequence.shiftIso C 1 n (n + 1) (by omega)

local instance originalBShiftReaderHomologyLimit (U : ℕᵒᵖ ⥤ C) : HasLimit U :=
  hasLimit_of_sequential_product_and_kernel U

/-- **Actual natural shift reader of the original prefix homology tower.**

For the original finite prefixes $P_N$ and an integer $n$, the native shift reader gives
$(H^n(P_N[1]))_N\cong(H^{n+1}(P_N))_N$. Each component is the original homology-shift Iso,
and the bonding maps remain the original prefix restrictions.

Source: derived here. -/
def originalBShiftedHomologyTowerIso (n : ℤ) :
    HomologicalComplex.sequentialCochainHomologyTower T₁ n ≅
      HomologicalComplex.sequentialCochainHomologyTower T (n + 1) :=
  Functor.associator T S₁ (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) ≪≫
    Functor.isoWhiskerLeft T (e₁ n)

/-- **Original native shift component of the prefix-tower reader.**

For the tower reader and each original prefix $N$, its component is exactly
$H^n(P_N[1])\cong H^{n+1}(P_N)$, with the same native arithmetic witness $1+n=n+1$.

Source: derived here. -/
@[simp]
theorem originalBShiftedHomologyTowerIso_hom_app (n : ℤ) (N : ℕ) :
    (originalBShiftedHomologyTowerIso K ε p hc hs n).hom.app (op N) =
      ((e₁ n).app (T.obj (op N))).hom := by
  change 𝟙 _ ≫ ((e₁ n).app (T.obj (op N))).hom = _
  exact Category.id_comp _

/-- **Earned original shift Iso of the two sequential homology limits.**

For the original prefix towers, the limit of the native tower reader yields
$L_n:\varprojlim_NH^n(P_N[1])\cong\varprojlim_NH^{n+1}(P_N)$. Its hom is the actual native
limit map of the original shift readers, and its inverse is earned from their natural Iso.

Source: derived here. -/
def originalBShiftedMilnorLimitIso (n : ℤ) :
    limit (HomologicalComplex.sequentialCochainHomologyTower T₁ n) ≅
      limit (HomologicalComplex.sequentialCochainHomologyTower T (n + 1)) :=
  asIso (limMap (originalBShiftedHomologyTowerIso K ε p hc hs n).hom)

/-- **Actual finite-prefix readout of the original limit shift Iso.**

For the original reader $L_n$, projection to $H^{n+1}(P_N)$ after $L_n$ equals projection
to $H^n(P_N[1])$ followed by its native shift reader. Thus every coordinate retains the same
original prefix map and shift convention.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalBShiftedMilnorLimitIso_hom_π (n : ℤ) (N : ℕ) :
    (originalBShiftedMilnorLimitIso K ε p hc hs n).hom ≫
        limit.π (HomologicalComplex.sequentialCochainHomologyTower T (n + 1)) (op N) =
      limit.π (HomologicalComplex.sequentialCochainHomologyTower T₁ n) (op N) ≫
        ((e₁ n).app (T.obj (op N))).hom := by
  change limMap (originalBShiftedHomologyTowerIso K ε p hc hs n).hom ≫ _ = _
  rw [limMap_π, originalBShiftedHomologyTowerIso_hom_app]

section Milnor

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local instance originalBShiftReaderCochainLimit (U : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    HasLimit U := HomologicalComplex.sequentialCochainHasLimit U

local notation "d" => originalBTargetPrefixCone K ε p hc hs
local notation "ld" => originalBTargetPrefixConeIsLimit K ε p hc hs
local notation "s₁" => originalBPrefixShiftSection K ε p hc hs
local notation "sh₁" => originalBPrefixShiftSection_comp K ε p hc hs
local notation "g₁" n =>
  (HomologicalComplex.sequentialCochainMilnorOriginal T₁ s₁ sh₁ d ld n).g
local notation "g" n =>
  (HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc (n + 1)).g

/-- **The shifted and ordinary original Milnor right maps have the same reader.**

For the original completed target $A=N_{p+1}$ and exact countable products,
$L_ng_{[1]}^n=g^{n+1}e_A$, where $e_A:H^n(A[1])\cong H^{n+1}(A)$ is the native shift reader.
The equality is determined by every original finite-prefix projection.

Source: derived here. -/
@[reassoc]
theorem originalBShiftedMilnorRight_shift (n : ℤ) :
    g₁ n ≫ (originalBShiftedMilnorLimitIso K ε p hc hs n).hom =
      ((e₁ n).app A).hom ≫ g n := by
  apply limit.hom_ext
  rintro ⟨N⟩
  rw [Category.assoc, originalBShiftedMilnorLimitIso_hom_π, ← Category.assoc,
    HomologicalComplex.sequentialCochainMilnorOriginal_g_π, Category.assoc,
    HomologicalComplex.sequentialCochainMilnorOriginal_g_π]
  exact (e₁ n).hom.naturality (c.π.app (op N))

/-- **The original B/Milnor shift reader gives exactly the ordinary B map.**

For $Q=K_p[2]$ and the original cochain $B:Q\to N_{p+1}[1]$, let $G_B^n$ be its shifted
Milnor inverse-limit map and $G_{\mathrm{ord}}^n$ its ordinary-degree version. Then
$L_nG_B^n=G_{\mathrm{ord}}^ne_Q$, where $e_Q:H^n(K_p[2])\cong H^{n+2}(K_p)$ is the native
shift-two reader. This is an equality of the same actual original maps.

Source: derived here. -/
@[reassoc]
theorem originalBToMilnorLimit_shift_reader (n : ℤ) :
    originalBToMilnorLimit K ε p hc hs n ≫
        (originalBShiftedMilnorLimitIso K ε p hc hs n).hom =
      ((CochainComplex.ShiftSequence.shiftIso C 2 n (n + 2) (by omega)).app (K p)).hom ≫
        originalBOrdinaryMilnorLimit K ε p hc hs n := by
  simp only [originalBToMilnorLimit, originalBOrdinaryMilnorLimit,
    originalBOrdinaryHomology, Category.assoc, originalBShiftedMilnorRight_shift,
    Iso.hom_inv_id_assoc]

end Milnor

end CochainComplex.NegativeCyclic

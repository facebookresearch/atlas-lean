/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBRawProduct
public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixHeadReader
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.ColumnConnectingIntegerAndModSix
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.NormNum

/-!
# Actual integer and zero-divisor B classes in raw prefix-product homology

For a commutative ring $k$, take the original constant-weight mixed complex
$Q^0=Q^1=k$, with zero internal differential and identity mixed map
$Q^1\to Q^0$. Put $P=\prod_NP_N$ for the original prefixes of $N_1$.
The actual ordinary B product class $b_x\in H^0(P)$ is detected by $x$ in
every nonempty prefix. Over $\mathbb Z$, the class of one has the positive original
connecting readout.

Over $\mathbb Z/6$, $b_3\ne0$ is killed by the homology map of the actual cochain
endomorphism $2\,1_P$. That endomorphism on raw homology has no retraction. Both
$H^0(\Delta)$ and the raw Roos connecting map kill $b_3$, using original maps;
no product-homology isomorphism or exact-countable-products premise is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix NegativeCyclicColumnConnectingIntegerAndModSix

universe u

namespace RawBProductIntegerAndModSix

section Ring

variable (k : Type u) [CommRing k]

local notation "G" => coefficientMixed k
local notation "N" => negativeCyclicComplex G 1
local notation "P" => negativePrefixProduct G.weight G.epsilon 1 G.closed G.square
local notation "T" => negativePrefixFunctor G.weight G.epsilon 1 G.closed G.square
local notation "c" => negativePrefixCone G.weight G.epsilon 1 G.closed G.square
local notation "L" => negativePrefixOriginalToProduct G.weight G.epsilon 1 G.closed G.square
local notation "S" => negativeColumnSequence G.weight 0 G.epsilon G.closed G.square
local notation "e" =>
  (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} k) 2 (-1) 1 (by omega)).app (G.weight 0)

/-- **Actual ordinary source class of the original upper coefficient.**

For the original upper class $\mu_x\in H^{-1}(Q[2])$, the native shift-two reader
gives $a_x=e_2(\mu_x)\in H^1(Q)$. The element and degree identification are original.

Source: derived here. -/
def rawBSourceClass (x : k) : (G.weight 0).homology 1 := e.hom (upperClass k x)

/-- **Actual original B class in raw prefix-product homology.**

For the original ordinary B product map, the class is
$b_x=b_P^{-1}(a_x)\in H^0(P)$. Its target is homology of the actual cochain
product, not a product or limit of homology objects.

Source: derived here. -/
def rawBProductClass (x : k) : P.homology 0 :=
  originalBOrdinaryRawProduct G.weight G.epsilon 0 G.closed G.square (-1) (rawBSourceClass k x)

/-- **Original leading-coefficient readout of the raw B product class.**

For the actual original B class, $b_x=H^0(L)(\lambda_x)$, where $\lambda_x$ is
the original completed leading class. The equation uses the positive native
connecting formula and the same native shift-two reader.

Source: derived here. -/
theorem rawBProductClass_eq_original (x : k) :
    rawBProductClass k x = HomologicalComplex.homologyMap L 0 (leadingClass k x) := by
  have h : e.hom ≫ originalBOrdinaryRawProduct G.weight G.epsilon 0 G.closed G.square (-1) =
      negativeColumnConnecting G.weight 0 G.epsilon G.closed G.square (-1) 0 rfl ≫
        HomologicalComplex.homologyMap L 0 := by
    dsimp only [originalBOrdinaryRawProduct, negativeSBIConnecting]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  have hx := congrArg (fun f => f (upperClass k x)) h
  change rawBProductClass k x = _ at hx
  rw [connecting_upperClass] at hx
  exact hx

/-- **Actual finite-prefix projection of the raw B product class.**

For every original prefix $N$, its cohomology projection sends $b_x$ to
$H^0(p_N)(\lambda_x)$. This is a readout of the actual raw product class.

Source: derived here. -/
theorem rawBProductClass_π (N : ℕ) (x : k) :
    HomologicalComplex.homologyMap (Pi.π (fun N : ℕ => T.obj (op N)) N) 0
      (rawBProductClass k x) =
    HomologicalComplex.homologyMap (c.π.app (op N)) 0 (leadingClass k x) := by
  rw [rawBProductClass_eq_original]
  have h := congrArg (fun f => f (leadingClass k x))
    (show HomologicalComplex.homologyMap L 0 ≫
        HomologicalComplex.homologyMap (Pi.π (fun N : ℕ => T.obj (op N)) N) 0 =
      HomologicalComplex.homologyMap (c.π.app (op N)) 0 from by
        rw [← HomologicalComplex.homologyMap_comp, negativePrefixOriginalToProduct_π])
  exact h

/-- **Original nonempty-prefix head detector of the raw B product class.**

For $0<N$, the original head reader satisfies
$H^0(h_N)H^0(\pi_N)(b_x)=q_x$, with $q_x$ the original coefficient class in
$H^0(Q)$. It detects the original connecting sign and finite column.

Source: derived here. -/
theorem rawBProductClass_head (N : ℕ) (hN : 0 < N) (x : k) :
    HomologicalComplex.homologyMap
        (negativePrefixHeadReader G.weight G.epsilon 1 G.closed G.square N hN) 0
      (HomologicalComplex.homologyMap (Pi.π (fun N : ℕ => T.obj (op N)) N) 0
        (rawBProductClass k x)) = coefficientClass k x := by
  rw [rawBProductClass_π]
  have h := congrArg (fun f => f (leadingClass k x))
    (negativePrefixHeadReader_homology G.weight G.epsilon 1 G.closed G.square N hN 0)
  change HomologicalComplex.homologyMap
      (negativePrefixHeadReader G.weight G.epsilon 1 G.closed G.square N hN) 0
    (HomologicalComplex.homologyMap (c.π.app (op N)) 0 (leadingClass k x)) = _ at h
  exact h.trans (initialReadout_class k x)

private theorem leadingClass_zsmul (z : ℤ) (x : k) :
    z • leadingClass k x = leadingClass k (z • x) := by
  have hc : z • leadingCycle k x = leadingCycle k (z • x) := by
    apply (negativeCyclicComplex G 0).moduleCat_iCycles_injective
    rw [map_zsmul, HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact (leadingElement_zsmul k z x).symm
  change z • (negativeCyclicComplex G 0).homologyπ 0 (leadingCycle k x) = _
  rw [← map_zsmul, hc]
  rfl

/-- **Original integer-scalar action on raw B product classes.**

For every integer $z$ and original coefficient $x$, the actual raw product class
satisfies $zb_x=b_{zx}$. The statement uses the native module action and original
cochain/homology maps, without a product-homology comparison.

Source: derived here. -/
theorem rawBProductClass_zsmul (z : ℤ) (x : k) :
    z • rawBProductClass k x = rawBProductClass k (z • x) := by
  rw [rawBProductClass_eq_original, rawBProductClass_eq_original,
    ← map_zsmul, leadingClass_zsmul]

/-- **Original raw B product class of zero.**

For the original cochain and homology maps, the coefficient zero gives the raw
product class $b_0=0$.

Source: derived here. -/
theorem rawBProductClass_zero : rawBProductClass k 0 = 0 := by
  rw [rawBProductClass_eq_original, leadingClass_zero, map_zero]

/-- **The raw difference kills the actual B product class.**

For every coefficient $x$, $H^0(\Delta)(b_x)=0$ follows from the original B
product map and original completed cone equation.

Source: derived here. -/
theorem rawBProductClass_difference (x : k) :
    HomologicalComplex.homologyMap (negativePrefixDifference G.weight G.epsilon 1 G.closed G.square) 0
      (rawBProductClass k x) = 0 := by
  have h := congrArg (fun f => f (rawBSourceClass k x))
    (originalBOrdinaryRawProduct_difference G.weight G.epsilon 0 G.closed G.square (-1))
  exact h

/-- **The raw Roos connecting map kills the actual B product class.**

For every original coefficient $x$, $\partial^0(b_x)=0$. This is the actual
raw connecting map, and its zero equation is earned by the weighted original cone lift.

Source: derived here. -/
theorem rawBProductClass_connecting (x : k) :
    negativePrefixRawConnecting G.weight G.epsilon 1 G.closed G.square 0 (rawBProductClass k x) = 0 := by
  have h := congrArg (fun f => f (rawBSourceClass k x))
    (originalBOrdinaryRawProduct_connecting G.weight G.epsilon 0 G.closed G.square (-1))
  exact h

end Ring

/-- **Positive original integer B product readout.**

For the original mixed complex over $\mathbb Z$, the raw product class of one has
head readout $q_1$ in original prefix one. This fixes the positive native connecting
convention on the actual original mixed leg.

Source: derived here. -/
theorem rawBProduct_integer_one_head :
    HomologicalComplex.homologyMap
        (negativePrefixHeadReader (coefficientMixed ℤ).weight (coefficientMixed ℤ).epsilon 1
          (coefficientMixed ℤ).closed (coefficientMixed ℤ).square 1 (by decide)) 0
      (HomologicalComplex.homologyMap (Pi.π _ 1) 0 (rawBProductClass ℤ 1)) = coefficientClass ℤ 1 :=
  rawBProductClass_head ℤ 1 (by decide) 1

section ModSix

local notation "k" => ZMod 6
local notation "G" => coefficientMixed k
local notation "P" => negativePrefixProduct G.weight G.epsilon 1 G.closed G.square
local notation "T" => negativePrefixFunctor G.weight G.epsilon 1 G.closed G.square

/-- **Nonzero actual raw B product class of three.**

Over $\mathbb Z/6$, $b_3\ne0$ is detected by the original head reader of prefix
one and the original nonzero coefficient class $q_3$.

Source: derived here. -/
theorem rawBProductClass_three_ne_zero : rawBProductClass k 3 ≠ 0 := by
  intro hzero
  have h := rawBProductClass_head k 1 (by decide) 3
  rw [hzero, map_zero, map_zero] at h
  exact coefficientClass_ne_zero k 3 (by decide) h.symm

/-- **Actual scalar-two cochain endomorphism of the raw prefix product.**

For the original product cochain complex $P$, the coefficient endomorphism is
$a_2=2\,1_P$. Its homology map acts on the actual raw product-homology object.

Source: derived here. -/
def rawProductCochainTwo : P ⟶ P := (2 : ℤ) • 𝟙 _

/-- **Actual raw homology coefficient induced by cochain scalar two.**

For $a_2=2\,1_P$, define $A_2=H^0(a_2):H^0(P)\to H^0(P)$.
This is homology of the actual cochain endomorphism, without a comparison premise.

Source: derived here. -/
def rawProductHomologyTwo : P.homology 0 ⟶ P.homology 0 :=
  HomologicalComplex.homologyMap rawProductCochainTwo 0

/-- **Native scalar readout of the cochain-induced raw homology coefficient.**

For the actual endomorphism $A_2$, native additivity of homology gives
$A_2=2\,1_{H^0(P)}$. The equality is on raw cochain-product homology.

Source: derived here. -/
theorem rawProductHomologyTwo_eq : rawProductHomologyTwo = (2 : ℤ) • 𝟙 (P.homology 0) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
    ((2 : ℤ) • 𝟙 P) = _
  rw [Functor.map_zsmul, Functor.map_id]

/-- **The actual cochain-induced coefficient two kills the nonzero raw B class.**

For the original raw product class over $\mathbb Z/6$,
$A_2(b_3)=2b_3=b_{2\cdot3}=b_0=0$.

Source: derived here. -/
theorem rawProductHomologyTwo_three_killed : rawProductHomologyTwo (rawBProductClass k 3) = 0 := by
  rw [rawProductHomologyTwo_eq]
  change (2 : ℤ) • rawBProductClass k 3 = 0
  rw [rawBProductClass_zsmul]
  have h : (2 : ℤ) • (3 : k) = 0 := by norm_num
  rw [h, rawBProductClass_zero]

/-- **Nonsplit actual coefficient action on raw product homology.**

For the actual cochain-induced endomorphism $A_2$, no retraction exists: the
nonzero raw B class $b_3$ is killed, so a retraction would send zero to $b_3$.

Source: derived here. -/
theorem rawProductHomologyTwo_no_retraction :
    ¬ ∃ r : P.homology 0 ⟶ P.homology 0, rawProductHomologyTwo ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun f => f (rawBProductClass k 3)) hr
  change r (rawProductHomologyTwo (rawBProductClass k 3)) = rawBProductClass k 3 at h
  rw [rawProductHomologyTwo_three_killed, map_zero] at h
  exact rawBProductClass_three_ne_zero h.symm

end ModSix

end RawBProductIntegerAndModSix

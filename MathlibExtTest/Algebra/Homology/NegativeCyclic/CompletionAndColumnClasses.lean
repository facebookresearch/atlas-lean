/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.CompletionMilnor
public import MathlibExt.Algebra.Homology.NegativeCyclic.PeriodicLocalization
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.IntegerAndModSix

/-!
# Nonzero column insertion and its mixed boundary

The original two-term mixed complex has zero internal differential and
an identity mixed operator from degree one to degree zero. In its actual
negative-cyclic product, column insertion sends the initial degree-zero
element to the nonzero column-one element in degree two. That output is
the mixed differential of the original degree-one input.

Thus the column map is nonzero on cochains and kills a nonzero original
homology class. This holds over the integers and over $\mathbb Z/6$.
The same initial class is an actual nonzero middle-term class of the
completed-prefix Milnor sequence whenever the stated exact-product
structure is available.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open CochainComplex.NegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open NegativeCyclicIntegerAndModSix

universe u

namespace NegativeCyclicCompletionAndColumnClasses

variable (k : Type u) [CommRing k]

local notation "G" => coefficientMixed k
local notation "NC" p => negativeCyclicComplex G p
local notation "S" => CochainComplex.shiftFunctor (ModuleCat.{u} k) (2 : ℤ)

/-- **Original constant-weight negative-cyclic complex.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The constructed complexes agree in all original weights: $N_p=N_0$ for $p\in\mathbb Z$, since
$Q$ and its mixed map are constant in weight.

Source: derived here. -/
theorem constantWeightComplex (p : ℤ) : NC p = NC 0 :=
  rfl

/-- **Original column map in the nonzero mixed complex.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The actual map $u:N_1\to N_0[2]$ inserts zero in output column zero and shifts each original
input column by one.

Source: derived here. -/
def originalColumn : NC 1 ⟶ S.obj (NC 0) :=
  weightedColumnShiftHom G.weight G.epsilon G.closed G.square 0

/-- **Original leading-element product coordinate.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The original coordinates satisfy $\pi_i(\ell_x)=x$ for $i=0$ and $\pi_i(\ell_x)=0$ otherwise,
including the weight-one interpretation.

Source: derived here. -/
theorem leadingElement_projection (x : k) (i : ℕ) :
    Pi.π (weightedFamily G.weight 1 0) i (leadingElement k x) =
      leadingCoefficients k x i := by
  change Pi.π (weightedFamily G.weight 0 0) i (leadingElement k x) = _
  rw [← canonicalNegativeCyclicModel_readout G 0 0 (leadingElement k x) i]
  change (negativeCyclicTermIso G 0 0).hom (leadingElement k x) i = _
  rw [leadingElement_term]

/-- **Original product coordinate of the mixed output.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The original output satisfies $\pi_i(o_x)=x$ for $i=1$ and $\pi_i(o_x)=0$ otherwise.

Source: derived here. -/
theorem mixedOutputElement_projection (x : k) (i : ℕ) :
    Pi.π (weightedFamily G.weight 0 2) i (mixedOutputElement k x) =
      mixedOutputCoefficients k x i := by
  rw [← canonicalNegativeCyclicModel_readout G 0 2 (mixedOutputElement k x) i]
  change (negativeCyclicTermIso G 0 2).hom (mixedOutputElement k x) i = _
  rw [mixedOutputElement_term]

/-- **Zero initial coordinate of the inserted column.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The original inserted leading element has zero initial readout: $\pi_0(u^0\ell_x)=0$.

Source: derived here. -/
theorem originalColumn_leading_zero (x : k) :
    Pi.π (weightedFamily G.weight 0 2) 0
      ((originalColumn k).f 0 (leadingElement k x)) = 0 := by
  have h := congrArg (fun f => f (leadingElement k x))
    (weightedColumnShiftMap_π_zero G.weight 0 0 2 rfl)
  change Pi.π (weightedFamily G.weight 0 2) 0
      ((originalColumn k).f 0 (leadingElement k x)) = 0 at h
  exact h

/-- **Successor coordinate of the inserted original leading value.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

For the original chart $e_i:Q^{-2i}\cong Q^{2-2(i+1)}$, $\pi_{i+1}(u^0\ell_x)=e_i(\pi_i\ell_x)$.

Source: derived here. -/
theorem originalColumn_leading_succ (x : k) (i : ℕ) :
    Pi.π (weightedFamily G.weight 0 2) (i + 1)
        ((originalColumn k).f 0 (leadingElement k x)) =
      (weightedColumnIso G.weight 0 0 2 rfl i).hom (leadingCoefficients k x i) := by
  have h := congrArg (fun f => f (leadingElement k x))
    (weightedColumnShiftMap_π_succ G.weight 0 0 2 rfl i)
  change Pi.π (weightedFamily G.weight 0 2) (i + 1)
      ((originalColumn k).f 0 (leadingElement k x)) =
    (weightedColumnIso G.weight 0 0 2 rfl i).hom
      (Pi.π (weightedFamily G.weight 1 0) i (leadingElement k x)) at h
  rw [leadingElement_projection] at h
  exact h

/-- **Actual column insertion of the leading element.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The actual column map satisfies $u^0(\ell_x)=o_x$, the original mixed output in column one and
degree two.

Source: derived here. -/
theorem originalColumn_leading (x : k) :
    (originalColumn k).f 0 (leadingElement k x) = mixedOutputElement k x := by
  apply (ModuleCat.mono_iff_injective (negativeCyclicTermIso G 0 2).hom).1 inferInstance
  funext i
  have hr := congrArg (fun f => f ((originalColumn k).f 0 (leadingElement k x)))
    (negativeCyclicTermIso_hom_projection G 0 2 i)
  change (negativeCyclicTermIso G 0 2).hom
      ((originalColumn k).f 0 (leadingElement k x)) i =
    Pi.π (weightedFamily G.weight 0 2) i
      ((originalColumn k).f 0 (leadingElement k x)) at hr
  rw [hr, mixedOutputElement_term]
  cases i with
  | zero => simp only [originalColumn_leading_zero, mixedOutputCoefficients, if_neg (by omega)]
  | succ i =>
      rw [originalColumn_leading_succ]
      by_cases hi : i = 0
      · subst i
        simp [weightedColumnIso, coefficientMixed, leadingCoefficients, mixedOutputCoefficients]
      · have hi' : i + 1 ≠ 1 := by omega
        simp only [leadingCoefficients, dif_neg hi, map_zero, mixedOutputCoefficients,
          dif_neg hi']

/-- **The mixed differential in the native two-degree shift.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

In the native two-degree shift, $m_x$ is a degree-$-1$ element and $d_{N_0[2]}^{-1,0}(m_x)=o_x$.

Source: derived here. -/
theorem shiftedMixedInput_d (x : k) :
    (S.obj (NC 0)).d (-1) 0 (mixedInputElement k x) = mixedOutputElement k x := by
  have hsign : (2 : ℤ).negOnePow = 1 := by decide
  simpa only [CochainComplex.shiftFunctor_obj_d, hsign, one_smul] using
    mixedInputElement_d k x

/-- **Actual boundary cycle of the inserted leading class.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The original induced cycle is the actual boundary cycle: $Z^0(u)(z_x)=\widetilde
d_{N_0[2]}^{-1,0}(m_x)$, where $\widetilde d$ is the differential corestricted to cycles.

Source: derived here. -/
theorem originalColumn_leadingCycle (x : k) :
    HomologicalComplex.cyclesMap (originalColumn k) 0 (leadingCycle k x) =
      (S.obj (NC 0)).toCycles (-1) 0 (mixedInputElement k x) := by
  apply (S.obj (NC 0)).moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  change (originalColumn k).f 0 ((NC 0).iCycles 0 (leadingCycle k x)) = _
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, originalColumn_leading, shiftedMixedInput_d]

/-- **An actual leading class is killed by column insertion.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

The original homology map satisfies $H^0(u)(\lambda_x)=0$, since its image is the actual mixed
boundary of $m_x$.

Source: derived here. -/
theorem originalColumn_leadingClass (x : k) :
    HomologicalComplex.homologyMap (originalColumn k) 0 (leadingClass k x) = 0 := by
  have hn := congrArg (fun f => f (leadingCycle k x))
    (HomologicalComplex.homologyπ_naturality (originalColumn k) 0)
  change HomologicalComplex.homologyMap (originalColumn k) 0 (leadingClass k x) =
    (S.obj (NC 0)).homologyπ 0
      (HomologicalComplex.cyclesMap (originalColumn k) 0 (leadingCycle k x)) at hn
  rw [originalColumn_leadingCycle] at hn
  have hb := congrArg (fun f => f (mixedInputElement k x))
    ((S.obj (NC 0)).toCycles_comp_homologyπ (-1) 0)
  change (S.obj (NC 0)).homologyπ 0
    ((S.obj (NC 0)).toCycles (-1) 0 (mixedInputElement k x)) = 0 at hb
  exact hn.trans hb

/-- **Nonzero original column insertion on cochains.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

For $x\ne0$, $u\ne0$, detected by the actual cochain value $u^0(\ell_x)=o_x\ne0$.

Source: derived here. -/
theorem originalColumn_ne_zero (x : k) (hx : x ≠ 0) : originalColumn k ≠ 0 := by
  intro h0
  have h := congrArg (fun f => f.f 0 (leadingElement k x)) h0
  rw [originalColumn_leading] at h
  exact mixedOutputElement_ne_zero k x hx h

/-- **Failure of monicity on the original homology classes.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

For $x\ne0$, $\lambda_x\ne0$ and $H^0(u)(\lambda_x)=0$; therefore the original $H^0(u)$ is not a
monomorphism.

Source: derived here. -/
theorem originalColumn_homology_not_mono (x : k) (hx : x ≠ 0) :
    ¬ Mono (HomologicalComplex.homologyMap (originalColumn k) 0) := by
  intro hmono
  letI := hmono
  have hinj := (ModuleCat.mono_iff_injective
    (HomologicalComplex.homologyMap (originalColumn k) 0)).1 inferInstance
  have he := hinj ((originalColumn_leadingClass k x).trans (map_zero _).symm)
  exact leadingClass_ne_zero k x hx he

/-- **Nonzero integral column map with an actual mixed-boundary image.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

Over $k=\mathbb Z$, $u\ne0$, $\lambda_1\ne0$ and $H^0(u)(\lambda_1)=0$, in the original
completed product complex.

Source: derived here. -/
theorem integralColumnControl :
    originalColumn ℤ ≠ 0 ∧ leadingClass ℤ 1 ≠ 0 ∧
      HomologicalComplex.homologyMap (originalColumn ℤ) 0 (leadingClass ℤ 1) = 0 := by
  exact ⟨originalColumn_ne_zero ℤ 1 (by decide),
    leadingClass_ne_zero ℤ 1 (by decide), originalColumn_leadingClass ℤ 1⟩

/-- **Nonzero residue-class column map and its original class of one.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

Over $k=\mathbb Z/6$, $u\ne0$, $\lambda_1\ne0$ and $H^0(u)(\lambda_1)=0$, with the same original
mixed differential.

Source: derived here. -/
theorem modSixColumnControl :
    originalColumn (ZMod 6) ≠ 0 ∧ leadingClass (ZMod 6) 1 ≠ 0 ∧
      HomologicalComplex.homologyMap (originalColumn (ZMod 6)) 0
        (leadingClass (ZMod 6) 1) = 0 := by
  exact ⟨originalColumn_ne_zero (ZMod 6) 1 (by decide),
    leadingClass_ne_zero (ZMod 6) 1 (by decide), originalColumn_leadingClass (ZMod 6) 1⟩

/-- **Original nonzero class of three is also a column-boundary image.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

Over $k=\mathbb Z/6$, the original class of three satisfies $\lambda_3\ne0$ and
$H^0(u)(\lambda_3)=0$.

Source: derived here. -/
theorem modSixThreeColumnControl :
    leadingClass (ZMod 6) 3 ≠ 0 ∧
      HomologicalComplex.homologyMap (originalColumn (ZMod 6)) 0
        (leadingClass (ZMod 6) 3) = 0 := by
  exact ⟨leadingClass_ne_zero (ZMod 6) 3 (by decide),
    originalColumn_leadingClass (ZMod 6) 3⟩

section Completion

variable [HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u} k)]

/-- **Original leading class in the actual completed-prefix Milnor sequence.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

Assume countable products in $\operatorname{Mod}_k$ are exact. In $\lim^1_NH^{-1}(P_N)\to
H^0(N_0)\to\lim_NH^0(P_N)$, where $P_N$ is the first-$N$-column quotient, the actual middle-term
class is $\lambda_x$.

Source: derived here. -/
def completedMilnorClass (x : k) :
    (negativeCyclicMilnor G.weight G.epsilon 0 G.closed G.square 0).X₂ :=
  leadingClass k x

/-- **Nonzero original middle-term Milnor class.**

Let $k$ be a commutative ring. The original constant-weight mixed complex has $Q^0=Q^1=k$, other
terms zero, internal differential zero and mixed map $Q^1\to Q^0$ equal to identity. Put
$N_p^n=\prod_{i\ge0}Q^{n-2i}$. Let $\ell_x,m_x$ put $x$ in column zero of degrees zero and one,
and $o_x$ put $x$ in column one of degree two. Write $\lambda_x=[\ell_x]\in H^0(N_0)$ and
$u:N_1\to N_0[2]$ for original column insertion. The maps $\pi_i$ are the original product
projections, and $z_x$ is the original degree-zero cycle whose image in cochains is $\ell_x$.

Assume exact countable products in $\operatorname{Mod}_k$, and let $P_N$ be the first-$N$-column
quotient. For $x\ne0$ the actual Milnor middle-term class satisfies $\lambda_x\ne0$ in
$H^0(N_0)$.

Source: derived here. -/
theorem completedMilnorClass_ne_zero (x : k) (hx : x ≠ 0) :
    completedMilnorClass k x ≠ 0 :=
  leadingClass_ne_zero k x hx

end Completion

end NegativeCyclicCompletionAndColumnClasses

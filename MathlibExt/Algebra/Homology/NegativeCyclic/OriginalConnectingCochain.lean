/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnConnecting
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# The actual original connecting cochain of the completed column sequence

The graded head section and tail retraction of the original column short
exact sequence give the degree-one cochain $B_i=s_i d_M r_{i+1}$ from
$K_p[2]$ to $N_{p+1}$. Its cocycle equation follows from the original
splitting identities, the cochain maps of the short sequence and $d^2=0$.

This constructs the original shifted B morphism rather than taking a
comparison morphism or its homology action as input.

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

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "spl" n => negativeColumnSequence_degreeSplitting K p ε hc hs n
local notation "A" => S.X₁
local notation "M" => S.X₂
local notation "Q" => S.X₃

/-- **Original degree-one connecting component.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, let $S_p=(A\to M\to Q)$ be their actual column
sequence and $(r_i,s_i)$ its graded splitting. The component
$B_i:Q^i\to A^{i+1}$ is exactly $r_{i+1}d_M^i s_i$.

Source: derived here. -/
def originalConnectingComponent (i : ℤ) : Q.X i ⟶ A.X (i + 1) :=
  (spl i).s ≫ M.d i (i + 1) ≫ (spl (i + 1)).r

/-- **Original inclusion identity of the connecting component.**

For the actual column sequence $S_p=(A\xrightarrow{u}M\xrightarrow{q}Q)$
and its graded splitting $(r_i,s_i)$, the original component satisfies
$u_{i+1}B_i=d_M^i s_i-s_{i+1}d_Q^i$.

Source: derived here. -/
theorem originalConnectingComponent_inclusion (i : ℤ) :
    originalConnectingComponent K p ε hc hs i ≫ S.f.f (i + 1) =
      (spl i).s ≫ M.d i (i + 1) - Q.d i (i + 1) ≫ (spl (i + 1)).s := by
  have h := congrArg (fun f => (spl i).s ≫ M.d i (i + 1) ≫ f) (spl (i + 1)).id
  have hq : (spl i).s ≫ M.d i (i + 1) ≫ S.g.f (i + 1) = Q.d i (i + 1) := by
    rw [← S.g.comm i (i + 1), ← Category.assoc, (spl i).s_g, Category.id_comp]
  have hqs : (spl i).s ≫ M.d i (i + 1) ≫ S.g.f (i + 1) ≫
      (spl (i + 1)).s = Q.d i (i + 1) ≫ (spl (i + 1)).s := by
    simpa only [Category.assoc] using congrArg (fun f => f ≫ (spl (i + 1)).s) hq
  apply (eq_sub_iff_add_eq).2
  simpa only [originalConnectingComponent, Preadditive.comp_add, Category.assoc,
    hqs, Category.comp_id] using h

/-- **Closedness equation of the original connecting components.**

For the actual column sequence $S_p=(A\to M\to Q)$ and its original
graded splitting, $d_A^{i+1}B_i+B_{i+1}d_Q^i=0$.
The equation is obtained from column monicity and $d_M^2=d_Q^2=0$.

Source: derived here. -/
theorem originalConnectingComponent_closed (i : ℤ) :
    originalConnectingComponent K p ε hc hs i ≫ A.d (i + 1) (i + 2) +
      Q.d i (i + 1) ≫ originalConnectingComponent K p ε hc hs (i + 1) = 0 := by
  letI := (negativeColumnSequence_shortExact K p ε hc hs).mono_f
  apply (cancel_mono (S.f.f (i + 2))).1
  rw [Preadditive.add_comp, CategoryTheory.Limits.zero_comp]
  calc
    _ = (originalConnectingComponent K p ε hc hs i ≫ S.f.f (i + 1)) ≫ M.d (i + 1) (i + 2) +
        Q.d i (i + 1) ≫ (originalConnectingComponent K p ε hc hs (i + 1) ≫ S.f.f (i + 2)) := by
      rw [Category.assoc, ← S.f.comm (i + 1) (i + 2), ← Category.assoc]
      simp only [Category.assoc]
    _ = ((spl i).s ≫ M.d i (i + 1) - Q.d i (i + 1) ≫ (spl (i + 1)).s) ≫
        M.d (i + 1) (i + 2) + Q.d i (i + 1) ≫
        ((spl (i + 1)).s ≫ M.d (i + 1) (i + 2) -
          Q.d (i + 1) (i + 2) ≫ (spl (i + 2)).s) := by
      rw [originalConnectingComponent_inclusion, originalConnectingComponent_inclusion]
    _ = _ := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
        HomologicalComplex.d_comp_d, CategoryTheory.Limits.comp_zero,
        CategoryTheory.Limits.zero_comp, zero_sub, sub_zero, neg_add_cancel]

/-- **Original degree-one connecting cochain.**

For the actual column sequence $S_p=(A\to M\to Q)$, the cochain
$B\in\operatorname{Hom}^1(Q,A)$ has components $B_i=r_{i+1}d_M^is_i$,
with only the canonical equality of the output degree used for transport.

Source: derived here. -/
def originalConnectingCochain : Cochain Q A 1 :=
  Cochain.mk (fun i j hij => originalConnectingComponent K p ε hc hs i ≫
    (A.XIsoOfEq hij).hom)

/-- **Actual cocycle condition of the original connecting cochain.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, the actual cochain $B\in\operatorname{Hom}^1(Q,A)$
satisfies $\delta B=0$, retaining its original graded splitting components.

Source: derived here. -/
theorem originalConnectingCochain_closed : δ 1 2 (originalConnectingCochain K p ε hc hs) = 0 := by
  ext i j hij
  have hdegree : i + 2 = j := hij
  subst j
  have hsign : (2 : ℤ).negOnePow = 1 := by decide
  rw [δ_v (by omega) (originalConnectingCochain K p ε hc hs) i (i + 2) rfl
    (i + 1) (i + 1) (by omega) rfl]
  simpa only [originalConnectingCochain, Cochain.mk_v, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.comp_id, hsign, one_smul, Cochain.zero_v] using
    originalConnectingComponent_closed K p ε hc hs i

/-- **Actual degree-one connecting cocycle.**

For the original column sequence $S_p=(A\to M\to Q)$, its actual closed
cochain defines $B\in Z^1\operatorname{Hom}(Q,A)$ without a supplied
connecting morphism or homology-comparison isomorphism.

Source: derived here. -/
def originalConnectingCocycle : Cocycle Q A 1 :=
  Cocycle.mk (originalConnectingCochain K p ε hc hs) 2 rfl
    (originalConnectingCochain_closed K p ε hc hs)

/-- **Actual native shifted connecting morphism.**

For the original column sequence $S_p=(A\to M\to Q)$, the native
cocycle-to-shifted-Hom equivalence constructs $B:Q\to A[1]$
from the original degree-one cocycle and its exact splitting components.

Source: derived here. -/
def originalConnectingMorphism :
    Q ⟶ (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj A :=
  Cocycle.equivHomShift.symm (originalConnectingCocycle K p ε hc hs)

end CochainComplex.NegativeCyclic

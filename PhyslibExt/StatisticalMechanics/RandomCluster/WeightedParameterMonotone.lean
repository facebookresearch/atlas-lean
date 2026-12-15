/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedHighBeta

/-!
# Monotonicity of the inhomogeneous random-cluster measure in the edge parameters

For `q ≥ 1`, increasing the edge parameters `p(e)` pointwise increases the probability of every
increasing event under the inhomogeneous random-cluster measure with boundary graph `C`.

## i. Overview

The inhomogeneous measure with edge parameters in `[0, 1)` is a well-defined probability measure.
For `pf1 ≤ pf2` pointwise, the edge products satisfy the cross inequality `w₁(a) w₂(b) ≤ w₁(a ⊓ b)
w₂(a ⊔ b)`, and the cluster weight is supermodular for `q ≥ 1`, so the two measures satisfy Holley's
condition. Holley's inequality then gives stochastic domination. The headline is proved
unconditionally, under `0 ≤ pf1 ≤ pf2 < 1` pointwise and `1 ≤ q`.

## ii. Key results

- `bcProbW_mono_params_of_nonneg` : increasing events have larger probability under larger edge
  parameters.
- `bcWeightW_cross_params_of_nonneg` : Holley's cross condition for the two weights.

## iii. Table of contents

- A. The measure for parameters in `[0, 1)`
- B. Holley's condition and monotonicity

## iv. References

- R. Holley, *Remarks on the FKG inequalities*, Comm. Math. Phys. 36 (1974).
- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorem 3.21.
-/

@[expose] public section

open scoped BigOperators
open Finset Set

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace StatMech.FK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## A. The measure for parameters in `[0, 1)` -/

omit [DecidableEq V] in
lemma edgeProductW_nonneg_of_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {pf : Sym2 V -> Real} (hpf : forall e, 0 <= pf e)
    (hpf1 : forall e, pf e < 1)
    (omega : ConfigSpace (Sym2 V)) :
    0 <= edgeProductW G pf omega := by
  unfold edgeProductW
  apply Finset.prod_nonneg
  intro e he
  split
  · exact hpf e
  · linarith [hpf1 e]

lemma bcWeightW_nonneg_of_nonneg
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    {pf : Sym2 V -> Real} (hpf : forall e, 0 <= pf e)
    (hpf1 : forall e, pf e < 1)
    {q : Real} (hq : 0 < q) (omega : ConfigSpace (Sym2 V)) :
    0 <= bcWeightW G C pf q omega := by
  exact mul_nonneg (edgeProductW_nonneg_of_nonneg G hpf hpf1 omega)
    (pow_nonneg hq.le _)

lemma bcZW_pos_of_nonneg
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    {pf : Sym2 V -> Real} (hpf : forall e, 0 <= pf e)
    (hpf1 : forall e, pf e < 1)
    {q : Real} (hq : 0 < q) :
    0 < bcZW G C pf q := by
  let closed : ConfigSpace (Sym2 V) := fun _ => false
  have hedge : 0 < edgeProductW G pf closed := by
    unfold edgeProductW
    apply Finset.prod_pos
    intro e he
    dsimp [closed]
    linarith [hpf1 e]
  have hclosed : 0 < bcWeightW G C pf q closed := by
    exact mul_pos hedge (pow_pos hq _)
  unfold bcZW
  apply Finset.sum_pos'
  · intro omega homega
    exact bcWeightW_nonneg_of_nonneg G C hpf hpf1 hq omega
  · exact ⟨closed, Finset.mem_univ _, hclosed⟩

lemma bcProbW_nonneg_of_nonneg
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    {pf : Sym2 V -> Real} (hpf : forall e, 0 <= pf e)
    (hpf1 : forall e, pf e < 1)
    {q : Real} (hq : 0 < q) (omega : ConfigSpace (Sym2 V)) :
    0 <= bcProbW G C pf q omega := by
  exact div_nonneg (bcWeightW_nonneg_of_nonneg G C hpf hpf1 hq omega)
    (bcZW_pos_of_nonneg G C hpf hpf1 hq).le

lemma bcProbW_sum_eq_one_of_nonneg
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    {pf : Sym2 V -> Real} (hpf : forall e, 0 <= pf e)
    (hpf1 : forall e, pf e < 1)
    {q : Real} (hq : 0 < q) :
    (∑ omega, bcProbW G C pf q omega) = 1 := by
  unfold bcProbW bcZW
  rw [<- Finset.sum_div]
  exact div_self (bcZW_pos_of_nonneg G C hpf hpf1 hq).ne'

/-! ## B. Holley's condition and monotonicity -/

omit [DecidableEq V] in
lemma edgeProductW_cross_params_of_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {pf1 pf2 : Sym2 V -> Real}
    (hpf1 : forall e, 0 <= pf1 e) (hle : forall e, pf1 e <= pf2 e)
    (hpf2' : forall e, pf2 e < 1)
    (a b : ConfigSpace (Sym2 V)) :
    edgeProductW G pf1 a * edgeProductW G pf2 b <=
      edgeProductW G pf1 (a ⊓ b) * edgeProductW G pf2 (a ⊔ b) := by
  have hpf1' : forall e, pf1 e < 1 := fun e => (hle e).trans_lt (hpf2' e)
  have hpf2 : forall e, 0 <= pf2 e := fun e => (hpf1 e).trans (hle e)
  unfold edgeProductW
  rw [<- Finset.prod_mul_distrib, <- Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro e he
    apply mul_nonneg
    · split
      · exact hpf1 e
      · linarith [hpf1' e]
    · split
      · exact hpf2 e
      · linarith [hpf2' e]
  · intro e he
    change (if a e then pf1 e else 1 - pf1 e) *
        (if b e then pf2 e else 1 - pf2 e) <=
      (if a e && b e then pf1 e else 1 - pf1 e) *
        (if a e || b e then pf2 e else 1 - pf2 e)
    cases ha : a e <;> cases hb : b e <;> simp
    nlinarith [hle e]

/-- For `0 ≤ pf1 ≤ pf2 < 1` pointwise and `q ≥ 1`, the inhomogeneous weights satisfy Holley's
  condition `w₁(a) w₂(b) ≤ w₁(a ⊓ b) w₂(a ⊔ b)`. -/
lemma bcWeightW_cross_params_of_nonneg
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    {pf1 pf2 : Sym2 V -> Real}
    (hpf1 : forall e, 0 <= pf1 e) (hle : forall e, pf1 e <= pf2 e)
    (hpf2' : forall e, pf2 e < 1)
    {q : Real} (hq : 1 <= q) (a b : ConfigSpace (Sym2 V)) :
    bcWeightW G C pf1 q a * bcWeightW G C pf2 q b <=
      bcWeightW G C pf1 q (a ⊓ b) * bcWeightW G C pf2 q (a ⊔ b) := by
  have hpf1' : forall e, pf1 e < 1 := fun e => (hle e).trans_lt (hpf2' e)
  have hpf2 : forall e, 0 <= pf2 e := fun e => (hpf1 e).trans (hle e)
  have hcluster :
      q ^ numClustersBC G C a * q ^ numClustersBC G C b <=
        q ^ numClustersBC G C (a ⊓ b) * q ^ numClustersBC G C (a ⊔ b) := by
    rw [<- pow_add, <- pow_add]
    exact pow_le_pow_right₀ hq (mixed_supermodular_bc G C C le_rfl a b)
  have hedge := edgeProductW_cross_params_of_nonneg G hpf1 hle hpf2' a b
  have hedge0 : 0 <= edgeProductW G pf1 a * edgeProductW G pf2 b :=
    mul_nonneg (edgeProductW_nonneg_of_nonneg G hpf1 hpf1' a)
      (edgeProductW_nonneg_of_nonneg G hpf2 hpf2' b)
  have hcluster0 : 0 <=
      q ^ numClustersBC G C (a ⊓ b) * q ^ numClustersBC G C (a ⊔ b) := by
    positivity
  unfold bcWeightW
  calc
    _ = (edgeProductW G pf1 a * edgeProductW G pf2 b) *
          (q ^ numClustersBC G C a * q ^ numClustersBC G C b) := by ring
    _ <= (edgeProductW G pf1 a * edgeProductW G pf2 b) *
          (q ^ numClustersBC G C (a ⊓ b) *
            q ^ numClustersBC G C (a ⊔ b)) :=
      mul_le_mul_of_nonneg_left hcluster hedge0
    _ <= (edgeProductW G pf1 (a ⊓ b) * edgeProductW G pf2 (a ⊔ b)) *
          (q ^ numClustersBC G C (a ⊓ b) *
            q ^ numClustersBC G C (a ⊔ b)) :=
      mul_le_mul_of_nonneg_right hedge hcluster0
    _ = _ := by ring

/-- For `0 ≤ pf1 ≤ pf2 < 1` pointwise and `q ≥ 1`, every increasing event is at least as likely
under the inhomogeneous random-cluster measure with parameters `pf2` as with `pf1`. -/
lemma bcProbW_mono_params_of_nonneg
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    {pf1 pf2 : Sym2 V -> Real}
    (hpf1 : forall e, 0 <= pf1 e) (hle : forall e, pf1 e <= pf2 e)
    (hpf2' : forall e, pf2 e < 1)
    {q : Real} (hq : 1 <= q)
    {A : Set (ConfigSpace (Sym2 V))} (hA : IsIncreasing A) :
    (∑ omega, A.indicator (fun _ => (1 : Real)) omega *
        bcProbW G C pf1 q omega) <=
      ∑ omega, A.indicator (fun _ => (1 : Real)) omega *
        bcProbW G C pf2 q omega := by
  have hpf1' : forall e, pf1 e < 1 := fun e => (hle e).trans_lt (hpf2' e)
  have hpf2 : forall e, 0 <= pf2 e := fun e => (hpf1 e).trans (hle e)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hZ1 := bcZW_pos_of_nonneg G C hpf1 hpf1' hq0
  have hZ2 := bcZW_pos_of_nonneg G C hpf2 hpf2' hq0
  have hcross : forall a b,
      bcProbW G C pf1 q a * bcProbW G C pf2 q b <=
        bcProbW G C pf1 q (a ⊓ b) * bcProbW G C pf2 q (a ⊔ b) := by
    intro a b
    unfold bcProbW
    rw [div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff_of_pos_right (mul_pos hZ1 hZ2)]
    exact bcWeightW_cross_params_of_nonneg G C hpf1 hle hpf2' hq a b
  refine holley_dominates ?_ ?_ ?_ ?_ hA
  · exact bcProbW_nonneg_of_nonneg G C hpf1 hpf1' hq0
  · exact bcProbW_nonneg_of_nonneg G C hpf2 hpf2' hq0
  · rw [bcProbW_sum_eq_one_of_nonneg G C hpf1 hpf1' hq0,
      bcProbW_sum_eq_one_of_nonneg G C hpf2 hpf2' hq0]
  · exact hcross

end StatMech.FK

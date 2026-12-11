/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private lemma action_sum {G S : Type*} [Group G] [Fintype S] [MulAction G S] (f : S → ℝ) (g : G) :
    (∑ x, f (g • x)) = ∑ x, f x := Equiv.sum_comp (MulAction.toPerm g) f

/-- **Averaging an input over channel symmetries.** Let a finite group act on both alphabets
of a finite channel $W$, preserving every transition probability under simultaneous action on
input and output. Replace an input law $p$ by the average of its translates. This gives an
invariant input law and cannot decrease mutual information in nats. Thus averaging any
capacity-achieving input again achieves capacity. Transitivity of the action is not required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §19.4, (19.13)–(19.17), pp. 382–383, defines the invariant average and states
that an invariant capacity achiever can be chosen. Theorem 5.3, p. 92, gives concavity in the
input law. This formalization proves nondecrease under finite-group averaging for every input
law.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem channel_symmetry_averaging {G X Y : Type*} [Group G] [Fintype G]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction G Y] (W : X → Y → ℝ)
    (sym : ∀ (g : G) x y, W (g • x) (g • y) = W x y) (hw : ∀ x y, 0 ≤ W x y)
    (wn : ∀ x, ∑ y, W x y = 1) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) :
    let b := fun x => (∑ g : G, p (g • x)) / Fintype.card G
    let out := fun (r : X → ℝ) y => ∑ x, r x * W x y
    let I := fun r => (∑ y, negMulLog (out r y)) - ∑ x, r x * ∑ y, negMulLog (W x y)
    (∀ x, 0 ≤ b x) ∧ (∑ x, b x = 1) ∧ (∀ (g : G) x, b (g • x) = b x) ∧
      (∑ y, out b y = 1) ∧ I p ≤ I b := by
  classical
  intro b out I
  let N := (Fintype.card G : ℝ)
  have np : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have avg (x) : b x = ∑ g : G, (1/N)*p (g • x) := by dsimp [b,N]; rw [← mul_sum]; ring
  have bn : ∑ x, b x = 1 := by
    simp_rw [avg]; rw [sum_comm]
    simp only [← mul_sum,action_sum p,pn,sum_const,card_univ,nsmul_eq_mul,mul_one]
    change N*(1/N) = 1; field_simp
  have ow (g : G) y : (∑ x, p (g • x)*W x y) = out p (g • y) := by
    simp_rw [← sym g _ y]; exact action_sum (fun x => p x*W x (g • y)) g
  have ob y : out b y = ∑ g : G, (1/N)*out p (g • y) := by
    change (∑ x, b x*W x y) = _; simp_rw [avg,sum_mul,mul_assoc]; rw [sum_comm]
    simp_rw [← mul_sum,ow]
  have row (x) (g : G) : (∑ y, negMulLog (W (g • x) y)) = ∑ y, negMulLog (W x y) := by
    rw [← action_sum (fun y => negMulLog (W (g • x) y)) g]; simp only [sym]
  have cost (g : G) : (∑ x, p (g • x)*∑ y, negMulLog (W x y)) =
      ∑ x, p x*∑ y, negMulLog (W x y) := by
    calc _ = ∑ x, p (g • x)*∑ y, negMulLog (W (g • x) y) := by simp only [row]
         _ = _ := action_sum (fun x => p x * ∑ y, negMulLog (W x y)) g
  have flat (c : ℝ) : (∑ _ : G, 1/N*c) = c := by
    rw [sum_const,card_univ,nsmul_eq_mul]; change N*(1/N*c)=c; field_simp
  have flat' (c : ℝ) : 1/N*(∑ _ : G, c) = c := by rw [mul_sum]; exact flat c
  have total : (∑ _ : G, 1/N) = 1 := by simpa using flat 1
  have hC : (∑ x, b x*∑ y, negMulLog (W x y)) =
      ∑ x, p x*∑ y, negMulLog (W x y) := by
    simp_rw [avg,sum_mul,mul_assoc]; rw [sum_comm]; simp_rw [← mul_sum,cost]; exact flat' _
  refine ⟨fun x => div_nonneg (sum_nonneg fun _ _ => hp _) np.le,bn,?_,?_,?_⟩
  · intro g x; dsimp only [b]; congr 1; simp_rw [smul_smul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun h => p (h • x))
  · dsimp only [out]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,bn]
  · dsimp only [I]; rw [hC]; apply sub_le_sub_right
    have j (y) := concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ : G => 1/N)
      (p := fun g => out p (g • y)) (fun _ _ => by positivity) total
      (fun g _ => show 0 ≤ out p (g • y) from sum_nonneg fun x _ => mul_nonneg (hp x) (hw _ _))
    have hh := sum_le_sum (s := univ) fun y _ => j y
    simp only [smul_eq_mul,← ob] at hh; rw [sum_comm] at hh
    simp_rw [← mul_sum,action_sum (fun y => negMulLog (out p y))] at hh; rwa [flat'] at hh

end InformationTheory

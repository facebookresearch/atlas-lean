/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

private lemma harmonic_clock (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (k : ℕ) :
    let x := 1-p
    let H := fun m : ℕ => ∑ i ∈ range m,1/((i:ℝ)+1)
    let E := (∑ j ∈ range k,p*x^j*H j)+x^k*H k
    E = ∑ j ∈ range k,x^(j+1)/((j:ℝ)+1) ∧
      0 ≤ -log p-E ∧ -log p-E ≤ x^(k+1)/(((k:ℝ)+1)*p) := by
  intro x H E
  have xp : 0 ≤ x := sub_nonneg.mpr h1; have xl : x<1 := by dsimp only [x]; linarith
  have clock (n : ℕ) : (∑ j ∈ range n,p*x^j*H j)+x^n*H n =
      ∑ j ∈ range n,x^(j+1)/((j:ℝ)+1) := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,←ih,show H (n+1)=H n+1/((n:ℝ)+1) from sum_range_succ ..]
      rw [pow_succ]; dsimp only [x]; ring
  let a := fun j : ℕ => x^(j+1)/((j:ℝ)+1)
  have ser : HasSum a (-log p) := by
    have s := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg xp] : |x|<1)
    simpa only [x,sub_sub_cancel] using s
  have tail := ser.summable.sum_add_tsum_nat_add k
  rw [ser.tsum_eq] at tail
  have rem : -log p-E = ∑' j : ℕ,a (j+k) := by
    change (∑ j ∈ range k,a j)+_= _ at tail
    rw [show E = ∑ j ∈ range k,a j from clock k]; linarith only [tail]
  have geo := (hasSum_geometric_of_lt_one xp xl).mul_left (x^(k+1)/((k:ℝ)+1))
  have maj j : a (j+k) ≤ (x^(k+1)/((k:ℝ)+1))*x^j := by
    dsimp only [a]; rw [show j+k+1=k+1+j by omega,pow_add,Nat.cast_add]
    calc
      _ ≤ x^(k+1)*x^j/((k:ℝ)+1) := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) j]
      _ = _ := by ring
  have sn : Summable (fun j : ℕ => a (j+k)) := (summable_nat_add_iff k).mpr ser.summable
  refine ⟨clock k,?_,?_⟩ <;> rw [rem]
  · exact tsum_nonneg fun j => div_nonneg (pow_nonneg xp _) (by positivity)
  · have b := sn.tsum_le_tsum maj geo.summable; rw [geo.tsum_eq] at b
    convert b using 1; dsimp only [x]; field_simp [hp.ne']; ring

/-- **Entropy from a capped wait for the first repeat of a sampled symbol.**
Draw the reference symbol from a positive finite law $p$. Observe fresh independent draws
until it reappears, or until $k$ draws have missed it. Report the harmonic number of the
miss count. Its expected value is below the entropy in nats by at most
$\sum_i(1-p_i)^{k+1}/(k+1)$. Increasing the cap by one adds exactly
$\sum_i p_i(1-p_i)^{k+1}/(k+1)$ to the mean. The observation rule uses no symbol probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §29.4, p. 584 (estimating discrete entropy).
Proved here: the harmonic repeat estimator, its finite-cap mean and bias bound.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem harmonic_repeat_entropy {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (law : ∑ i, p i = 1) :
    let H := fun m : ℕ => ∑ j ∈ range m,1/((j:ℝ)+1)
    let A := fun k : ℕ => ∑ i,p i*((∑ j ∈ range k,p i*(1-p i)^j*H j)+(1-p i)^k*H k)
    let S := ∑ i,-p i*log (p i)
    ∀ k : ℕ, A k=(∑ i,p i*(∑ j ∈ range k,(1-p i)^(j+1)/((j:ℝ)+1))) ∧
      0 ≤ S-A k ∧ S-A k ≤ (∑ i,(1-p i)^(k+1))/((k:ℝ)+1) ∧
      A (k+1)-A k=(∑ i,p i*(1-p i)^(k+1))/((k:ℝ)+1) := by
  intro H A S k
  have cap i : p i ≤ 1 := law ▸ single_le_sum (fun j _ => (hp j).le) (mem_univ i)
  have mean n : A n=∑ i,p i*(∑ j ∈ range n,(1-p i)^(j+1)/((j:ℝ)+1)) := by
    exact sum_congr rfl fun i _ => congrArg (p i * ·) (harmonic_clock _ (hp i) (cap i) n).1
  let b := fun i => -log (p i)-((∑ j ∈ range k,p i*(1-p i)^j*H j)+(1-p i)^k*H k)
  have gap : S-A k = ∑ i,p i*b i := by
    dsimp only [S,A,b]; rw [←sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  refine ⟨mean k,?_,?_,?_⟩
  · rw [gap]
    exact sum_nonneg fun i _ => mul_nonneg (hp i).le (harmonic_clock _ (hp i) (cap i) k).2.1
  · rw [gap,sum_div]; apply sum_le_sum; intro i _
    have h := mul_le_mul_of_nonneg_left (harmonic_clock _ (hp i) (cap i) k).2.2 (hp i).le
    apply h.trans; apply le_of_eq; field_simp [(hp i).ne']
  · rw [mean,mean,sum_div,←sum_sub_distrib]; apply sum_congr rfl
    intro i _; rw [sum_range_succ]; ring

end InformationTheory

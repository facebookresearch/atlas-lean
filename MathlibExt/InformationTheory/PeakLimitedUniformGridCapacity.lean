/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Capacity of a peak-limited integer channel with wider uniform noise.**
The input takes integer values $0$ through $K$, with $1\le K\le M$. Add independent noise
uniform on $0$ through $M-1$. For output remainder $r$ modulo $M$, the upper output $r+M$
has mass $q_r/M$ and the lower output has mass $(1-q_r)/M$, where $q_r$ is the input mass
above $r$. The mutual information in nats is the sum of the binary entropies of those tail
probabilities divided by $M$. Capacity is $(K/M)\log 2$, attained only by putting half of
the input mass at each endpoint.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 29 (additive noise) and §5.4, (5.6), p. 97 (capacity).
Proved here: the output-tail entropy formula and the unique peak-limited optimum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem peak_limited_uniform_grid_capacity (K M : ℕ) (hk : 0 < K) (span : K ≤ M)
    (p : ℕ → ℝ) (mass : ∑ i ∈ range (K + 1), p i = 1) :
    let t := fun r : ℕ => ∑ i ∈ range (K+1),if r < i then p i else 0
    let W := fun y : ℕ => (∑ i ∈ range (K+1),if i≤y ∧ y < i+M then p i else 0)/(M:ℝ)
    let H := ∑ r ∈ range M,(negMulLog (W r)+negMulLog (W (r+M)))
    (∀ r < M,W r=(1-t r)/M ∧ W (r+M)=t r/M) ∧
      H-log M=(∑ r ∈ range K,binEntropy (t r))/M ∧ H-log M≤K*log 2/M ∧
      (H-log M=K*log 2/M ↔ ∀ i≤K,p i=if i=0 ∨ i=K then 1/2 else 0) := by
  classical
  intro t W H
  have mp : 0 < (M:ℝ) := by exact_mod_cast hk.trans_le span
  have tails r (hr : K≤r) : t r=0 := sum_eq_zero fun i hi => by
    simp [show ¬r < i by have := mem_range.mp hi; omega]
  have cells r (hr : r < M) : W r=(1-t r)/M ∧ W (r+M)=t r/M := by
    have e i : (if i≤r ∧ r < i+M then p i else 0)+(if r < i then p i else 0)=p i := by
      split_ifs <;> first | omega | ring
    have sum := sum_congr (rfl : range (K+1)=range (K+1)) fun i _ => e i
    rw [sum_add_distrib,mass] at sum
    refine ⟨congrArg (·/(M:ℝ)) (eq_sub_of_add_eq sum),?_⟩
    dsimp only [W,t]; congr 1; apply sum_congr rfl; intro i hi; have := mem_range.mp hi
    split_ifs <;> first | omega | rfl
  have ent r (hr : r < M) : negMulLog (W r)+negMulLog (W (r+M))=
      binEntropy (t r)/M+negMulLog (1/M) := by
    rw [(cells r hr).1,(cells r hr).2,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp_rw [div_eq_mul_inv,negMulLog_mul,negMulLog_one]; ring
  have sumTail : (∑ r ∈ range M,binEntropy (t r))=∑ r ∈ range K,binEntropy (t r) := by
    symm; apply sum_subset (range_mono span); intro r _ no; simp [tails r (by simpa using no)]
  have info : H-log M=(∑ r ∈ range K,binEntropy (t r))/M := by
    dsimp only [H]
    rw [sum_congr rfl (fun i hi => ent i (mem_range.mp hi)),sum_add_distrib,←sum_div,sumTail]
    simp [negMulLog_def,mp.ne']
  have le := sum_le_sum (s:=range K) fun i _ => binEntropy_le_log_two (p:=t i)
  have flat : H-log M=K*log 2/M ↔ ∀ r < K,t r=1/2 := by
    rw [info,div_left_inj₀ mp.ne']; constructor
    · intro eq; have zero : (∑ i ∈ range K,(log 2-binEntropy (t i)))=0 := by
        rw [sum_sub_distrib,eq]; simp
      intro i hi
      have nn j (_ : j∈range K) := sub_nonneg.mpr (binEntropy_le_log_two (p:=t j))
      have z := (sum_eq_zero_iff_of_nonneg nn).mp zero i (mem_range.mpr hi)
      simpa only [one_div] using binEntropy_eq_log_two.mp (sub_eq_zero.mp z).symm
    · intro all
      calc _ = ∑ _ ∈ range K,log 2 := sum_congr rfl fun i hi => by
               rw [all i (mem_range.mp hi),one_div,binEntropy_two_inv]
           _ = _ := by simp
  refine ⟨cells,info,by rw [info]; apply div_le_div_of_nonneg_right _ mp.le; simpa using le,?_⟩
  rw [flat]; constructor
  · intro all i hi
    have diff j (hj : j < K) : t j-t (j+1)=p (j+1) := by
      dsimp only [t]; rw [←sum_sub_distrib]
      have e l : (if j < l then p l else 0)-(if j+1 < l then p l else 0)=
          if l=j+1 then p (j+1) else 0 := by split_ifs <;> first | omega | subst_vars; ring
      simp_rw [e]; simp [show j+1 < K+1 by omega]
    cases i with
    | zero =>
      have e j : (if 0 < j then p j else 0)=p j-(if j=0 then p 0 else 0) := by
        split_ifs <;> first | omega | subst_vars; ring
      have h := all 0 hk; dsimp only [t] at h; simp_rw [e,sum_sub_distrib,mass] at h
      simp at h ⊢; linarith
    | succ j =>
      have z := diff j (by omega); rw [all j (by omega)] at z
      by_cases same : j+1=K
      · rw [same,tails K le_rfl] at z; simp [same,←z]
      · rw [all _ (by omega)] at z; simp [same,←z]
  · intro model r hr; dsimp only [t]; have pt i (hi : i∈range (K+1)) :
        (if r < i then p i else 0)=if i=K then 1/2 else 0 := by
      rw [model i (mem_range_succ_iff.mp hi)]; split_ifs <;> first | omega | rfl
    rw [sum_congr rfl pt]; simp

end InformationTheory

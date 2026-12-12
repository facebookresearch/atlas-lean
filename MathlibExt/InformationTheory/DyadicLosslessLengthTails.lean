/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals

namespace InformationTheory
open Finset
open scoped ENNReal

private lemma top_prefix (p : ℕ → ℝ≥0∞) (hp : Antitone p) (s : Finset ℕ) (m : ℕ)
    (h : s.card ≤ m) : ∑ i ∈ s, p i ≤ ∑ i ∈ range m, p i := by
  classical
  let e := s.orderIsoOfFin rfl
  have ge (j : ℕ) : ∀ hj : j < s.card, j ≤ (e ⟨j,hj⟩).val := by
    induction j with
    | zero => intro _;exact Nat.zero_le _
    | succ j ih =>
      intro hj;have h₀ : j < s.card := by omega
      have lt := e.strictMono (show (⟨j,h₀⟩ : Fin s.card) < ⟨j+1,hj⟩ from Nat.lt_succ_self j)
      exact Nat.succ_le_of_lt ((ih h₀).trans_lt lt)
  calc
    _ = ∑ i : Fin s.card,p (e i) :=
      (sum_coe_sort s p).symm.trans (e.toEquiv.sum_comp (fun i : s => p i)).symm
    _ ≤ ∑ i : Fin s.card, p i.val := sum_le_sum fun i _ => hp (ge i.val i.isLt)
    _ = ∑ i ∈ range s.card, p i := Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := sum_le_sum_of_subset (range_mono h)

private lemma outside (p : ℕ → ℝ≥0∞) (pn : ∑' i, p i = 1) (s : Finset ℕ) :
    (∑' i, if i ∈ s then 0 else p i) = 1 - ∑ i ∈ s, p i := by
  classical
  have eq : (∑' i, if i ∈ s then p i else 0) = ∑ i ∈ s, p i := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [hi])];apply sum_congr rfl;intro i hi;simp [hi]
  have total : (∑' i, if i ∈ s then 0 else p i) + (∑ i ∈ s, p i) = 1 := by
    rw [← eq, ← tsum_add,← pn];apply tsum_congr;intro i;split_ifs <;> simp
  have fin : (∑ i ∈ s,p i) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top;rw [←pn];exact sum_le_tsum s
  exact ENNReal.eq_sub_of_add_eq fin total

/-- **Optimal one-to-one binary compression has an exact dyadic tail sum.**
Order a countable source by decreasing probability, numbering symbols from zero. Index binary
strings first by length and then lexicographically, starting with the empty string. String
$j$ has length $\lfloor\log_2(j+1)\rfloor$: its bits follow the leading one of $j+1$.
The identity assignment minimizes the probability of exceeding each length cutoff among all
injections into these strings. Its minimum expected length is the sum over $k\ge1$ of the
source mass at ranks $i+1\ge2^k$. The identity holds even if the expectation is infinite;
there is no prefix-free requirement.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.1, p. 265, asks for the dyadic series for optimal
mean length. The proof gives the simultaneous tail converse for every injective assignment.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dyadic_lossless_length_tails (p : ℕ → ℝ≥0∞) (hp : Antitone p) (pn : ∑' i, p i = 1) :
    let len := fun j => Nat.log 2 (j+1)
    let cost := fun c : ℕ → ℕ => ∑' i, p i * (len (c i) : ℝ≥0∞)
    let tail := fun k : ℕ => ∑' i, if 2^(k+1) ≤ i+1 then p i else 0
    (∀ (c : ℕ → ℕ), Function.Injective c → ∀ k : ℕ,
      tail k ≤ ∑' i, if k < len (c i) then p i else 0) ∧
      cost id = ∑' k, tail k ∧ IsLeast {z | ∃ c : ℕ → ℕ, Function.Injective c ∧ cost c=z}
        (∑' k, tail k) := by
  classical
  intro len cost tail
  have cut (k j : ℕ) : k < len j ↔ 2^(k+1) ≤ j+1 :=
    Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero j)
  have lay (c : ℕ → ℕ) : cost c = ∑' k, ∑' i, if k < len (c i) then p i else 0 := by
    rw [tsum_comm];apply tsum_congr;intro i
    rw [tsum_eq_sum (s := range (len (c i)))
      (fun k hk => by simp [show ¬k < len (c i) by simpa using hk])]
    simp only [sum_congr rfl (fun k (hk : k ∈ range (len (c i))) =>
      (ite_eq_left (mem_range.mp hk) : (if k<len (c i) then p i else 0)=p i)),
      sum_const,card_range,nsmul_eq_mul,mul_comm]
  have T (c : ℕ → ℕ) (hc : Function.Injective c) (k : ℕ) :
      tail k ≤ ∑' i, if k < len (c i) then p i else 0 := by
    let m := 2^(k+1)-1
    let s := (range m).preimage c hc.injOn
    have powpos : 0 < 2^(k+1) := Nat.pow_pos (by decide)
    have A : tail k = 1-∑ i ∈ range m,p i := by
      rw [←outside p pn];apply tsum_congr;intro i;dsimp only [m];simp only [mem_range]
      split_ifs <;> first | rfl | omega
    have B : (∑' i, if k < len (c i) then p i else 0) = 1-∑ i ∈ s,p i := by
      rw [←outside p pn];apply tsum_congr;intro i
      simp only [s,mem_preimage,mem_range,cut];dsimp only [m]
      split_ifs <;> first | rfl | omega
    have size : s.card ≤ m := by
      dsimp only [s];rw [card_preimage];exact (card_filter_le ..).trans_eq (card_range m)
    rw [A,B];exact tsub_le_tsub_left (top_prefix p hp s m size) _
  have E : cost id=∑' k,tail k := by
    rw [lay];apply tsum_congr;intro k;apply tsum_congr;intro i;simp only [id_eq,cut]
  refine ⟨T,E,⟨⟨id,Function.injective_id,E⟩,?_⟩⟩
  rintro _ ⟨c,hc,rfl⟩;rw [lay];exact tsum_le_tsum (T c hc)

end InformationTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Repeated preference changes under geometric sampling

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.3, Computational Problem 2.23, p.
24. Vadhan asks for a uniform average from oracle access. The geometric read and the change of
ordering for equally balanced tapes are local. -/

@[expose] public section

namespace MathlibExt.Probability.GeometricReadoutPreferenceLadder

/-- **Discounted count of ones on an ordered bit tape.**
At zero-based position $i$ a one contributes $q^i$ and a zero contributes nothing.
For $0<q<1$ and equal tape lengths these counts have the same ordering as the chances
of reading a one with a common truncated geometric sampling law.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.3, Computational Problem 2.23, p.
24. Vadhan asks for estimation of an oracle average with uniform sampling. The geometric read is
defined here. -/
def readout (q : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: l => (if b then 1 else 0) + q * readout q l

private theorem cat (q : ℝ) (a b : List Bool) :
    readout q (a ++ b) = readout q a + q ^ a.length * readout q b := by
  induction a with
  | nil => simp [readout]
  | cons x a ih => simp only [List.cons_append, readout, ih, List.length_cons, pow_succ]; ring

private def tapes : ℕ → List Bool × List Bool
  | 0 => ([true, false], [false, true])
  | n + 1 => let p := tapes n; (p.1 ++ p.2 ++ p.2, p.2 ++ p.1 ++ p.1)

private def size (i : ℕ) := 2 * 3^i
private def load (i : ℕ) (q : ℝ) := q ^ size i + (q ^ size i)^2

private theorem pair (n : ℕ) : (tapes n).1.length = size n ∧ (tapes n).2.length = size n ∧
    (tapes n).1.count true = 3^n ∧ (tapes n).2.count true = 3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [tapes, List.length_append, List.count_append, a, b, c, d, size, pow_succ]
    exact ⟨by ring, by ring, by ring, by ring⟩

private theorem gap (n : ℕ) (q : ℝ) : readout q (tapes n).1 - readout q (tapes n).2 =
    (1 - q) * ∏ i ∈ Finset.range n, (1 - load i q) := by
  induction n with
  | zero => simp [tapes, readout]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    simp only [tapes, cat, List.length_append, (pair n).1, (pair n).2.1, pow_add, load]
    ring

private theorem positive_size (i : ℕ) : 0 < size i := by unfold size; positivity
private theorem grow {i j : ℕ} (h : i < j) : size i < size j := by
  unfold size; have z : (3:ℕ)^i < 3^j := pow_lt_pow_right₀ (by decide) h; omega

private theorem rise (i : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : load i a < load i b := by
  have e := pow_lt_pow_left₀ hab ha (positive_size i).ne'
  have k : 0 ≤ a ^ size i := by positivity
  dsimp [load]; nlinarith [mul_pos (sub_pos.mpr e) (by linarith : 0 < b^size i + a^size i)]

private theorem exists_break (i : ℕ) : ∃ q ∈ Set.Ioo (0:ℝ) 1, load i q = 1 := by
  have z : load i 0 = 0 := by simp [load, zero_pow (positive_size i).ne']
  have o : load i 1 = 2 := by norm_num [load]
  have c : Continuous (load i) := by unfold load; fun_prop
  obtain ⟨q, ⟨l,u⟩, e⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show (1:ℝ) ∈ Set.Icc (load i 0) (load i 1) by rw [z,o]; constructor <;> norm_num)
  exact ⟨q, ⟨lt_of_le_of_ne l (fun h ↦ by rw [← h,z] at e; norm_num at e),
    lt_of_le_of_ne u (fun h ↦ by rw [h,o] at e; norm_num at e)⟩,e⟩

/-- **Two balanced tapes can reverse their ordering at arbitrarily many persistence levels.**
For every $n$, there are two tapes of length $2·3^n$, each with exactly $3^n$ ones,
and a strictly increasing sequence of thresholds in $(0,1)$. For a persistence $q$
strictly inside that interval, the readouts tie exactly at the first $n$ thresholds.
Away from ties the advantage has sign $(-1)^k$ when precisely $k$ thresholds have
been passed. Threshold $j$ solves $u+u^2=1$ with $u=q^{2·3^j}$.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.3, Computational Problem 2.23, p.
24. Vadhan's sampling problem targets a uniform mean. The two-tape construction and its reversals
are proved here. -/
theorem ladder (n : ℕ) : ∃ A B : List Bool, ∃ c : ℕ → ℝ,
    A.length = 2 * 3^n ∧ B.length = 2 * 3^n ∧ A.count true = 3^n ∧ B.count true = 3^n ∧
    StrictMono c ∧ (∀ i, c i ∈ Set.Ioo 0 1 ∧ c i ^ (2 * 3^i) + (c i ^ (2 * 3^i))^2 = 1) ∧
    ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      (readout q A = readout q B ↔ ∃ i < n, q = c i) ∧
      ((∀ i < n, q ≠ c i) → 0 < (-1 : ℝ) ^ ((Finset.range n).filter (fun i ↦ c i < q)).card *
        (readout q A - readout q B)) := by
  classical
  choose c hc he using exists_break
  have inc : StrictMono c := by
    intro i j hij
    have z := pow_lt_pow_right_of_lt_one₀ (hc i).1 (hc i).2 (grow hij)
    have nn : 0 ≤ (c i) ^ size j := pow_nonneg (hc i).1.le _
    have h : load j (c i) < load i (c i) := by
      unfold load
      nlinarith [mul_pos (sub_pos.mpr z)
        (by linarith : 0 < (c i)^size i + (c i)^size j)]
    by_contra! no
    rcases no.eq_or_lt with eq | lt
    · rw [← eq] at h; linarith [he j,show load i (c j) = 1 by rw [eq,he i]]
    · have bad := rise j (hc j).1.le lt; linarith [he i, he j]
  refine ⟨_,_,c,(pair n).1,(pair n).2.1,(pair n).2.2.1,(pair n).2.2.2,inc,
    fun i ↦ ⟨hc i, he i⟩,?_⟩
  intro q hq
  have cmp (i : ℕ) : (load i q = 1 ↔ q = c i) := by
    constructor
    · intro e; rcases lt_trichotomy q (c i) with h | h | h
      · linarith [rise i hq.1.le h,he i]
      · exact h
      · linarith [rise i (hc i).1.le h,he i]
    · rintro rfl; exact he i
  constructor
  · rw [← sub_eq_zero, gap, mul_eq_zero]; simp only [Finset.prod_eq_zero_iff,
      Finset.mem_range, sub_eq_zero]; constructor
    · rintro (e | ⟨i,hi,e⟩)
      · linarith [hq.2]
      · exact ⟨i,hi,(cmp i).1 e.symm⟩
    · rintro ⟨i,hi,h⟩; exact Or.inr ⟨i,hi,((cmp i).2 h).symm⟩
  · intro avoid; rw [gap]; have pos : 0 < 1-q := by linarith [hq.2]
    have sign (k : ℕ) (hk : k ≤ n) : 0 < (-1 : ℝ) ^ ((Finset.range k).filter
        (fun i ↦ c i < q)).card * ∏ j ∈ Finset.range k, (1 - load j q) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have prev := ih (by omega); rw [Finset.prod_range_succ,Finset.range_add_one,
          Finset.filter_insert]
        by_cases h : c k < q
        · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
          rw [pow_succ]; have neg := rise k (hc k).1.le h
          have := mul_pos prev (show 0 < load k q - 1 by linarith [he k]); linarith
        · rw [ite_eq_right h]; have l := lt_of_le_of_ne (le_of_not_gt h) (avoid k (by omega))
          have lt := rise k hq.1.le l
          have := mul_pos prev (show 0 < 1-load k q by linarith [he k]); linarith
    have := mul_pos pos (sign n le_rfl); linarith

end MathlibExt.Probability.GeometricReadoutPreferenceLadder

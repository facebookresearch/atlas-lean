/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSums
import MathlibExt.Combinatorics.Additive.YangChen

/-!
# Sharp lower bound for bounded subsequence sums with both signs and zero

For strictly increasing negative and positive blocks with positive multiplicities, `1 ≤ n ≤ p`,
`h = ∑ i, tn i + tz + ∑ j, tp j`, `1 ≤ α`, and `α + β + 1 ≤ h`, the bounded subsequence sums
satisfy the Yang–Chen bound with zero capacity
`h - α - β + tz`. Padding and permuting the zero coordinate prove the lower bound; translating
a Yang–Chen extremizer proves sharpness.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, Theorem 16.
-/

namespace MetaMathlibExt

private theorem append_cons_eq_insertNth {A : Type*} {n p : ℕ} (c : Fin n → A)
    (a : A) (d : Fin p → A) :
    Fin.append c (Fin.cons a d) =
      (Fin.natAdd n (0 : Fin (p + 1))).insertNth a (Fin.append c d) := by
  apply Fin.eq_insertNth_iff.mpr
  constructor
  · simp
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt]
      · simp only [Fin.castSucc_castAdd, Fin.append_left]
      · simpa only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
          Fin.val_zero, Nat.add_zero] using j.isLt
    · rw [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc]
      · simp only [Fin.succ_natAdd, Fin.append_right, Fin.cons_succ]
      · exact Nat.le_add_right n j.val

private theorem strictMono_signed {n p : ℕ} (c : Fin n → ℤ) (d : Fin p → ℤ)
    (hc : StrictMono c) (hcneg : ∀ i, c i < 0) (hd : StrictMono d) (hdpos : ∀ i, 0 < d i) :
    StrictMono (Fin.append c (Fin.cons 0 d)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases hj : j.val + 1 < n
    · let k : Fin n := ⟨j.val + 1, hj⟩
      have heq : (Fin.castAdd p j).succ = k.castAdd (p + 1) := by ext; rfl
      rw [Fin.castSucc_castAdd, heq, Fin.append_left, Fin.append_left]
      exact hc (by change j.val < j.val + 1; omega)
    · have heq : (Fin.castAdd p j).succ = Fin.natAdd n (0 : Fin (p + 1)) := by
        ext
        simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
        omega
      rw [Fin.castSucc_castAdd, heq, Fin.append_left, Fin.append_right, Fin.cons_zero]
      exact hcneg j
  · rw [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right, Fin.append_right]
    exact (Fin.strictMono_cons.mpr ⟨hdpos, hd⟩) Fin.castSucc_lt_succ

/-- **Lower bound for bounded subsequence sums of a mixed-sign sequence containing zero.** Let
$1 \le n \le p$, let $t_0, \dots, t_{n-1}$, $t_n$ and $t_{n+1}, \dots, t_{n+p}$ be positive
integers, let $h = t_0 + t_1 + \dots + t_{n+p}$, and let $\alpha, \beta$ be natural numbers with
$1 \le \alpha$ and $\alpha + \beta \le h - 1$. Put
$\bar r = (t_0, \dots, t_{n-1}, h - \alpha - \beta + t_n, t_{n+1}, \dots, t_{n+p})$. For integers
$c_0 < \dots < c_{n-1} < 0 < d_1 < \dots < d_p$, let $\mathcal{A}$ be the sequence in which
$c_i$ occurs $t_i$ times, $0$ occurs $t_n$ times and $d_j$ occurs $t_{n+j}$ times. Then
$|\Sigma^{\beta}_{\alpha}(\mathcal{A})| \ge L(\bar r, h - \beta)$ for all such $c$ and $d$, and
equality holds for some such $c$ and $d$. Here $\Sigma^{\beta}_{\alpha}(\mathcal{A})$ is the set
of sums of subsequences of $\mathcal{A}$ with at least $\alpha$ and at most $h - \beta$ terms, and
$L$ is the Yang–Chen bound.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 16 (`integers-2024-A116-thm-16`). -/
public theorem card_boundedSubsequenceSums_ge_mixedSign_zero {n p : ℕ} (hn : 1 ≤ n)
    (hnp : n ≤ p) (tn : Fin n → ℕ) (tz : ℕ) (tp : Fin p → ℕ) (htn : ∀ i, 0 < tn i)
    (htz : 0 < tz) (htp : ∀ j, 0 < tp j) (h : ℕ) (hh : h = ∑ i, tn i + tz + ∑ j, tp j)
    (α β : ℕ) (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ h) :
    (∀ (c : Fin n → ℤ) (d : Fin p → ℤ), StrictMono c → (∀ i, c i < 0) → StrictMono d →
      (∀ j, 0 < d j) →
      yangChenBound (Fin.append tn (Fin.cons (h - α - β + tz) tp)) (h - β) ≤
        (boundedSubsequenceSums α β (repetitionSequence c tn + Multiset.replicate tz 0 +
          repetitionSequence d tp)).card) ∧
    ∃ (c : Fin n → ℤ) (d : Fin p → ℤ), StrictMono c ∧ (∀ i, c i < 0) ∧ StrictMono d ∧
      (∀ j, 0 < d j) ∧
      ((boundedSubsequenceSums α β (repetitionSequence c tn + Multiset.replicate tz 0 +
          repetitionSequence d tp)).card : ℤ) =
        yangChenBound (Fin.append tn (Fin.cons (h - α - β + tz) tp)) (h - β) := by
  have _ := hn
  have _ := hnp
  let r := Fin.append tn (Fin.cons (h - α - β + tz) tp)
  have hr : ∀ i, 0 < r i := by
    rw [Fin.forall_fin_add (m := n) (n := p + 1)]
    simpa only [r, Fin.append_left, Fin.append_right, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ] using And.intro htn (And.intro (by omega) htp)
  have hcap : h - β ≤ ∑ i, r i := by
    simp only [r, Fin.sum_univ_add, Fin.sum_univ_succ, Fin.append_left, Fin.append_right,
      Fin.cons_zero, Fin.cons_succ]
    omega
  have hrewrite (c : Fin n → ℤ) (d : Fin p → ℤ) (hc : StrictMono c) (hcneg : ∀ i, c i < 0)
      (hd : StrictMono d) (hdpos : ∀ j, 0 < d j) :
      boundedSubsequenceSums α β (repetitionSequence c tn + Multiset.replicate tz 0 +
        repetitionSequence d tp) =
        generalizedHFoldSumset (Fin.append c (Fin.cons 0 d)) r (h - β) := by
    have hinj : Function.Injective (Fin.append c d) :=
      Fin.append_injective_iff.mpr ⟨hc.injective, hd.injective,
        fun i j => ((hcneg i).trans (hdpos j)).ne⟩
    have hnonzero (i : Fin (n + p)) : Fin.append c d i ≠ 0 := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using (hcneg j).ne
      · simpa only [Fin.append_right] using (hdpos j).ne'
    let t : Fin (n + p + 1) → ℕ := Fin.cons tz (Fin.append tn tp)
    have ht : ∀ i, 0 < t i := by
      rw [Fin.forall_fin_succ]
      refine ⟨htz, ?_⟩
      rw [Fin.forall_fin_add]
      simpa only [t, Fin.cons_succ, Fin.append_left, Fin.append_right] using And.intro htn htp
    have hsum : h = ∑ i, t i := by
      simpa only [t, Fin.sum_univ_succ, Fin.sum_univ_add, Fin.cons_zero, Fin.cons_succ,
        Fin.append_left, Fin.append_right, add_comm, add_left_comm] using hh
    have hsequence : repetitionSequence c tn + Multiset.replicate tz 0 +
        repetitionSequence d tp = repetitionSequence (Fin.cons 0 (Fin.append c d)) t := by
      rw [add_comm (repetitionSequence c tn), add_assoc, ← repetitionSequence_append]
      simp only [repetitionSequence, t, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hsequence, boundedSubsequenceSums_eq_generalizedHFoldSumset_of_zero_mem
      _ hinj hnonzero t ht h hsum α β hα (by omega) (by omega)]
    simp only [t, Fin.cons_zero, Fin.tail_cons]
    let z := Fin.natAdd n (0 : Fin (p + 1))
    have hvalues := Fin.insertNth_comp_cycleRange_symm z (0 : ℤ) (Fin.append c d)
    have hcapacities := Fin.insertNth_comp_cycleRange_symm z (h - α - β + tz)
      (Fin.append tn tp)
    rw [← hvalues, ← hcapacities, ← append_cons_eq_insertNth, ← append_cons_eq_insertNth,
      generalizedHFoldSumset_comp_perm]
  obtain ⟨hlower, a, ha, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge r hr (h - β) (by omega) hcap
  constructor
  · intro c d hc hcneg hd hdpos
    rw [hrewrite c d hc hcneg hd hdpos]
    exact hlower _ (strictMono_signed c d hc hcneg hd hdpos)
  · let z := Fin.natAdd n (0 : Fin (p + 1))
    let c (i : Fin n) := a (i.castAdd (p + 1)) - a z
    let d (j : Fin p) := a (Fin.natAdd n j.succ) - a z
    have hc : StrictMono c := fun _ _ hij =>
      sub_lt_sub_right (ha (Fin.strictMono_castAdd _ hij)) _
    have hd : StrictMono d := fun _ _ hij =>
      sub_lt_sub_right (ha (Fin.strictMono_natAdd _ (Fin.succ_lt_succ_iff.mpr hij))) _
    have hcneg (i : Fin n) : c i < 0 := sub_neg.mpr (ha (by
      simpa only [z, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
        using i.isLt))
    have hdpos (j : Fin p) : 0 < d j :=
      sub_pos.mpr (ha (Fin.strictMono_natAdd _ (Fin.succ_pos j)))
    have hshift : Fin.append c (Fin.cons 0 d) = fun i => a i - a z := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [c]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [z]
        · simp [d]
    refine ⟨c, d, hc, hcneg, hd, hdpos, ?_⟩
    rw [hrewrite c d hc hcneg hd hdpos, hshift, card_generalizedHFoldSumset_sub_const]
    exact heq

end MetaMathlibExt

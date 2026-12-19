/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Replication and unpaid promises in a circle of workshops -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairWorkshopReplication
open Finset

/-- **Output from a roster of singles and neighboring teams.** For $N$ types
$0,\dots,N-1$, the output is $\sum_{i=0}^{N-1}\big((e_i+e_{i+1})a_i+s_i(a_i-d_i)\big)$.
Here a worker of type $i$ contributes $a_i$ in a team and earns $a_i-d_i$ alone, $e_i$
counts the teams joining types $i-1$ and $i$, $s_i$ counts the type-$i$ singles, and the
count to the right of type $N-1$ is $e_N$. Thus each team contributes the sum of its
members' productivities, not a separate premium for each incident link.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, compares joint production
with what a group can secure separately. The ring technology is specified here. -/
def output (N : ℕ) (a d : ℕ → ℝ) (e s : ℕ → ℕ) :=
  ∑ i ∈ range N, (((e i : ℝ) + e (i + 1)) * a i + s i * (a i - d i))

/-- **Replication can change the outside subsidy even when no wage changes.** Place
$2k+3$ types $0,\dots,2k+2$ on a circle: type $i$ neighbours type $i+1$, and type $2k+2$
neighbours type $0$. Index $2k+3$ stands for $0$, so $a_{2k+3}=a_0$, $e_{2k+3}=e_0$ and
$w_{2k+3}=w_0$. Replicate each type a positive integer $r$ times, and suppose the solo
discounts $d_i$ are nonnegative, with a smallest discount at type $2k+2$. A roster consists
of natural-number counts with $e_i+e_{i+1}+s_i=r$ for every type $i$, so every worker is used
once. Real wages $w$, one per type, are stable when $a_i-d_i\le w_i$ and
$a_i+a_{i+1}\le w_i+w_{i+1}$ for every type $i$: neither an individual nor a neighbouring
pair gains by leaving. The greatest output of a roster is $r\sum_i a_i-d_{2k+2}$ for odd $r$
and $r\sum_i a_i$ for even $r$. The least stable payroll $r\sum_i w_i$ is $r\sum_i a_i$, and
a stable wage vector attains it exactly when $w_i=a_i$ for every type.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, separates coalition
incentives from aggregate resources. The replication formula and rigidity are proved here. -/
theorem shortfall (k r : ℕ) (rep : 0 < r) (a d : ℕ → ℝ)
    (wrap : a (2 * (k + 1) + 1) = a 0) (nonneg : ∀ i ≤ 2 * (k + 1), 0 ≤ d i)
    (low : ∀ i ≤ 2 * (k + 1), d (2 * (k + 1)) ≤ d i) :
    let N := 2 * (k + 1) + 1; let I := range N; let A := (r : ℝ)*∑ i ∈ I, a i
    let roster := fun (e s : ℕ → ℕ) => e N=e 0 ∧ ∀ i ∈ I, e i + e (i + 1) + s i=r
    let stable := fun (w : ℕ → ℝ) => w N=w 0 ∧ ∀ i ∈ I, a i - d i≤w i ∧
      a i + a (i + 1)≤w i + w (i + 1)
    IsGreatest {z | ∃ e s, roster e s ∧ z=output N a d e s} (A - (r % 2 : ℕ) * d (2 * (k + 1))) ∧
      IsLeast {z | ∃ w, stable w ∧ z=(r : ℝ)*∑ i ∈ I, w i} A ∧
      ∀ w, stable w → ((r : ℝ) * (∑ i ∈ I, w i)=A ↔ ∀ i ∈ I, w i=a i) := by
  intro N I A roster stable
  have cyc {f : ℕ → ℝ} (cl : f N=f 0) : ∑ i ∈ I, f (i + 1)=∑ i ∈ I, f i := by
    have e := sum_range_succ' f N; rw [sum_range_succ, cl] at e; dsimp [I]; linarith only [e]
  have cost e s (ok : roster e s) : output N a d e s=A-∑ i ∈ I, (s i : ℝ) * d i := by
    dsimp [output, A]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i hi
    have eq : (e i : ℝ) + e (i + 1) + s i=r := by exact_mod_cast ok.2 i hi
    nlinarith only [congrArg (fun t : ℝ => t * a i) eq]
  have bound e s (ok : roster e s) : (r % 2 : ℕ) * d (2 * (k + 1))≤∑ i ∈ I, (s i : ℝ) * d i := by
    have money := sum_le_sum (s := I) fun i hi => mul_le_mul_of_nonneg_left
      (low i (by change i ∈ range (2 * (k + 1) + 1) at hi; simpa using hi))
      (Nat.cast_nonneg (s i) : (0 : ℝ)≤s i)
    rw [← sum_mul,← Nat.cast_sum] at money
    apply le_trans _ money; apply mul_le_mul_of_nonneg_right _ (nonneg _ le_rfl)
    exact_mod_cast (show r % 2≤∑ i ∈ I, s i by
      have c := sum_range_succ' e N; rw [sum_range_succ, ok.1] at c
      have roll : ∑ i ∈ I, e (i + 1)=∑ i ∈ I, e i := by dsimp [I]; omega
      have count := sum_congr (s₁ := I) rfl fun i hi => ok.2 i hi
      rw [sum_add_distrib, sum_add_distrib, roll, sum_const, smul_eq_mul] at count
      change (∑ i ∈ I, e i) + (∑ i ∈ I, e i) + (∑ i ∈ I, s i)=(range N).card * r at count
      rw [card_range] at count; dsimp [N] at count
      rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at count; omega)
  let e i := if i=N ∨ i % 2=0 then r / 2 else r / 2 + r % 2
  let s i := if i=2 * (k + 1) then r % 2 else 0
  have fits : roster e s := by
    refine ⟨by simp [e], ?_⟩; intro i hi; change i ∈ range (2 * (k + 1) + 1) at hi
    have h := mem_range.mp hi; dsimp only [e, s, N]; split_ifs <;> omega
  have witness : output N a d e s=A - (r % 2 : ℕ) * d (2 * (k + 1)) := by
    rw [cost _ _ fits]; congr 1; dsimp [s, I, N]; rw [sum_range_succ]; simp
  have full : stable a := ⟨wrap, fun i hi => ⟨by
    have := nonneg i (by change i ∈ range (2 * (k + 1) + 1) at hi; simpa using hi)
    linarith, le_rfl⟩⟩
  have econ w (ok : stable w) : (∑ i ∈ I, a i)≤∑ i ∈ I, w i := by
    have comp := sum_le_sum (s := I) fun i hi => (ok.2 i hi).2
    simp only [sum_add_distrib, cyc wrap, cyc ok.1] at comp; linarith only [comp]
  refine ⟨⟨⟨e, s, fits, witness.symm⟩, ?_⟩,⟨⟨a, full, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨e, s, ok, rfl⟩; rw [cost _ _ ok]; linarith only [bound e s ok]
  · rintro _ ⟨w, ok, rfl⟩; exact mul_le_mul_of_nonneg_left (econ w ok) (Nat.cast_nonneg r)
  · intro w ok; constructor
    · intro balance; have rp : (r : ℝ)≠0 := by positivity
      have sums := mul_left_cancel₀ rp balance
      have eqs := (sum_eq_sum_iff_of_le (s := I) fun i hi => (ok.2 i hi).2).1
        (show (∑ i ∈ I, (a i + a (i + 1)))=∑ i ∈ I, (w i + w (i + 1)) by
          rw [sum_add_distrib, sum_add_distrib, cyc wrap, cyc ok.1, sums])
      let z i := w i - a i
      have next i (hi : i<N) : z (i + 1)= -z i := by
        dsimp [z]; linarith only [eqs i (mem_range.mpr hi)]
      have swing i (hi : i≤N) : z i=if i % 2=0 then z 0 else -z 0 := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [next i (by omega), ih (by omega)]
          split_ifs <;> first | rfl | exact neg_neg _ | exfalso; omega
      have cl : z N=z 0 := by dsimp [z]; rw [ok.1, wrap]
      have endval := swing N le_rfl; rw [ite_eq_right (by dsimp [N]; omega)] at endval
      have init : z 0=0 := by linarith only [cl, endval]
      intro i hi; have h := swing i (mem_range.mp hi).le
      rw [init, neg_zero, ite_self] at h; exact sub_eq_zero.mp h
    · intro h; dsimp [A]; rw [sum_congr rfl h]

end MathlibExt.GameTheory.PairWorkshopReplication

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering phase hazards on a cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transitions, pp. 35–36. Vadhan represents a finite walk by
transition probabilities. The periodic stop mechanism and inverse design from phase mass and lap
survival are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PeriodicStopPhaseInversion
open Finset

/-- **Survival to a directed-cycle visit.** At time $t$ a surviving walk stops with
probability $h_t$ and otherwise advances. Thus survival before the next visit is obtained
by multiplying by the probability of advancing, with initial survival one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transitions, pp. 35–36. Vadhan describes finite walk
transitions. Here there is one forward move and one absorbing exit per phase. -/
def live (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => live h i*(1-h i)

/-- **Phase hazards are uniquely determined by the stop law and lap survival.**
Let nonnegative masses on the first $m$ phases sum to one. Fix $0<q<1$ as the chance of
surviving an entire lap. To make the conditional stopping phase within that lap have the
specified law, divide each unconditional stop mass by the survival just before its visit.
These hazards are feasible and unique on the lap. For any periodic extension of the
hazards, stop mass at phase $i$ of lap $k$ is $q^k(1-q)w_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transitions, pp. 35–36. The source studies directed finite
walks; it does not give this inverse prescription. The condition on $q$ ensures that no visit at
which a hazard is recovered has zero survival. -/
theorem recover (m : ℕ) (w : ℕ → ℝ) (nn : ∀ i < m, 0 ≤ w i) (norm : ∑ i ∈ range m, w i = 1)
    (q : ℝ) (pos : 0 < q) (lt : q < 1) :
    let rem := fun i ↦ 1-(1-q)*(∑ j ∈ range i,w j)
    let h := fun i ↦ (1-q)*w i/rem i
    (∀ i,i < m → h i ∈ Set.Icc (0:ℝ) 1 ∧ live h i*h i=(1-q)*w i) ∧ live h m=q ∧
      (∀ g : ℕ → ℝ,(∀ i,i < m → live g i*g i=(1-q)*w i) ↔ ∀ i,i < m → g i=h i) ∧
      ∀ g : ℕ → ℝ,(∀ j,g (m+j)=g j) → (∀ i,i < m → g i=h i) → ∀ k i,i < m →
        live g (k*m+i)*g (k*m+i)=q^k*((1-q)*w i) := by
  intro rem h
  have rp i (le : i ≤ m) : q ≤ rem i := by
    have e := sum_le_sum_of_subset_of_nonneg (f := w) (range_mono le)
      (fun j hj _ ↦ nn j (mem_range.mp hj))
    rw [norm] at e; dsimp [rem]; nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr e)]
  have step i : rem (i+1)=rem i-(1-q)*w i := by dsimp [rem]; rw [sum_range_succ]; ring
  have mass i (hi : i<m) : rem i*h i=(1-q)*w i := by
    dsimp only [h]; field_simp [(pos.trans_le (rp i hi.le)).ne']
  have surv i (hi : i≤m) : live h i=rem i := by
    induction i with
    | zero => simp [live,rem]
    | succ i ih => rw [live,ih (by omega),step,mul_sub,mul_one,mass i (by omega)]
  have lap : live h m=q := by rw [surv m le_rfl]; dsimp [rem]; rw [norm]; ring
  have ltMass i (hi : i<m) : (1-q)*w i ≤ rem i := by linarith [rp (i+1) hi,step i]
  have agree (g : ℕ → ℝ) (eq : ∀ i,i<m → g i=h i) j (hj : j≤m) : live g j=live h j := by
    induction j with
    | zero => rfl
    | succ i ih => rw [live,live,ih (by omega),eq i (by omega)]
  refine ⟨?_,lap,?_,?_⟩
  · intro i hi; refine ⟨⟨div_nonneg (mul_nonneg (by linarith) (nn i hi))
        (pos.trans_le (rp i hi.le)).le,
      (div_le_one (pos.trans_le (rp _ hi.le))).mpr (ltMass i hi)⟩,?_⟩
    rw [surv i hi.le,mass i hi]
  · intro g; constructor
    · intro law i hi
      have same j (hj : j≤m) : live g j=rem j := by
        induction j with
        | zero => simp [live,rem]
        | succ j ih => rw [live,mul_sub,mul_one,law j (by omega),ih (by omega),step]
      apply (eq_div_iff (pos.trans_le (rp i hi.le)).ne').mpr
      rw [mul_comm,← same i hi.le,law i hi]
    · intro eq i hi; rw [agree g eq i hi.le,eq i hi,surv i hi.le,mass i hi]
  · intro g period eq k i hi
    have one j : live g (m+j)=q*live g j := by
      induction j with
      | zero => simp [live,agree g eq m le_rfl,lap]
      | succ j ih => rw [← Nat.add_assoc,live,ih,period,live,mul_assoc]
    have many k j : live g (k*m+j)=q^k*live g j ∧ g (k*m+j)=g j := by
      induction k generalizing j with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul,show k*m+m+j=m+(k*m+j) by omega,one,period,(ih j).1,(ih j).2,pow_succ]
        exact ⟨by ring,rfl⟩
    rw [(many k i).1,(many k i).2,mul_assoc,agree g eq i hi.le,eq i hi,surv i hi.le,mass i hi]

end MathlibExt.Probability.PeriodicStopPhaseInversion

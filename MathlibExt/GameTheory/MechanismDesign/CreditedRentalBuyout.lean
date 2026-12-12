/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Rental payments partially credited against a later buyout -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CreditedRentalBuyout
open Finset

/-- **Expected cash paid by a usage horizon.** The cash purchase price is $m$ daily rents,
with rent normalized to one. At the beginning of day $j+1$, each of the $j$ past rent
payments earns credit $e$ against purchase. Write $F_j$ for the probability of having
bought by the end of day $j$. Everyone who has not bought pays either one rent or the
buyout price $m-ej$ instead. Summing these actual expected payments through $t$ days
gives the account below. The customer does not know when usage ends; its purchase-time
lottery is independent of that horizon.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.2, p. 317, sets up sequential
choices. The credited rental and expected cost are defined here. -/
def cash (m : ℕ) (e : ℝ) (F : ℕ → ℝ) (t : ℕ) :=
  ∑ j ∈ range t, ((1 - F j) + (m - 1 - e * j) * (F (j + 1) - F j))

/-- **Unique minimax buyout lottery with partial rental credit.** Let integer $m≥2$ and
$0≤e<1$. Require purchase no later than day $m$ if usage continues. Clairvoyant cost
at horizon $t$ is $\min(t,m)$. It suffices to test days one through $m$, since both
costs are constant afterwards. Set $A_0=1$ and multiply successively by
$1+1/(m-1-ej)$ for $0≤j<m$. The least guaranteed cost ratio is $1+1/(A_m-1)$.
The only attaining cumulative purchase probabilities through day $m$ are
$F_t=(A_t-1)/(A_m-1)$. They equalize the relative cost at every nonempty tested horizon.
No claim about a purchase schedule outside this finite class is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.2, p. 317, compares sequential
choices with alternatives. The rental contract and competitive guarantee are derived here. -/
theorem minimax (m : ℕ) (long : 2 ≤ m) (e : ℝ) (credit : e ∈ Set.Ico 0 1) :
    let D := fun j : ℕ => (m : ℝ) - 1 - e * j
    let A := fun t => ∏ j ∈ range t, (1 + (D j)⁻¹)
    let s := 1 / (A m - 1); let X := fun t => s * (A t - 1)
    let valid := fun F : ℕ → ℝ => F 0=0 ∧ F m=1 ∧ ∀ j < m, F j ≤ F (j + 1)
    let covers := fun F B => ∀ t ≤ m, cash m e F t ≤ B * t
    valid X ∧ (∀ t ≤ m, cash m e X t=(1 + s) * t) ∧
      IsLeast {B | ∃ F, valid F ∧ covers F B} (1 + s) ∧
      (∀ F, valid F → (covers F (1 + s) ↔ ∀ t ≤ m, F t=X t)) := by
  intro D A s X valid covers
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast long
  have dp j (jm : j < m) : 0 < D j := by
    have le : (j : ℝ) ≤ m - 1 := by exact_mod_cast (show (j:ℤ) ≤ (m:ℤ) - 1 by omega)
    dsimp [D]; nlinarith only [le, m2, credit.2, mul_nonneg credit.1 (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr credit.2.le) (show 0 ≤ (m : ℝ) - 2 by linarith)]
  have a0 : A 0=1 := by simp [A]
  have step t : A (t + 1)=A t * (1 + (D t)⁻¹) := prod_range_succ ..
  have up t (tm : t ≤ m) : 1 ≤ A t := by
    induction t with
    | zero => rw [a0]
    | succ j ih =>
      rw [step]; have a := ih (by omega); have b := inv_pos.mpr (dp j (by omega))
      nlinarith only [a, mul_nonneg (show 0 ≤ A j by linarith only [a]) b.le]
  have strict j (jm : j<m) : A j < A (j + 1) := by
    rw [step]
    nlinarith only [mul_pos (show 0 < A j by linarith [up j jm.le]) (inv_pos.mpr (dp j jm))]
  have am : 1 < A m := by
    have z := strict (m - 1) (by omega); rw [show m - 1 + 1=m by omega] at z
    exact (up _ (by omega)).trans_lt z
  have sp : 0 < s := div_pos zero_lt_one (sub_pos.mpr am)
  have x0 : X 0=0 := by simp [X, a0]
  have xm : X m=1 := by dsimp [X, s]; field_simp [(sub_pos.mpr am).ne']
  have path : valid X := by
    refine ⟨x0, xm, ?_⟩; intro j jm; dsimp [X]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (strict j jm).le _) sp.le
  have inc j (jm : j<m) : D j * (X (j + 1) - X j)=s + X j := by
    dsimp [X]; rw [step]; field_simp [(dp j jm).ne']; ring
  have exactCost t (tm : t ≤ m) : cash m e X t=(1 + s) * t := by
    induction t with
    | zero => simp [cash]
    | succ j ih =>
      change (∑ i ∈ range (j + 1), _)=_; rw [sum_range_succ]
      change cash m e X j + ((1 - X j) + D j * (X (j + 1) - X j))=_
      rw [inc j (by omega), ih (by omega)]; push_cast; ring
  have parts F (start : F 0=0) t : cash m e F (t + 1)=(t + 1 : ℕ) + D t * F (t + 1)-
      (1 - e)*∑ j ∈ range (t + 1), F j := by
    induction t with
    | zero => simp [cash, start, D]
    | succ j ih =>
      change (∑ i ∈ range (j + 1 + 1), _)=_; rw [sum_range_succ]
      change cash m e F (j + 1) + ((1 - F (j + 1)) + D (j + 1) * (F (j + 2) - F (j + 1)))=_
      rw [ih, sum_range_succ F (j + 1)]; dsimp [D]; push_cast; ring
  have dominate F (validF : valid F) (ok : covers F (1 + s)) t (tm : t ≤ m) : F t ≤ X t := by
    induction t using Nat.strong_induction_on with
    | ind t ih => cases t with
      | zero => rw [validF.1, x0]
      | succ j => have all : ∑ i ∈ range (j + 1), F i ≤ ∑ i ∈ range (j + 1), X i :=
                    sum_le_sum (fun i hi => ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans tm))
                  have h := ok (j + 1) tm; rw [parts F validF.1 j] at h
                  have z := exactCost (j + 1) tm; rw [parts X x0 j] at z
                  apply (mul_le_mul_iff_right₀ (dp j (by omega))).1
                  linarith only [h, z, mul_le_mul_of_nonneg_left all (sub_nonneg.mpr credit.2.le)]
  have full F (v : valid F) (ok : covers F (1 + s)) t (tm : t ≤ m) : F t=X t := by
    rcases eq_or_lt_of_le tm with e|e
    · rw [e, v.2.1, xm]
    · let j := m - 1; have last : j + 1=m := by dsimp [j]; omega
      have p := parts F v.1 j; have z := parts X x0 j; rw [last] at p z
      rw [v.2.1] at p; rw [xm] at z; have hi := ok m le_rfl; have eq := exactCost m le_rfl
      have sums : (∑ i ∈ range m, X i) ≤ ∑ i ∈ range m, F i := by
        apply (mul_le_mul_iff_right₀ (sub_pos.mpr credit.2)).1; linarith only [p, z, eq, hi]
      have all := sum_le_sum (fun i (h : i ∈ range m) => dominate F v ok i (mem_range.mp h).le)
      exact (sum_eq_sum_iff_of_le
        (fun i (h : i ∈ range m) => dominate F v ok i (mem_range.mp h).le)).1
        (le_antisymm all sums) t (mem_range.mpr e)
  have same F (eq : ∀ t ≤ m, F t=X t) t (tm : t ≤ m) : cash m e F t=cash m e X t := by
    apply sum_congr rfl; intro j hj; have h := mem_range.mp hj
    rw [eq j (by omega), eq (j + 1) (by omega)]
  refine ⟨path, exactCost,⟨⟨X, path, fun t tm => (exactCost t tm).le⟩, ?_⟩, ?_⟩
  · rintro B ⟨F, v, h⟩; by_contra! low; have bound : covers F (1 + s) := fun t tm =>
      (h t tm).trans (mul_le_mul_of_nonneg_right low.le (Nat.cast_nonneg _))
    have c := same F (full F v bound) 1 (by omega); have k := h 1 (by omega)
    rw [c, exactCost 1 (by omega)] at k; simpa using low.not_ge (by simpa using k)
  · intro F v; exact ⟨full F v, fun eq t tm => (same F eq t tm).trans_le (exactCost t tm).le⟩

end MathlibExt.GameTheory.CreditedRentalBuyout

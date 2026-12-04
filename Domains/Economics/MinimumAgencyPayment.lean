/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.HiddenAction
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# Minimum expected payments in finite hidden-action agency

One linear program per target action minimizes its conditional expected wage. The variables
are the outcome wages, not payments indexed by the hidden action. Incentive rows are indexed
by distinct rivals. An explicit reservation-utility row can be omitted when the outside
option is zero and there is a zero-cost action. Maximizing profit over the feasible programs
also makes the winning action compatible with principal-favorable tie-breaking.

Sources: Dütting, Roughgarden and Talgam-Cohen, *Simple versus Optimal Contracts*, Appendix A,
(11); Dütting, Feldman and Talgam-Cohen, *Algorithmic Contract Theory: A Survey*, Proposition 3.1,
Figure 3 and Remark 3.2.
-/

@[expose] public section

namespace Domains.Economics.HiddenAction.Model

open MathlibExt.Economics.ExpectedUtility
open scoped Matrix

variable {A O : Type*} (M : Model A O)

/-- The weak IC row for rival `j` is its probability vector minus the target's. -/
noncomputable def minPayMatrix (a : A) : Matrix {j : A // j ≠ a} O ℝ :=
  fun j o => (M.law j).weights o - (M.law a).weights o

/-- The right-hand side of a weak IC row is the rival's cost minus the target's. -/
noncomputable def minPayBound (a : A) : {j : A // j ≠ a} → ℝ :=
  fun j => M.cost j - M.cost a

/-- Maximizing the negative target probabilities dotted with wages minimizes expected pay. -/
noncomputable def minPayObjective (a : A) : O → ℝ := fun o => -(M.law a).weights o

variable [Fintype O]

/-- The max-convention objective is exactly minus the expected wage conditional on `a`. -/
theorem minPayObjective_dotProduct (a : A) (w : O → ℝ) :
    M.minPayObjective a ⬝ᵥ w = -M.payment w a := by
  simp only [minPayObjective, dotProduct, payment, expectedUtility, neg_mul,
    Finset.sum_neg_distrib]

/-- The coefficient matrix computes the expected wage difference for each rival. -/
theorem minPayMatrix_mulVec (a : A) (w : O → ℝ) (j : {j : A // j ≠ a}) :
    ((M.minPayMatrix a).mulVec w) j = M.payment w j - M.payment w a := by
  simp only [minPayMatrix, Matrix.mulVec, dotProduct, payment, expectedUtility, sub_mul,
    Finset.sum_sub_distrib]

/-- Feasibility of the IC-only LP is exactly limited liability and weak best response. -/
theorem minPay_feasible_iff (a : A) (w : O → ℝ) :
    ((∀ o, 0 ≤ w o) ∧ ∀ j, ((M.minPayMatrix a).mulVec w) j ≤ M.minPayBound a j) ↔
      LimitedLiability w ∧ M.BestResponse w a := by
  constructor
  · rintro ⟨hw, hic⟩
    refine ⟨hw, fun j => ?_⟩
    by_cases h : j = a
    · rw [h]
    · have hj := hic ⟨j, h⟩
      rw [minPayMatrix_mulVec, minPayBound] at hj
      unfold agentUtility
      linarith
  · rintro ⟨hw, ha⟩
    refine ⟨hw, fun j => ?_⟩
    have hj := ha j
    rw [minPayMatrix_mulVec, minPayBound]
    unfold agentUtility at hj
    linarith

/-- Extend the incentive matrix by a reservation-utility row at `none`. -/
noncomputable def minPayIRMatrix (a : A) : Matrix (Option {j : A // j ≠ a}) O ℝ
  | none => M.minPayObjective a
  | some j => M.minPayMatrix a j

/-- The reservation row is `-Qₐ · w ≤ -(outside + cₐ)`; all rival bounds are unchanged. -/
noncomputable def minPayIRBound (outside : ℝ) (a : A) : Option {j : A // j ≠ a} → ℝ
  | none => -(outside + M.cost a)
  | some j => M.minPayBound a j

/-- The extra row enforces weak participation for any real outside utility. -/
theorem minPayIR_feasible_iff (outside : ℝ) (a : A) (w : O → ℝ) :
    ((∀ o, 0 ≤ w o) ∧
      ∀ j, ((M.minPayIRMatrix a).mulVec w) j ≤ M.minPayIRBound outside a j) ↔
      LimitedLiability w ∧ M.BestResponse w a ∧ M.Participates outside w a := by
  have hir : (M.minPayObjective a ⬝ᵥ w) ≤ -(outside + M.cost a) ↔
      M.Participates outside w a := by
    rw [minPayObjective_dotProduct, Participates, agentUtility, neg_le_neg_iff, le_sub_iff_add_le]
  constructor
  · rintro ⟨hw, h⟩
    have hbr := (M.minPay_feasible_iff a w).1 ⟨hw, fun j => h (some j)⟩
    exact ⟨hw, hbr.2, hir.1 (h none)⟩
  · rintro ⟨hw, hbr, hp⟩
    have h := (M.minPay_feasible_iff a w).2 ⟨hw, hbr⟩
    exact ⟨hw, fun j => Option.rec (hir.2 hp) h.2 j⟩

-- The existing duality results use `Fin` on both axes. Reindex only at this boundary.
private theorem exists_matrix_max [Finite A] (L : Matrix A O ℝ) (b : A → ℝ)
    (c : O → ℝ) (hfeas : ∃ w : O → ℝ, (∀ o, 0 ≤ w o) ∧ ∀ j, (L.mulVec w) j ≤ b j)
    (hbd : ∀ w : O → ℝ, (∀ o, 0 ≤ w o) → c ⬝ᵥ w ≤ 0) :
    ∃ w : O → ℝ, (∀ o, 0 ≤ w o) ∧ (∀ j, (L.mulVec w) j ≤ b j) ∧
      ∀ v : O → ℝ, (∀ o, 0 ≤ v o) → (∀ j, (L.mulVec v) j ≤ b j) → c ⬝ᵥ v ≤ c ⬝ᵥ w := by
  let := Fintype.ofFinite A
  let er := Fintype.equivFin A
  let eo := Fintype.equivFin O
  let L' := Matrix.reindex er eo L
  let b' := b ∘ er.symm
  let c' := c ∘ eo.symm
  have hmul (x : Fin (Fintype.card O) → ℝ) (j : Fin (Fintype.card A)) :
      (L'.mulVec x) j = (L.mulVec (x ∘ eo)) (er.symm j) := by
    change (∑ i, L (er.symm j) (eo.symm i) * x i) = ∑ o, L (er.symm j) o * x (eo o)
    simpa only [Equiv.apply_symm_apply] using
      eo.symm.sum_comp (fun o => L (er.symm j) o * x (eo o))
  have hobj (x : Fin (Fintype.card O) → ℝ) : c' ⬝ᵥ x = c ⬝ᵥ (x ∘ eo) := by
    change (∑ i, c (eo.symm i) * x i) = ∑ o, c o * x (eo o)
    simpa only [Equiv.apply_symm_apply] using eo.symm.sum_comp (fun o => c o * x (eo o))
  have hrows (x : Fin (Fintype.card O) → ℝ) :
      (∀ j, (L'.mulVec x) j ≤ b' j) ↔ ∀ j, (L.mulVec (x ∘ eo)) j ≤ b j := by
    simp only [hmul, b', Function.comp_apply]
    exact er.symm.forall_congr_right (q := fun j => (L.mulVec (x ∘ eo)) j ≤ b j)
  have hnonneg (x : Fin (Fintype.card O) → ℝ) :
      (∀ i, 0 ≤ x i) ↔ ∀ o, 0 ≤ (x ∘ eo) o := eo.forall_congr_right.symm
  have hpack (w : O → ℝ) : (w ∘ eo.symm) ∘ eo = w :=
    funext fun o => congrArg w (eo.symm_apply_apply o)
  have hfeas' : ∃ x, (∀ i, 0 ≤ x i) ∧ ∀ j, (L'.mulVec x) j ≤ b' j := by
    obtain ⟨w, hw, hLw⟩ := hfeas
    refine ⟨w ∘ eo.symm, (hnonneg _).2 ?_, (hrows _).2 ?_⟩
    · rw [hpack]
      exact hw
    · rw [hpack]
      exact hLw
  obtain ⟨x, y, hx, hLx, hy, hLy, hval⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality L' b' c' hfeas'
      ⟨0, fun v hv _ => (hobj v).trans_le (hbd _ ((hnonneg v).1 hv))⟩
  refine ⟨x ∘ eo, (hnonneg x).1 hx, (hrows x).1 hLx, fun v hv hLv => ?_⟩
  have hweak := MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality L' b' c'
    ((hnonneg (v ∘ eo.symm)).2 (by rwa [hpack])) ((hrows (v ∘ eo.symm)).2 (by rwa [hpack])) hy hLy
  rwa [← hval, hobj, hobj, hpack] at hweak

private theorem exists_payment_min {R : Type*} [Finite R] (a : A) (L : Matrix R O ℝ)
    (b : R → ℝ) (hfeas : ∃ w : O → ℝ, (∀ o, 0 ≤ w o) ∧ ∀ j, (L.mulVec w) j ≤ b j) :
    ∃ w : O → ℝ, ((∀ o, 0 ≤ w o) ∧ ∀ j, (L.mulVec w) j ≤ b j) ∧
      ∀ v : O → ℝ, (∀ o, 0 ≤ v o) → (∀ j, (L.mulVec v) j ≤ b j) →
        M.payment w a ≤ M.payment v a := by
  have hbd (v : O → ℝ) (hv : ∀ o, 0 ≤ v o) : M.minPayObjective a ⬝ᵥ v ≤ 0 := by
    rw [minPayObjective_dotProduct]
    exact neg_nonpos.mpr (M.payment_nonneg hv a)
  obtain ⟨w, hw, hLw, hmax⟩ := exists_matrix_max L b (M.minPayObjective a) hfeas hbd
  refine ⟨w, ⟨hw, hLw⟩, fun v hv hLv => ?_⟩
  simpa only [minPayObjective_dotProduct, neg_le_neg_iff] using hmax v hv hLv

/-- A min-pay wage meets limited liability, weak IC and weak participation, and minimizes
conditional expected pay among all wages meeting those constraints for the same target. -/
def IsMinPay (outside : ℝ) (w : O → ℝ) (a : A) : Prop :=
  (LimitedLiability w ∧ M.BestResponse w a ∧ M.Participates outside w a) ∧
  ∀ v : O → ℝ, LimitedLiability v → M.BestResponse v a → M.Participates outside v a →
    M.payment w a ≤ M.payment v a

/-- Every feasible min-pay LP with a reservation row attains its minimum. The lower
bound is zero by limited liability, even when the feasible wages themselves are unbounded. -/
theorem exists_minPay [Finite A] (outside : ℝ) (a : A)
    (hfeas : ∃ w : O → ℝ, LimitedLiability w ∧ M.BestResponse w a ∧ M.Participates outside w a) :
    ∃ w : O → ℝ, M.IsMinPay outside w a := by
  have hLP := M.minPayIR_feasible_iff outside a
  obtain ⟨w, hw, hmin⟩ := M.exists_payment_min a (M.minPayIRMatrix a) (M.minPayIRBound outside a)
    (let ⟨v, hv⟩ := hfeas; ⟨v, (hLP v).2 hv⟩)
  refine ⟨w, (hLP w).1 hw, fun v hv hbr hir => ?_⟩
  exact hmin v hv ((hLP v).2 ⟨hv, hbr, hir⟩).2

/-- With outside utility zero and a zero-cost action, the IC-only LP attains the min-pay
wage whenever it is feasible. No reservation row is needed in this case. -/
theorem exists_minPay_of_zero_cost [Finite A] {a z : A} (hz : M.cost z = 0)
    (hfeas : ∃ w : O → ℝ, LimitedLiability w ∧ M.BestResponse w a) :
    ∃ w : O → ℝ, M.IsMinPay 0 w a := by
  have hLP := M.minPay_feasible_iff a
  obtain ⟨w, hw, hmin⟩ := M.exists_payment_min a (M.minPayMatrix a) (M.minPayBound a)
    (let ⟨v, hv⟩ := hfeas; ⟨v, (hLP v).2 hv⟩)
  obtain ⟨hll, hbr⟩ := (hLP w).1 hw
  exact ⟨w, ⟨hll, hbr, M.participates_of_zero_cost hll hz hbr⟩,
    fun v hv hb _ => hmin v hv ((hLP v).2 ⟨hv, hb⟩).2⟩

-- Maximize conditional profit over the feasible targets, using any min-pay solution per target.
private theorem exists_optimal_from_minPay [Finite A] {outside : ℝ}
    (hfeas : ∃ (a : A) (w : O → ℝ),
      LimitedLiability w ∧ M.BestResponse w a ∧ M.Participates outside w a)
    (solve : ∀ a : A,
      (∃ w, LimitedLiability w ∧ M.BestResponse w a ∧ M.Participates outside w a) →
        ∃ w, M.IsMinPay outside w a) :
    ∃ (a : A) (w : O → ℝ), M.IsMinPay outside w a ∧ M.Selected w a ∧
      ∀ (j : A) (v : O → ℝ), LimitedLiability v → M.BestResponse v j →
        M.Participates outside v j → M.profit v j ≤ M.profit w a := by
  classical
  let Candidates := {a : A // ∃ w, LimitedLiability w ∧ M.BestResponse w a ∧
    M.Participates outside w a}
  let : Nonempty Candidates := by
    obtain ⟨a, w, hw⟩ := hfeas
    exact ⟨⟨a, w, hw⟩⟩
  let := Fintype.ofFinite Candidates
  choose wages hmin using fun j : Candidates => solve j j.property
  obtain ⟨a, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Candidates => M.profit (wages j) j)
      Finset.univ_nonempty
  have hglobal (j : A) (v : O → ℝ) (hv : LimitedLiability v) (hb : M.BestResponse v j)
      (hp : M.Participates outside v j) : M.profit v j ≤ M.profit (wages a) a := by
    let k : Candidates := ⟨j, v, hv, hb, hp⟩
    calc
      M.profit v j ≤ M.profit (wages k) k := sub_le_sub_left ((hmin k).2 v hv hb hp) _
      _ ≤ M.profit (wages a) a := hmax k (Finset.mem_univ k)
  refine ⟨a, wages a, hmin a, ⟨(hmin a).1.2.1, ?_⟩, hglobal⟩
  intro j hj
  exact hglobal j (wages a) (hmin a).1.1 hj (le_trans (hmin a).1.2.2 (hj a))

/-- Solve the IC-only LP for each feasible target and maximize profit over the resulting
wages. A zero-cost action and the zero wage make the comparison set nonempty. The chosen
pair is compatible with favorable selection and dominates every limited-liability best reply. -/
theorem exists_optimal_contract_of_zero_cost [Finite A] {z : A} (hz : M.cost z = 0) :
    ∃ (a : A) (w : O → ℝ), M.IsMinPay 0 w a ∧ M.Selected w a ∧
      ∀ (j : A) (v : O → ℝ), LimitedLiability v → M.BestResponse v j →
        M.profit v j ≤ M.profit w a := by
  have hll : LimitedLiability (fun _ : O => 0) := fun _ => le_rfl
  have hbr : M.BestResponse (fun _ => 0) z := by
    intro j
    simp only [agentUtility, M.payment_const, hz, sub_zero]
    exact sub_nonpos.mpr (M.cost_nonneg j)
  obtain ⟨a, w, hmin, hsel, hmax⟩ := M.exists_optimal_from_minPay
    ⟨z, _, hll, hbr, M.participates_of_zero_cost hll hz hbr⟩ (fun j h => by
      obtain ⟨v, hv, hb, _⟩ := h
      exact M.exists_minPay_of_zero_cost (a := j) hz ⟨v, hv, hb⟩)
  exact ⟨a, w, hmin, hsel, fun j v hv hb =>
    hmax j v hv hb (M.participates_of_zero_cost hv hz hb)⟩

/-- With any real outside utility and a finite nonempty action set, solving the explicit-IR
LPs and maximizing over feasible targets gives a jointly optimal wage and action. The chosen
action maximizes principal profit among the agent's best replies at that wage. -/
theorem exists_optimal_contract [Finite A] [Nonempty A] (outside : ℝ) :
    ∃ (a : A) (w : O → ℝ), M.IsMinPay outside w a ∧ M.Selected w a ∧
      ∀ (j : A) (v : O → ℝ), LimitedLiability v → M.BestResponse v j →
        M.Participates outside v j → M.profit v j ≤ M.profit w a := by
  refine M.exists_optimal_from_minPay ?_ (M.exists_minPay outside)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let w : O → ℝ := fun _ => max 0 (outside + M.cost a₀)
  obtain ⟨a, hs⟩ := M.exists_selected w
  have hp : M.Participates outside w a₀ := by
    rw [Participates, agentUtility, M.payment_const, le_sub_iff_add_le]
    exact le_max_right _ _
  exact ⟨a, w, fun _ => le_max_left _ _, hs.1, le_trans hp (hs.1 a₀)⟩

end Domains.Economics.HiddenAction.Model

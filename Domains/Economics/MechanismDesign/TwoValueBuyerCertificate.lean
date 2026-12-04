/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyer
public import MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An exact optimality certificate for the buyer with value 1 or 3

The general single-buyer revenue program
`MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP` compiles the two-type instance of
`MathlibExt.Economics.TwoValueBuyer` (values `1` and `3`, each with probability `1 / 2`) into
an explicit rational linear program, and the existing checker
`MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap` accepts the posted price `3`
together with a dual certificate. Before scaling by `1 / 2`, the dual weights are `2` on the
low type's participation row, `1` on the high type's row against reporting low, and `3` on the
high allocation bound. The kernel evaluates the checker; no feasibility is assumed in advance.

Acceptance yields, through the compiler's soundness theorem and a bridge to the screening
model's `IndividuallyRational` and `IncentiveCompatible`, that every menu with probabilities in
`[0, 1]` and arbitrary real charges earns at most `3 / 2`. This is a second proof of
`MathlibExt.Economics.TwoValueBuyer.revenue_le`, obtained from the certificate rather than the
algebra.

The checker rejects full extraction with every dual vector, although full extraction is
individually rational; rejects the feasible posted price `1` at zero gap with every dual vector,
and accepts it at gap `1 / 2`; rejects the optimal primal with a corrupted dual; and, under the
prior with high-type probability `1 / 4`, rejects the posted price `3` at zero gap with every dual
and accepts the posted price `1` with its own certificate.

## Main results

* `TwoValueBuyerCertificate.certificate_accepted`: the checker accepts the posted price `3`.
* `TwoValueBuyerCertificate.revenue_le_of_certificate`: the certified bound `3 / 2` on every
  individually rational, incentive-compatible menu.
* `TwoValueBuyerCertificate.fullExtraction_rejected`: full extraction is rejected with every
  dual vector and gap budget.
* `TwoValueBuyerCertificate.quarter_revenueAt_le_of_certificate`: under the switched prior, every
  individually rational, incentive-compatible menu earns at most `1`.
-/

@[expose] public section

namespace MathlibExt.Economics.TwoValueBuyerCertificate

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.GameTheory.MechanismDesign SingleBuyerLP

/-! ### Bridge to the screening model -/

/-- The low value `1` and the high value `3`, indexed by `0` and `1`. -/
def values : Fin 2 → ℚ := ![1, 3]

/-- Equally likely types. -/
def prior : Fin 2 → ℚ := ![1 / 2, 1 / 2]

/-- The switched prior: the high type has probability `1 / 4`. -/
def quarterPrior : Fin 2 → ℚ := ![3 / 4, 1 / 4]

/-- A screening menu as a direct single-buyer mechanism: index `0` is the low type. -/
def toMechanism (m : Menu) : Mechanism 2 where
  alloc := ![m.qL, m.qH]
  charge := ![m.tL, m.tH]

private theorem cast_values : (fun i => (values i : ℝ)) = ![1, 3] := by
  funext i
  fin_cases i <;> simp [values]

/-- Participation in the compiled semantics is the screening model's
`IndividuallyRational 1 3`. -/
theorem individuallyRational_toMechanism_iff (m : Menu) :
    (toMechanism m).IndividuallyRational (fun i => (values i : ℝ)) ↔
      IndividuallyRational 1 3 m := by
  rw [cast_values]
  simp [Mechanism.IndividuallyRational, Fin.forall_fin_two, Mechanism.utility, toMechanism,
    IndividuallyRational, utility]

/-- Incentive compatibility in the compiled semantics, over all four ordered pairs of true and
reported types, is the screening model's `IncentiveCompatible 1 3`. -/
theorem incentiveCompatible_toMechanism_iff (m : Menu) :
    (toMechanism m).IncentiveCompatible (fun i => (values i : ℝ)) ↔
      IncentiveCompatible 1 3 m := by
  rw [cast_values]
  simp only [Mechanism.IncentiveCompatible, Fin.forall_fin_two, Mechanism.utility, toMechanism,
    IncentiveCompatible, utility, le_refl, true_and, and_true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  exact and_comm

/-- Feasibility in the compiled semantics is `ProbabilityMenu`. -/
theorem feasible_toMechanism_iff (m : Menu) :
    (toMechanism m).Feasible ↔ ProbabilityMenu m := by
  simp [Mechanism.Feasible, Fin.forall_fin_two, toMechanism, ProbabilityMenu, and_assoc]

/-- The compiled objective under `prior` is `TwoValueBuyer.revenue`. -/
theorem revenue_toMechanism (m : Menu) :
    (toMechanism m).revenue (fun i => (prior i : ℝ)) = revenue m := by
  simp [Mechanism.revenue, Fin.sum_univ_two, toMechanism, prior, revenue, revenueAt]

/-- The compiled objective under `quarterPrior` is `revenueAt (3 / 4) (1 / 4)`. -/
theorem quarter_revenue_toMechanism (m : Menu) :
    (toMechanism m).revenue (fun i => (quarterPrior i : ℝ)) = revenueAt (3 / 4) (1 / 4) m := by
  simp [Mechanism.revenue, Fin.sum_univ_two, toMechanism, quarterPrior, revenueAt]

/-- A rational two-type mechanism is the image of a menu. -/
theorem ofRat_eq_toMechanism (a t : Fin 2 → ℚ) :
    ofRat a t = toMechanism ⟨a 0, t 0, a 1, t 1⟩ := by
  simp only [ofRat, toMechanism, Mechanism.mk.injEq]
  constructor <;> funext i <;> fin_cases i <;> rfl

/-! ### The certificate -/

/-- The primal vector of the posted price `3`. -/
def primalThree : Fin (numCols 2) → ℚ := encodeQ ![0, 1] ![0, 3]

/-- The scaled dual: `3 / 2` on the high allocation bound, `1` on the low participation row,
`1 / 2` on the high type's row against reporting low. -/
def dualThree : Fin (numRows 2) → ℚ := dualQ ![0, 3 / 2] ![1, 0] ![![0, 0], ![1 / 2, 0]]

/-- **The checker accepts the posted price `3` with its dual at zero gap.** -/
theorem certificate_accepted : checks values prior primalThree dualThree 0 = true := by
  decide +kernel

/-- The primal vector decodes to the posted price `3`. -/
theorem decode_primalThree :
    decode (fun c => (primalThree c : ℝ)) = toMechanism postedThree := by
  rw [primalThree, decode_cast_encodeQ, ofRat_eq_toMechanism]
  simp [postedThree]

/-- **Certified optimality.** From the accepted certificate alone: the posted price `3` is
individually rational and incentive compatible, and every individually rational,
incentive-compatible menu with probabilities in `[0, 1]` and arbitrary real charges earns at
most `revenue postedThree = 3 / 2`, which is also the dual value. -/
theorem revenue_le_of_certificate :
    IndividuallyRational 1 3 postedThree ∧ IncentiveCompatible 1 3 postedThree ∧
      dotProduct (fun r => (rhs 2 r : ℝ)) (fun r => (dualThree r : ℝ)) = 3 / 2 ∧
      ∀ m : Menu, ProbabilityMenu m → IndividuallyRational 1 3 m → IncentiveCompatible 1 3 m →
        revenue m ≤ 3 / 2 := by
  obtain ⟨-, hir, hic, heq, hopt⟩ :=
    optimal_of_checks values prior primalThree dualThree certificate_accepted
  rw [decode_primalThree] at hir hic heq hopt
  rw [revenue_toMechanism, postedThree_revenue] at heq
  refine ⟨(individuallyRational_toMechanism_iff _).1 hir,
    (incentiveCompatible_toMechanism_iff _).1 hic, heq.symm, fun m hm hirm hicm => ?_⟩
  have := hopt (toMechanism m) ((feasible_toMechanism_iff m).2 hm)
    ((individuallyRational_toMechanism_iff m).2 hirm)
    ((incentiveCompatible_toMechanism_iff m).2 hicm)
  rwa [revenue_toMechanism, revenue_toMechanism, postedThree_revenue] at this

/-! ### Rejections -/

/-- The primal vector of full extraction. -/
def primalFull : Fin (numCols 2) → ℚ := encodeQ ![1, 1] ![1, 3]

/-- The primal vector decodes to full extraction. -/
theorem decode_primalFull :
    decode (fun c => (primalFull c : ℝ)) = toMechanism fullExtraction := by
  rw [primalFull, decode_cast_encodeQ, ofRat_eq_toMechanism]
  simp [fullExtraction]

/-- **Full extraction is rejected with every dual vector and every gap budget**, because it is
not incentive compatible. -/
theorem fullExtraction_rejected (y : Fin (numRows 2) → ℚ) (ε : ℚ) :
    checks values prior primalFull y ε = false := by
  refine checks_eq_false_of_not_incentiveCompatible _ _ _ ?_ y ε
  rw [decode_primalFull, incentiveCompatible_toMechanism_iff]
  exact fullExtraction_not_incentiveCompatible

/-- The rejected full-extraction primal still decodes to an individually rational mechanism
with probabilities in `[0, 1]`. -/
theorem decode_primalFull_individuallyRational :
    (decode fun c => (primalFull c : ℝ)).Feasible ∧
      (decode fun c => (primalFull c : ℝ)).IndividuallyRational (fun i => (values i : ℝ)) := by
  rw [decode_primalFull, feasible_toMechanism_iff, individuallyRational_toMechanism_iff]
  exact ⟨fullExtraction_probabilityMenu, fullExtraction_individuallyRational⟩

/-- The primal vector of the posted price `1`. -/
def primalOne : Fin (numCols 2) → ℚ := encodeQ ![1, 1] ![1, 1]

/-- The primal vector decodes to the posted price `1`. -/
theorem decode_primalOne :
    decode (fun c => (primalOne c : ℝ)) = toMechanism postedOne := by
  rw [primalOne, decode_cast_encodeQ, ofRat_eq_toMechanism]
  simp [postedOne]

/-- The posted price `1` satisfies every compiled row: it is a feasible primal vector. -/
theorem primalOne_feasible :
    (∀ c, 0 ≤ primalOne c) ∧ ∀ r, Matrix.mulVec (matrix values) primalOne r ≤ rhs 2 r := by
  decide +kernel

/-- **The feasible posted price `1` is rejected at zero gap with every dual vector**: an
acceptance would make its expected charge `1` at least the `3 / 2` of the posted price `3`. -/
theorem primalOne_rejected (y : Fin (numRows 2) → ℚ) :
    checks values prior primalOne y 0 = false := by
  by_contra h
  obtain ⟨-, -, -, -, hopt⟩ :=
    optimal_of_checks values prior primalOne y (Bool.not_eq_false _ ▸ h)
  have := hopt (toMechanism postedThree)
    ((feasible_toMechanism_iff _).2 postedThree_probabilityMenu)
    ((individuallyRational_toMechanism_iff _).2 postedThree_individuallyRational)
    ((incentiveCompatible_toMechanism_iff _).2 postedThree_incentiveCompatible)
  rw [decode_primalOne, revenue_toMechanism, revenue_toMechanism, postedThree_revenue] at this
  simp only [revenue, revenueAt, postedOne] at this
  norm_num at this

/-- With the same dual, the posted price `1` is accepted at gap budget `1 / 2`. -/
theorem primalOne_accepted_half : checks values prior primalOne dualThree (1 / 2) = true := by
  decide +kernel

/-- A corrupted dual without the participation weight. -/
def dualNoParticipation : Fin (numRows 2) → ℚ :=
  dualQ ![0, 3 / 2] ![0, 0] ![![0, 0], ![1 / 2, 0]]

/-- **Corrupted dual.** The optimal primal with a dual that drops the participation weight is
rejected. -/
theorem dualNoParticipation_rejected :
    checks values prior primalThree dualNoParticipation 0 = false := by
  decide +kernel

/-- A dual with a negative weight on the low allocation bound that passes every other check. -/
def dualNegative : Fin (numRows 2) → ℚ := dualQ ![-1 / 2, 2] ![1, 0] ![![0, 0], ![1 / 2, 0]]

/-- The negative dual covers the objective and closes the gap: only its sign is wrong. -/
theorem dualNegative_covers :
    (∀ c, objective prior c ≤ Matrix.mulVec (Matrix.transpose (matrix values)) dualNegative c) ∧
      dotProduct (rhs 2) dualNegative = dotProduct (objective prior) primalThree := by
  decide +kernel

/-- **Negative dual weight.** The checker rejects the negative dual. -/
theorem dualNegative_rejected : checks values prior primalThree dualNegative 0 = false := by
  decide +kernel

/-- **Wrong objective sign.** Negating the prior makes the checker reject the certificate. -/
theorem wrongSign_rejected : checks values (-prior) primalThree dualThree 0 = false := by
  decide +kernel

/-- A malformed primal vector with a negative low allocation. -/
def primalMalformed : Fin (numCols 2) → ℚ := encodeQ ![-1, 1] ![0, 3]

/-- **Malformed primal.** The checker rejects a primal vector with a negative entry. -/
theorem primalMalformed_rejected :
    checks values prior primalMalformed dualThree 0 = false := by
  decide +kernel

/-! ### The switched prior -/

/-- The dual for the posted price `1` under `quarterPrior`. -/
def dualQuarter : Fin (numRows 2) → ℚ := dualQ ![1 / 4, 3 / 4] ![1, 0] ![![0, 0], ![1 / 4, 0]]

/-- **Switched prior, old certificate.** Under `quarterPrior` the checker rejects the posted
price `3` with its old dual. -/
theorem quarter_certificate_rejected :
    checks values quarterPrior primalThree dualThree 0 = false := by
  decide +kernel

/-- **Switched prior, new certificate.** Under `quarterPrior` the checker accepts the posted
price `1` with its own dual. -/
theorem quarter_certificate_accepted :
    checks values quarterPrior primalOne dualQuarter 0 = true := by
  decide +kernel

/-- Under the switched prior every individually rational, incentive-compatible menu with
probabilities in `[0, 1]` and arbitrary real charges earns at most `1`, the revenue of the
posted price `1`. -/
theorem quarter_revenueAt_le_of_certificate (m : Menu) (hm : ProbabilityMenu m)
    (hir : IndividuallyRational 1 3 m) (hic : IncentiveCompatible 1 3 m) :
    revenueAt (3 / 4) (1 / 4) m ≤ 1 := by
  obtain ⟨-, -, -, -, hopt⟩ :=
    optimal_of_checks values quarterPrior primalOne dualQuarter quarter_certificate_accepted
  have := hopt (toMechanism m) ((feasible_toMechanism_iff m).2 hm)
    ((individuallyRational_toMechanism_iff m).2 hir)
    ((incentiveCompatible_toMechanism_iff m).2 hic)
  rw [decode_primalOne, quarter_revenue_toMechanism, quarter_revenue_toMechanism,
    revenueAt_quarter.1] at this
  exact this

/-- **Switched prior.** Under `quarterPrior` the posted price `3` is rejected at zero gap with
every dual vector, since the posted price `1` earns more. -/
theorem quarter_primalThree_rejected (y : Fin (numRows 2) → ℚ) :
    checks values quarterPrior primalThree y 0 = false := by
  by_contra h
  obtain ⟨-, -, -, -, hopt⟩ :=
    optimal_of_checks values quarterPrior primalThree y (Bool.not_eq_false _ ▸ h)
  have := hopt (toMechanism postedOne)
    ((feasible_toMechanism_iff _).2 (by simp [ProbabilityMenu, postedOne]))
    ((individuallyRational_toMechanism_iff _).2
      postedOne_individuallyRational_incentiveCompatible.1)
    ((incentiveCompatible_toMechanism_iff _).2
      postedOne_individuallyRational_incentiveCompatible.2)
  rw [decode_primalThree, quarter_revenue_toMechanism, quarter_revenue_toMechanism,
    revenueAt_quarter.1, revenueAt_quarter.2] at this
  norm_num at this

end MathlibExt.Economics.TwoValueBuyerCertificate

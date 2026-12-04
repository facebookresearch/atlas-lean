/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLPCertificate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Revenue linear program for one buyer and one item

One buyer has a private type among `k` reportable types, indexed by `Fin k`. A direct
mechanism assigns to each report `j` a probability `alloc j` of receiving the item and a
signed expected charge `charge j` (a negative charge is a payment to the buyer). A buyer of
type `i` with value `v i` who reports `j` gets the risk-neutral expected utility
`v i * alloc j - charge j`; the outside option is `0`. The seller maximizes the expected
charge `∑ i, p i * charge i` when `p` is a nonnegative normalized prior. For arbitrary
weights the same expression denotes a linear score, not necessarily an expectation.

This file specializes the single-agent LP of Conitzer and Sandholm (§7, Theorem 5) to one item.
Their objective scores outcomes, their transfers are payments to the agent, and their LP has no
participation rows. Following Myerson's seller-revenue formulation, we instead maximize charges
to the buyer and add a zero-outside-option participation constraint for each type.
For rational values and weights, the program has form `max c ⬝ᵥ z` subject to `z ≥ 0`, `A *ᵥ z ≤ b`.
Each report contributes an allocation and two nonnegative charge parts. The rows bound allocation,
enforce participation, and compare every ordered pair of truthful and deviating reports. We use
`MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap` without changing the checker.

## Main results

* `SingleBuyerLP.rows_iff`: for a nonnegative real vector, the compiled rows hold exactly when
  the decoded mechanism is feasible, individually rational and incentive compatible.
* `SingleBuyerLP.objective_dotProduct`: the compiled objective is the weighted charge.
* `SingleBuyerLP.decode_encode`, `SingleBuyerLP.encode_rows`: every feasible, individually rational
  and incentive-compatible real mechanism, including one with negative charges, is represented
  by a nonnegative feasible vector with the same value.
* `SingleBuyerLP.primal_sound`: a rational vector that satisfies the rows decodes to a
  feasible, individually rational, incentive-compatible mechanism.
* `SingleBuyerLP.revenue_le_dual`: a dual-feasible real vector bounds the weighted charge of
  every feasible, individually rational, incentive-compatible real mechanism.
* `SingleBuyerLP.sound_of_checks`: acceptance with gap budget `ε` gives a decoded mechanism
  within `ε` of every real competitor, and `SingleBuyerLP.optimal_of_checks` the exact
  optimum at `ε = 0`, together with the equal dual value.
* `SingleBuyerLP.checks_eq_false_of_not_incentiveCompatible`: a primal vector whose decoded
  mechanism is not incentive compatible is rejected with every dual vector and gap budget.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from
  the single-agent setting*, Proc. ICEC (2003), §3 (Definitions 1 and 3) and §7 (Theorem 5).
* R. B. Myerson, *Optimal auction design*, Math. Oper. Res. 6(1) (1981), 58–73.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

open MathlibExt.Analysis.Convex

variable {k : ℕ}

/-! ### Semantics -/

/-- Direct single-item mechanism for `k` reports: an allocation coordinate and a signed expected
charge for each report. `Mechanism.Feasible` requires every allocation to lie in `[0, 1]`. -/
structure Mechanism (k : ℕ) where
  /-- Allocation at report `j`; a probability of sale when the mechanism is feasible. -/
  alloc : Fin k → ℝ
  /-- Signed expected charge to a buyer reporting `j`; negative means a payment to the buyer. -/
  charge : Fin k → ℝ

namespace Mechanism

/-- Expected utility `v i * alloc j - charge j` of a buyer of true type `i` reporting `j`. -/
def utility (v : Fin k → ℝ) (M : Mechanism k) (i j : Fin k) : ℝ :=
  v i * M.alloc j - M.charge j

/-- Every allocation is a probability. -/
def Feasible (M : Mechanism k) : Prop :=
  ∀ i, 0 ≤ M.alloc i ∧ M.alloc i ≤ 1

/-- Every type weakly prefers truthful participation to the outside option `0`. -/
def IndividuallyRational (v : Fin k → ℝ) (M : Mechanism k) : Prop :=
  ∀ i, 0 ≤ M.utility v i i

/-- No type gains by reporting another type. -/
def IncentiveCompatible (v : Fin k → ℝ) (M : Mechanism k) : Prop :=
  ∀ i j, M.utility v i j ≤ M.utility v i i

/-- The weighted charge `∑ i, p i * charge i`; this is expected revenue when the weights are
nonnegative and sum to one. -/
def revenue (p : Fin k → ℝ) (M : Mechanism k) : ℝ :=
  ∑ i, p i * M.charge i

end Mechanism

open Mechanism

/-! ### The compiled linear program -/

/-- Column labels: `(0, j)` is the allocation of report `j`, `(1, j)` the positive part and
`(2, j)` the negative part of its charge. -/
abbrev ColLabel (k : ℕ) := Fin 3 × Fin k

/-- Row labels: `inl j` is the bound `alloc j ≤ 1`, `inr (inl i)` is participation of type
`i`, and `inr (inr (i, j))` is the incentive constraint of true type `i` against report `j`. -/
abbrev RowLabel (k : ℕ) := Fin k ⊕ Fin k ⊕ (Fin k × Fin k)

/-- Number of columns. -/
abbrev numCols (k : ℕ) : ℕ := 3 * k

/-- Number of rows. -/
abbrev numRows (k : ℕ) : ℕ := k + (k + k * k)

/-- Enumeration of the column labels. -/
def colEquiv (k : ℕ) : ColLabel k ≃ Fin (numCols k) := finProdFinEquiv

/-- Enumeration of the row labels. -/
def rowEquiv (k : ℕ) : RowLabel k ≃ Fin (numRows k) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Coefficients of the utility of true type `i` reporting `j`: `v i` on the allocation of `j`,
`-1` on the positive and `1` on the negative part of the charge of `j`. -/
def utilityCoeff (v : Fin k → ℚ) (i j : Fin k) (c : ColLabel k) : ℚ :=
  if c.2 = j then ![v i, -1, 1] c.1 else 0

/-- Coefficients of each row: the allocation bound, minus the truthful utility
(participation), and the deviation utility minus the truthful utility (incentive). -/
def rowCoeff (v : Fin k → ℚ) : RowLabel k → ColLabel k → ℚ
  | .inl j, c => if c = (0, j) then 1 else 0
  | .inr (.inl i), c => -utilityCoeff v i i c
  | .inr (.inr (i, j)), c => utilityCoeff v i j c - utilityCoeff v i i c

/-- Right-hand side of each row: `1` for an allocation bound, `0` otherwise. -/
def rowRhs : RowLabel k → ℚ
  | .inl _ => 1
  | .inr _ => 0

/-- Objective coefficients: `p j` on the positive and `-p j` on the negative part of the charge
of `j`, and `0` on allocations. -/
def objCoeff (p : Fin k → ℚ) (c : ColLabel k) : ℚ :=
  ![0, p c.2, -p c.2] c.1

/-- The compiled constraint matrix. -/
def matrix (v : Fin k → ℚ) : Matrix (Fin (numRows k)) (Fin (numCols k)) ℚ :=
  fun r c => rowCoeff v ((rowEquiv k).symm r) ((colEquiv k).symm c)

/-- The compiled right-hand side. -/
def rhs (k : ℕ) : Fin (numRows k) → ℚ :=
  fun r => rowRhs ((rowEquiv k).symm r)

/-- The compiled objective. -/
def objective (p : Fin k → ℚ) : Fin (numCols k) → ℚ :=
  fun c => objCoeff p ((colEquiv k).symm c)

/-- The existing exact-rational gap checker, applied to the compiled program. -/
abbrev checks (v p : Fin k → ℚ) (x : Fin (numCols k) → ℚ) (y : Fin (numRows k) → ℚ)
    (ε : ℚ) : Bool :=
  RationalLPCertificate.checksLPGap (numRows k) (numCols k) (matrix v) (rhs k) (objective p)
    x y ε

/-- Reads a mechanism off a column vector: the allocation columns, and the positive minus the
negative charge parts. -/
def decode (z : Fin (numCols k) → ℝ) : Mechanism k where
  alloc j := z (colEquiv k (0, j))
  charge j := z (colEquiv k (1, j)) - z (colEquiv k (2, j))

/-- Writes a real mechanism as a column vector, splitting each charge into its positive and
negative parts. -/
noncomputable def encode (M : Mechanism k) : Fin (numCols k) → ℝ :=
  fun c => ![M.alloc ((colEquiv k).symm c).2, max (M.charge ((colEquiv k).symm c).2) 0,
    max (-M.charge ((colEquiv k).symm c).2) 0] ((colEquiv k).symm c).1

/-- Rational column vector of a rational mechanism, for writing certificates. -/
def encodeQ (alloc charge : Fin k → ℚ) : Fin (numCols k) → ℚ :=
  fun c => ![alloc ((colEquiv k).symm c).2, max (charge ((colEquiv k).symm c).2) 0,
    max (-charge ((colEquiv k).symm c).2) 0] ((colEquiv k).symm c).1

/-- Rational dual vector from weights on the allocation bounds, participation rows and
incentive rows. -/
def dualQ (upper ir : Fin k → ℚ) (ic : Fin k → Fin k → ℚ) : Fin (numRows k) → ℚ :=
  fun r => match (rowEquiv k).symm r with
    | .inl j => upper j
    | .inr (.inl i) => ir i
    | .inr (.inr (i, j)) => ic i j

/-- The real mechanism with the given rational allocations and charges. -/
def ofRat (alloc charge : Fin k → ℚ) : Mechanism k where
  alloc j := alloc j
  charge j := charge j

/-! ### Row and objective semantics -/

private theorem sum_cols (f : Fin (numCols k) → ℝ) :
    ∑ c, f c = ∑ l : ColLabel k, f (colEquiv k l) :=
  (Equiv.sum_comp (colEquiv k) f).symm

private theorem cast_ite (P : Prop) [Decidable P] (a b : ℚ) :
    ((if P then a else b : ℚ) : ℝ) = if P then (a : ℝ) else (b : ℝ) :=
  apply_ite _ _ _ _

private theorem cast_vec_three (a b d : ℚ) (t : Fin 3) :
    ((![a, b, d] t : ℚ) : ℝ) = ![(a : ℝ), (b : ℝ), (d : ℝ)] t := by
  fin_cases t <;> rfl

/-- Row `R` of the cast matrix applied to `z`, written on labels. -/
theorem mulVec_rowEquiv (v : Fin k → ℚ) (z : Fin (numCols k) → ℝ) (R : RowLabel k) :
    Matrix.mulVec (Matrix.map (matrix v) (fun q : ℚ => (q : ℝ))) z (rowEquiv k R) =
      ∑ l : ColLabel k, (rowCoeff v R l : ℝ) * z (colEquiv k l) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrix]
  rw [sum_cols]
  simp only [Equiv.symm_apply_apply]

/-- The utility coefficients evaluate to the decoded utility. -/
theorem sum_utilityCoeff (v : Fin k → ℚ) (z : Fin (numCols k) → ℝ) (i j : Fin k) :
    ∑ l : ColLabel k, (utilityCoeff v i j l : ℝ) * z (colEquiv k l) =
      (decode z).utility (fun i => (v i : ℝ)) i j := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [utilityCoeff, cast_ite, Rat.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, cast_vec_three]
  simp [Mechanism.utility, decode]
  ring

/-- The allocation-bound row evaluates to the decoded allocation. -/
theorem row_upper (v : Fin k → ℚ) (z : Fin (numCols k) → ℝ) (j : Fin k) :
    ∑ l : ColLabel k, (rowCoeff v (.inl j) l : ℝ) * z (colEquiv k l) = (decode z).alloc j := by
  simp only [rowCoeff, cast_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The participation row evaluates to minus the decoded truthful utility. -/
theorem row_ir (v : Fin k → ℚ) (z : Fin (numCols k) → ℝ) (i : Fin k) :
    ∑ l : ColLabel k, (rowCoeff v (.inr (.inl i)) l : ℝ) * z (colEquiv k l) =
      -(decode z).utility (fun i => (v i : ℝ)) i i := by
  simp only [rowCoeff, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, sum_utilityCoeff]

/-- The incentive row evaluates to the decoded gain from deviating. -/
theorem row_ic (v : Fin k → ℚ) (z : Fin (numCols k) → ℝ) (i j : Fin k) :
    ∑ l : ColLabel k, (rowCoeff v (.inr (.inr (i, j))) l : ℝ) * z (colEquiv k l) =
      (decode z).utility (fun i => (v i : ℝ)) i j -
        (decode z).utility (fun i => (v i : ℝ)) i i := by
  simp only [rowCoeff, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_utilityCoeff]

/-- **Row semantics.** For a nonnegative real column vector, the compiled rows hold exactly
when the decoded mechanism is feasible, individually rational and incentive compatible. -/
theorem rows_iff (v : Fin k → ℚ) (z : Fin (numCols k) → ℝ) (hz : ∀ c, 0 ≤ z c) :
    (∀ r, Matrix.mulVec (Matrix.map (matrix v) (fun q : ℚ => (q : ℝ))) z r ≤ (rhs k r : ℝ)) ↔
      (decode z).Feasible ∧ (decode z).IndividuallyRational (fun i => (v i : ℝ)) ∧
        (decode z).IncentiveCompatible (fun i => (v i : ℝ)) := by
  rw [← (rowEquiv k).forall_congr_right]
  simp only [Sum.forall, Prod.forall, mulVec_rowEquiv, row_upper, row_ir, row_ic, rhs,
    Equiv.symm_apply_apply, rowRhs, Rat.cast_one, Rat.cast_zero, neg_nonpos, sub_nonpos]
  constructor
  · rintro ⟨hup, hir, hic⟩
    exact ⟨fun j => ⟨hz _, hup j⟩, hir, hic⟩
  · rintro ⟨hfeas, hir, hic⟩
    exact ⟨fun j => (hfeas j).2, hir, hic⟩

/-- **Objective semantics.** The compiled objective is the decoded weighted charge. -/
theorem objective_dotProduct (p : Fin k → ℚ) (z : Fin (numCols k) → ℝ) :
    dotProduct (fun c => (objective p c : ℝ)) z = (decode z).revenue (fun i => (p i : ℝ)) := by
  simp only [dotProduct, objective]
  rw [sum_cols]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [objCoeff, cast_vec_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, Rat.cast_neg,
    Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Mechanism.revenue, decode, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Encoding real mechanisms -/

private theorem max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- Decoding the encoding of a mechanism returns it, whatever the signs of its charges. -/
@[simp]
theorem decode_encode (M : Mechanism k) : decode (encode M) = M := by
  cases M with
  | mk alloc charge =>
    simp only [decode, encode, Equiv.symm_apply_apply]
    congr 1
    funext j
    exact max_sub_max_neg (charge j)

/-- The encoding of a feasible mechanism is nonnegative. -/
theorem encode_nonneg {M : Mechanism k} (hM : M.Feasible) (c : Fin (numCols k)) :
    0 ≤ encode M c := by
  simp only [encode]
  generalize (colEquiv k).symm c = l
  obtain ⟨t, j⟩ := l
  fin_cases t
  · exact (hM j).1
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- The encoding of a feasible, individually rational, incentive-compatible real mechanism
satisfies the compiled rows. -/
theorem encode_rows (v : Fin k → ℚ) {M : Mechanism k} (hM : M.Feasible)
    (hir : M.IndividuallyRational (fun i => (v i : ℝ)))
    (hic : M.IncentiveCompatible (fun i => (v i : ℝ))) :
    ∀ r, Matrix.mulVec (Matrix.map (matrix v) (fun q : ℚ => (q : ℝ))) (encode M) r ≤
      (rhs k r : ℝ) :=
  (rows_iff v (encode M) (encode_nonneg hM)).2 (by simpa using ⟨hM, hir, hic⟩)

/-- The encoding has the same objective value as the mechanism. -/
theorem objective_encode (p : Fin k → ℚ) (M : Mechanism k) :
    dotProduct (fun c => (objective p c : ℝ)) (encode M) = M.revenue (fun i => (p i : ℝ)) := by
  rw [objective_dotProduct, decode_encode]

/-- The rational encoding casts to the real encoding of the cast mechanism. -/
theorem cast_encodeQ (alloc charge : Fin k → ℚ) :
    (fun c => (encodeQ alloc charge c : ℝ)) = encode (ofRat alloc charge) := by
  funext c
  simp only [encodeQ, encode, ofRat]
  generalize (colEquiv k).symm c = l
  obtain ⟨t, j⟩ := l
  fin_cases t <;> simp [Rat.cast_max]

/-- Decoding the cast rational encoding returns the cast mechanism. -/
@[simp]
theorem decode_cast_encodeQ (alloc charge : Fin k → ℚ) :
    decode (fun c => (encodeQ alloc charge c : ℝ)) = ofRat alloc charge := by
  rw [cast_encodeQ, decode_encode]

/-! ### Primal, dual and optimality certificates -/

/-- **Primal soundness.** A rational column vector that is nonnegative and satisfies the
compiled rows decodes to a feasible, individually rational, incentive-compatible mechanism. -/
theorem primal_sound (v : Fin k → ℚ) (x : Fin (numCols k) → ℚ) (hx : ∀ c, 0 ≤ x c)
    (hAx : ∀ r, Matrix.mulVec (matrix v) x r ≤ rhs k r) :
    (decode fun c => (x c : ℝ)).Feasible ∧
      (decode fun c => (x c : ℝ)).IndividuallyRational (fun i => (v i : ℝ)) ∧
        (decode fun c => (x c : ℝ)).IncentiveCompatible (fun i => (v i : ℝ)) := by
  refine (rows_iff v _ fun c => Rat.cast_nonneg.mpr (hx c)).1 fun r => ?_
  rw [show Matrix.mulVec (Matrix.map (matrix v) (fun q : ℚ => (q : ℝ))) (fun c => (x c : ℝ)) r
      = ((Matrix.mulVec (matrix v) x r : ℚ) : ℝ) from
    (RingHom.map_mulVec (Rat.castHom ℝ) (matrix v) x r).symm]
  exact Rat.cast_le.mpr (hAx r)

/-- **Dual bound.** A nonnegative real dual vector covering the objective bounds the weighted
charge of every feasible, individually rational, incentive-compatible real mechanism, charges
of either sign included. -/
theorem revenue_le_dual (v p : Fin k → ℚ) (y : Fin (numRows k) → ℝ) (hy : ∀ r, 0 ≤ y r)
    (hAty : ∀ c, (objective p c : ℝ) ≤
      Matrix.mulVec (Matrix.transpose (Matrix.map (matrix v) (fun q : ℚ => (q : ℝ)))) y c)
    (M : Mechanism k) (hM : M.Feasible) (hir : M.IndividuallyRational (fun i => (v i : ℝ)))
    (hic : M.IncentiveCompatible (fun i => (v i : ℝ))) :
    M.revenue (fun i => (p i : ℝ)) ≤ dotProduct (fun r => (rhs k r : ℝ)) y := by
  rw [← objective_encode]
  exact LPWeakDuality.weak_linear_programming_duality _ _ _ (encode_nonneg hM)
    (encode_rows v hM hir hic) hy hAty

/-- **Gap soundness.** If the checker accepts `x` and `y` with budget `ε` on the compiled
program, the decoded mechanism is feasible, individually rational and incentive compatible,
its weighted charge is at most the dual value and at least the dual value minus `ε`, and every
feasible, individually rational, incentive-compatible real mechanism, charges of either sign
included, has weighted charge at most `ε` larger. -/
theorem sound_of_checks (v p : Fin k → ℚ) (x : Fin (numCols k) → ℚ)
    (y : Fin (numRows k) → ℚ) (ε : ℚ) (h : checks v p x y ε = true) :
    (decode fun c => (x c : ℝ)).Feasible ∧
      (decode fun c => (x c : ℝ)).IndividuallyRational (fun i => (v i : ℝ)) ∧
      (decode fun c => (x c : ℝ)).IncentiveCompatible (fun i => (v i : ℝ)) ∧
      (decode fun c => (x c : ℝ)).revenue (fun i => (p i : ℝ)) ≤
        dotProduct (fun r => (rhs k r : ℝ)) (fun r => (y r : ℝ)) ∧
      dotProduct (fun r => (rhs k r : ℝ)) (fun r => (y r : ℝ)) ≤
        (decode fun c => (x c : ℝ)).revenue (fun i => (p i : ℝ)) + ε ∧
      ∀ M : Mechanism k, M.Feasible → M.IndividuallyRational (fun i => (v i : ℝ)) →
        M.IncentiveCompatible (fun i => (v i : ℝ)) →
          M.revenue (fun i => (p i : ℝ)) ≤
            (decode fun c => (x c : ℝ)).revenue (fun i => (p i : ℝ)) + ε := by
  obtain ⟨⟨hx0, hAx⟩, -, ⟨hg0, hgε⟩, hbound⟩ :=
    RationalLPCertificate.real_feasible_and_gap_le_of_checks _ _ _ _ _ x y ε h
  obtain ⟨hfeas, hir, hic⟩ := (rows_iff v _ hx0).1 hAx
  rw [objective_dotProduct] at hg0 hgε
  refine ⟨hfeas, hir, hic, by linarith, by linarith, fun M hM hirM hicM => ?_⟩
  have := hbound (encode M) (encode_nonneg hM) (encode_rows v hM hirM hicM)
  rwa [objective_encode, objective_dotProduct] at this

/-- **Exact optimality.** If the checker accepts `x` and `y` at zero gap on the compiled
program, the decoded mechanism is feasible, individually rational and incentive compatible,
its weighted charge equals the dual value and is at least the weighted charge of every feasible,
individually rational, incentive-compatible real mechanism, charges of either sign
included. -/
theorem optimal_of_checks (v p : Fin k → ℚ) (x : Fin (numCols k) → ℚ)
    (y : Fin (numRows k) → ℚ) (h : checks v p x y 0 = true) :
    (decode fun c => (x c : ℝ)).Feasible ∧
      (decode fun c => (x c : ℝ)).IndividuallyRational (fun i => (v i : ℝ)) ∧
      (decode fun c => (x c : ℝ)).IncentiveCompatible (fun i => (v i : ℝ)) ∧
      (decode fun c => (x c : ℝ)).revenue (fun i => (p i : ℝ)) =
        dotProduct (fun r => (rhs k r : ℝ)) (fun r => (y r : ℝ)) ∧
      ∀ M : Mechanism k, M.Feasible → M.IndividuallyRational (fun i => (v i : ℝ)) →
        M.IncentiveCompatible (fun i => (v i : ℝ)) →
          M.revenue (fun i => (p i : ℝ)) ≤
            (decode fun c => (x c : ℝ)).revenue (fun i => (p i : ℝ)) := by
  obtain ⟨hfeas, hir, hic, hle, hge, hopt⟩ := sound_of_checks v p x y 0 h
  simp only [Rat.cast_zero, add_zero] at hge hopt
  exact ⟨hfeas, hir, hic, le_antisymm hle hge, hopt⟩

/-- **Rejection of a manipulable primal.** If the mechanism decoded from `x` is not incentive
compatible, the checker rejects `x` with every dual vector and every gap budget. -/
theorem checks_eq_false_of_not_incentiveCompatible (v p : Fin k → ℚ)
    (x : Fin (numCols k) → ℚ)
    (hx : ¬ (decode fun c => (x c : ℝ)).IncentiveCompatible (fun i => (v i : ℝ)))
    (y : Fin (numRows k) → ℚ) (ε : ℚ) : checks v p x y ε = false := by
  by_contra h
  exact hx (sound_of_checks v p x y ε (Bool.not_eq_false _ ▸ h)).2.2.1

end MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

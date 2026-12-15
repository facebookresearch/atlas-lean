/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBitReduction
public import CSLibExt.Computability.Complexity.SatVerifierSpec

/-!
# Bounds for the ranges of the reduction's loops

The variable range is the count of distinct occurring names, not the largest name. The numbers
of junctions, spokes, switch layers and local cost candidates are bounded by formulas in the
canonical input length. These are the ranges for an emitter's loops, not a machine running-time
proof on their own.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Complexity.Karp Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding

private theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem padClause_length_le (ls : CNFClause) : (padClause ls).length ≤ 8 := by
  rcases ls with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [padClause]

/-- Each single-clause expansion has at most eight clauses, including the empty-input case. -/
theorem prepareClause_length_le (ls : CNFClause) : (prepareClause ls).length ≤ 8 := by
  unfold prepareClause
  split
  · simp
  · exact padClause_length_le _

/-- Each input clause creates at most eight prepared clauses. -/
theorem prepareFormula_length_le (ψ : CNF) : (prepareFormula ψ).length ≤ ψ.length * 8 := by
  simpa only [prepareFormula, List.length_flatMap] using
    sum_map_le_mul ψ (fun c => (prepareClause c).length) 8 (fun c _ => prepareClause_length_le c)

private theorem clauses_length_le_toks (ψ : CNF) :
    ψ.length ≤ (Cslib.Complexity.SatVerifier.toks ψ).length := by
  induction ψ with
  | nil => simp [Cslib.Complexity.SatVerifier.toks]
  | cons c ψ ih =>
    simp only [Cslib.Complexity.SatVerifier.toks, List.flatMap_cons, List.length_cons,
      List.length_append, Cslib.Complexity.SatVerifier.clauseToks] at ih ⊢
    omega

/-- After successful canonical preparation the number of clauses and the dense variable range
are bounded by the length of the original bitstring, even for exponentially large raw names. -/
theorem prepareTriangleBits_counts_le (x : List Bool) (p : Σ n, TriangleFormula n)
    (hp : prepareTriangleBits x = some p) : p.2.length ≤ x.length * 8 ∧ p.1 ≤ x.length * 24 := by
  cases hdec : decodeCNF x with
  | none => simp [prepareTriangleBits, hdec] at hp
  | some ψ =>
    by_cases hik : is3 ψ = true
    · simp only [prepareTriangleBits, hdec, dite_eq_left hik] at hp
      obtain rfl := Option.some.inj hp.symm
      have hraw : ψ.length ≤ x.length := by
        rw [(decodeCNF_eq_some_iff x ψ).mp hdec]
        exact (clauses_length_le_toks ψ).trans (Cslib.Complexity.SatVerifier.toks_length_le ψ)
      have hc := (prepareFormula_length_le ψ).trans (Nat.mul_le_mul_right 8 hraw)
      have hv := (occurringVars_length_le (prepareFormula ψ)).trans
        (sum_map_le_mul (prepareFormula ψ) List.length 3
          (fun c hc => (prepareFormula_ternary (width_of_is3 hik) hc).1.le))
      constructor
      · simpa [prepareTriangles, triangleFormula, compactFormula] using hc
      · change (occurringVars (prepareFormula ψ)).length ≤ x.length * 24
        omega
    · simp [prepareTriangleBits, hdec, hik] at hp

namespace TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- A variable has at most the total number of literal occurrences as its local count. -/
theorem occurrenceCount_le (v : φ.UsedVariable) : φ.occurrenceCount v ≤ φ.length * 3 := by
  have h := List.length_filter_le (fun q : φ.Corner => decide ((φ.literalAt q).1 = v.val)) φ.corners
  have hc : φ.corners.length = φ.length * 3 := by
    change ((List.finRange φ.length) ×ˢ List.finRange 3).length = _
    rw [List.length_product, List.length_finRange, List.length_finRange]
  exact h.trans_eq hc

/-- The already compact range bounds the number of rings. -/
theorem usedVariables_length_le : φ.usedVariables.length ≤ n := by
  unfold usedVariables
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_finRange])

/-- The total number of junctions in the variable rings, before or after numbering. -/
def junctionCount : ℕ := (φ.usedVariables.map φ.ringSize).sum

/-- A bound on the total size of the rings, without referring to a maximum raw name. -/
theorem junctionCount_le : φ.junctionCount ≤ n * (φ.length * 6 + 1) := by
  apply (sum_map_le_mul φ.usedVariables φ.ringSize (φ.length * 6 + 1) ?_).trans
    (Nat.mul_le_mul_right _ φ.usedVariables_length_le)
  intro v _
  have h := φ.occurrenceCount_le v
  unfold ringSize
  omega

/-- The apex wire count is quadratic at worst in the two compact formula dimensions. -/
theorem apexPorts_length_le : φ.apexPorts.length ≤ n * (φ.length * 6 + 2) := by
  have h := sum_map_le_mul φ.usedVariables (fun v => (φ.apexSlots v).length)
    (φ.length * 6 + 2) (fun v _ => by
      rw [φ.apexSlots_length]
      have := φ.occurrenceCount_le v
      omega)
  rw [apexPorts, List.length_flatMap]
  refine (show _ ≤ φ.usedVariables.length * (φ.length * 6 + 2) from ?_).trans
    (Nat.mul_le_mul_right _ φ.usedVariables_length_le)
  simpa only [List.length_map, List.length_finRange] using h

/-- The executable schedule contains polynomially many switch layers in its wire count. -/
theorem apexSchedule_length_le : φ.apexNetwork.schedule.length ≤ φ.apexPorts.length ^ 3 :=
  switchSchedule_length_le _

/-- The candidate table scans a fixed set of 64 ordered port pairs at each actual junction. -/
theorem reductionTurnCandidates_length :
    φ.reductionTurnCandidates.length = φ.junctionCount * 64 := by
  rw [reductionTurnCandidates, List.length_map]
  change ((φ.usedVariables.flatMap fun v =>
    (List.finRange (φ.ringSize v)).map (fun i =>
      (⟨v, i⟩ : Σ a : φ.UsedVariable, Fin (φ.ringSize a)))) ×ˢ
        ((List.finRange 8) ×ˢ List.finRange 8)).length = _
  rw [List.length_product, List.length_product, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, junctionCount]

/-- Since the table is a filtered map of junction-local candidates, its row count has the same
bound. This is a bound on data size, independent of how the encoder emits the rows. -/
theorem reductionData_costRows_length_le : φ.reductionData.2.2.1.length ≤ φ.junctionCount * 64 := by
  rw [← φ.reductionTurnCandidates_length]
  change (φ.numberedReduction.costKeys.map _).length ≤ φ.reductionTurnCandidates.length
  rw [List.length_map]
  exact List.length_filter_le _ _

end TriangleFormula

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

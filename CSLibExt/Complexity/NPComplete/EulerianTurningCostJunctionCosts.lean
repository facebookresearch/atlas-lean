/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostPairMachine

/-!
# The fixed sequence of port pairs at a junction

The program is unrolled over the 64 candidate pairs. It reads only the loaded unary graph
labels and performs the checked comparison on eligible pairs. The accumulator is in precisely
the target's preferred port-major order, with no duplicate or diagonal entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- The registers common to every candidate at the same junction.
structure JunctionCostReady (l : Fin 12 ↪ K) (S : Store K) (v : ℕ) (bases : Fin 3 → ℕ) : Prop where
  vertexWord : S (l 0) = cnt true v
  basesWord : ∀ i, S (l (costBaseRegister i)) = cnt true (bases i)
  oneWord : S (l 4) = cnt true 1
  work : ∀ i : Fin 12, 5 ≤ i.val → i.val < 11 → S (l i) = []

-- One port-major iteration; the adjacency and diagonal cases require no label computation.
noncomputable def emitCostCandidate (l : Fin 12 ↪ K) (p q : Fin 8) : Program K Unit :=
  if CostPairEligible p q then
    bind (loadCostPort l false p) fun _ =>
      bind (loadCostPort l true q) (fun _ => finishCostPair l)
  else pure ()

-- The exact bit fragment, empty for nonselected candidates.
def costCandidateFragment (v : ℕ) (bases : Fin 3 → ℕ) (p q : Fin 8) : List Bool :=
  (localCostRow v bases p q).elim [] (fun row => delimit (bitEncode row))

-- The loader and both possible branches are included in the time bound.
def costCandidateBound (N : ℕ) : ℕ := 4 * N + 8 + finishCostPairBound (N + 2)

-- Each executed candidate returns an unchanged scratch state and the exact optional row.
theorem emitCostCandidate_run (l : Fin 12 ↪ K) (S : Store K) (v : ℕ) (bases : Fin 3 → ℕ)
    (p q : Fin 8) (N : ℕ) (hv : v ≤ N) (hN : ∀ i, bases i ≤ N)
    (hr : JunctionCostReady l S v bases) :
    Works (emitCostCandidate l p q) (costCandidateBound N) S
      (some ((), update S (l 11) ((costCandidateFragment v bases p q).reverse ++ S (l 11)))) := by
  let a := costPortLabel bases p
  let b := costPortLabel bases q
  let M := N + 2
  let T := update S (l 5) (cnt true a)
  have ne {i j : Fin 12} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  by_cases h : CostPairEligible p q
  · have hLoad := loadCostPort_run l S false p bases N hN hr.basesWord
      (hr.work 5 (by decide) (by decide)) (hr.work 7 (by decide) (by decide))
    have ht (i : Fin 3) : T (l (costBaseRegister i)) = cnt true (bases i) := by
      have hne : ∀ i : Fin 3, costBaseRegister i ≠ 5 := by decide
      exact (update_of_ne (ne (hne i)) _ _).trans (hr.basesWord i)
    have hLoad' := loadCostPort_run l T true q bases N hN ht
      ((update_of_ne (ne (by decide)) _ _).trans (hr.work 6 (by decide) (by decide)))
      ((update_of_ne (ne (by decide)) _ _).trans (hr.work 7 (by decide) (by decide)))
    have hD : ∀ r : Fin 8, (costPortCode r).2 ≤ 2 := by decide
    have hLabel (r : Fin 8) : costPortLabel bases r ≤ M := by
      have hFirst := hN (costPortCode r).1
      have hSecond := hD r
      dsimp only [costPortLabel, M]
      omega
    have hFin := finishCostPair_run l S v a b M (by dsimp only [M]; omega)
      (hLabel p) (hLabel q) (by dsimp only [M]; omega) hr.vertexWord hr.oneWord hr.work
    have hWord : costCandidateFragment v bases p q = sortedCostFragment v a b := by
      unfold costCandidateFragment localCostRow sortedCostFragment
      by_cases hs : a ≤ b
      · have hBoth : CostPairEligible p q ∧ costPortLabel bases p ≤ costPortLabel bases q := ⟨h, hs⟩
        rw [ite_eq_left hBoth, ite_eq_left hs]
        rfl
      · have hBoth : ¬ (CostPairEligible p q ∧ costPortLabel bases p ≤ costPortLabel bases q) :=
          fun hh => hs hh.2
        rw [ite_eq_right hBoth, ite_eq_right hs]
        rfl
    rw [hWord, emitCostCandidate, ite_eq_left h]
    have hRun := bind_some (q := fun _ => bind (loadCostPort l true q) (fun _ => finishCostPair l))
      hLoad (bind_some (q := fun _ => finishCostPair l) hLoad' hFin)
    exact hRun.mono (by dsimp only [costCandidateBound, M]; omega)
  · have hWord : costCandidateFragment v bases p q = [] := by
      simp [costCandidateFragment, localCostRow, h]
    rw [hWord, List.reverse_nil, List.nil_append, update_eq_self, emitCostCandidate, ite_eq_right h]
    exact (pure_run () S).mono (by dsimp only [costCandidateBound]; omega)

-- Finite control over a fixed candidate list, not an unbounded input-dependent compilation.
noncomputable def emitCostCandidates (l : Fin 12 ↪ K) : List (Fin 8 × Fin 8) → Program K Unit
  | [] => pure ()
  | p :: ps => bind (emitCostCandidate l p.1 p.2) (fun _ => emitCostCandidates l ps)

private theorem encode_cost_cons (v : ℕ) (bases : Fin 3 → ℕ) (p : Fin 8 × Fin 8)
    (ps : List (Fin 8 × Fin 8)) :
    bitEncode ((p :: ps).filterMap (fun r => localCostRow v bases r.1 r.2)) =
      costCandidateFragment v bases p.1 p.2 ++
        bitEncode (ps.filterMap (fun r => localCostRow v bases r.1 r.2)) := by
  cases h : localCostRow v bases p.1 p.2 with
  | none =>
    simp only [List.filterMap_cons, h, costCandidateFragment, Option.elim_none, List.nil_append]
  | some row =>
    simp only [List.filterMap_cons, h, costCandidateFragment, Option.elim_some]
    rfl

-- The complete block includes exactly the selected rows in their original order.
theorem emitCostCandidates_run (l : Fin 12 ↪ K) (S : Store K) (v : ℕ) (bases : Fin 3 → ℕ)
    (ps : List (Fin 8 × Fin 8)) (N : ℕ) (hv : v ≤ N) (hN : ∀ i, bases i ≤ N)
    (hr : JunctionCostReady l S v bases) :
    Works (emitCostCandidates l ps) (ps.length * costCandidateBound N + 1) S
      (some ((), update S (l 11)
        ((bitEncode (ps.filterMap (fun r => localCostRow v bases r.1 r.2))).reverse ++
          S (l 11)))) := by
  have ne {i j : Fin 12} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  induction ps generalizing S with
  | nil =>
    have h : (bitEncode ([] : List (ℕ × ℕ × ℕ × ℕ × ℕ))).reverse = [] := rfl
    simpa only [emitCostCandidates, List.length_nil, Nat.zero_mul, Nat.zero_add,
      List.filterMap_nil, h, List.nil_append, update_eq_self] using pure_run () S
  | cons p ps ih =>
    let w := (costCandidateFragment v bases p.1 p.2).reverse ++ S (l 11)
    let T := update S (l 11) w
    have hT (i : Fin 12) (hi : i ≠ 11) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
    have hr' : JunctionCostReady l T v bases := by
      refine ⟨(hT 0 (by decide)).trans hr.vertexWord, ?_,
        (hT 4 (by decide)).trans hr.oneWord, ?_⟩
      · intro i
        have hne : ∀ i : Fin 3, costBaseRegister i ≠ 11 := by decide
        exact (hT _ (hne i)).trans (hr.basesWord i)
      · intro i hi hj
        have hne : i ≠ 11 := by
          intro h
          have hh := congrArg Fin.val h
          omega
        exact (hT i hne).trans (hr.work i hi hj)
    have hRun := emitCostCandidate_run l S v bases p.1 p.2 N hv hN hr
    have hTail := ih T hr'
    have ht₁₁ : T (l 11) = w := update_self _ _ _
    rw [ht₁₁] at hTail
    simp only [T, update_idem] at hTail
    rw [encode_cost_cons, List.reverse_append, List.append_assoc]
    have h := bind_some (q := fun _ => emitCostCandidates l ps) hRun hTail
    refine h.mono ?_
    simp only [List.length_cons, Nat.succ_mul]
    omega

-- The complete block for a junction uses the original eight-by-eight candidate traversal.
noncomputable def emitJunctionCosts (l : Fin 12 ↪ K) : Program K Unit :=
  emitCostCandidates l ((List.finRange 8).product (List.finRange 8))

-- A checked bounded run writes the entire local sparse cost block.
theorem emitJunctionCosts_run (l : Fin 12 ↪ K) (S : Store K) (v : ℕ) (bases : Fin 3 → ℕ)
    (N : ℕ) (hv : v ≤ N) (hN : ∀ i, bases i ≤ N) (hr : JunctionCostReady l S v bases) :
    Works (emitJunctionCosts l) (64 * costCandidateBound N + 1) S
      (some ((), update S (l 11) ((bitEncode (localCostRows v bases)).reverse ++ S (l 11)))) := by
  have hSize : ((List.finRange 8).product (List.finRange 8)).length = 64 := by decide
  simpa only [hSize, emitJunctionCosts, localCostRows] using
    emitCostCandidates_run l S v bases ((List.finRange 8).product (List.finRange 8)) N hv hN hr

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

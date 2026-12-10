/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPartialLabels
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2Callable

/-! # Closest Fixed Pattern Host -/

@[expose] public section

namespace Cslib.Complexity.ClosestPartialLabels

open Equiv Equiv.Perm Turing
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.Internal.TM2Callable (returnProg returnCfg return_runLe)

set_option autoImplicit false

variable {n k : ℕ}

/- The root word expected by the fixed-pattern host. This is a specification of the supplied
root tape, not a separate root-construction machine. -/
def preparedRoot (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) : List Bool :=
  DepthFirst.frames [wireNode a rad qs (k, fun _ => none)]

/- Only canonical visits with a bounded remaining rank may use the local run theorem. -/
def visit (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) : List Bool → DepthFirst.Outcome
  → Prop :=
  fun w o => ∃ p : PatternNode n k, p.1 ≤ k ∧ w = wireNode a rad qs p ∧ o = outcome a rad qs p

private lemma child_bound (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) (p : PatternNode n k)
    (cs : List (PatternNode n k)) (hs : patternClassify a rad qs p = .children cs) :
    cs.length ≤ 8*rad^2 ∧ ∀ q ∈ cs, q.1 < p.1 := by
  rcases p with ⟨f, p⟩
  unfold patternClassify at hs
  split at hs
  · cases hf : (qs.map extendTarget).find? (fun B => decide (rad < tableCost a p B)) with
    | none => rw [hf] at hs; cases hs
    | some B =>
      rw [hf] at hs
      cases f with
      | zero => cases hs
      | succ f =>
        obtain rfl := DepthFirst.Typed.Outcome.children.inj hs.symm
        have hB : moveCount B ≤ 2*rad := by
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
          rw [extendTarget,sumCongr_refl_eq_viaEmbedding,moveCount_viaEmbedding]
          exact hqs q hq
        constructor
        · rw [List.length_map]
          exact (length_realChoices_le _ _).trans (calc
            _ ≤ (2*rad)*(2*(2*rad)) := Nat.mul_le_mul hk (Nat.mul_le_mul_left 2 hB)
            _ = _ := by ring)
        · intro y hy
          obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp hy
          exact Nat.lt_succ_self f
  · cases hs

/- The exact finite typed pattern trace, with an actual encoded `DepthFirst.Visits` witness. -/
lemma root_visits (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) :
    let P := payloadBound (tapeBound (wireSize a rad qs))
    ∃ visits, visits ≤ (8*rad^2+1)^k ∧
      DepthFirst.Visits (visit a rad qs) P (8*rad^2*(2*P+1))
        [wireNode a rad qs (k, fun _ => none)] (finitePatternSearch a rad qs k (fun _ =>
          none)) visits := by
  obtain ⟨log, ht, hlen⟩ := pattern_visits a rad qs hk hqs
  refine ⟨log.length, hlen, ?_⟩
  have he := ht.to_wire_bounded_fanout (wireNode a rad qs) (fun p => p.1 ≤ k)
    (P := payloadBound (tapeBound (wireSize a rad qs))) (b := 8*rad^2)
    (visit := visit a rad qs)
    (fun p hp => ⟨p, hp, rfl, rfl⟩)
    (wire_length_le a rad qs)
    (fun p cs hp hc => by
      obtain ⟨hlen, hrank⟩ := child_bound a rad qs hk hqs p cs hc
      exact ⟨hlen, fun q hq => (hrank q hq).le.trans hp⟩)
    (by intro p hp; obtain rfl := List.mem_singleton.mp hp; exact le_rfl)
  exact he

/- Uniform initialized-to-return overhead, excluding the exponential visit multiplier.
All operations here are fixed polynomial expressions in `W`, including the definitions of
`tapeBound`, `payloadBound`, and the individual clocks in `localClock`. -/
noncomputable def hostPoly (W : ℕ) : ℕ :=
  let A := tapeBound W
  let P := payloadBound A
  let push := MetaMathlibExt.TM2Composition.pushBound component.machine
  (push+1)*(DepthFirst.visitTime P (8*A^2*(2*P+1)) (localClock A)+1) + (2*P+3)

private lemma host_time_le (W rad k visits initialLength : ℕ)
    (hr : rad ≤ W) (hv : visits ≤ (8 * rad ^ 2 + 1) ^ k)
    (hN : initialLength ≤ 2 * payloadBound (tapeBound W) + 1) :
    let A := tapeBound W
    let P := payloadBound A
    component.haltTime initialLength P (8 * rad^2 * (2*P+1)) (localClock A) visits ≤
      hostPoly W * (8*rad^2+1)^k := by
  let A := tapeBound W
  let P := payloadBound A
  let V := (8*rad^2+1)^k
  let push := MetaMathlibExt.TM2Composition.pushBound component.machine
  let T₁ := DepthFirst.visitTime P (8*rad^2*(2*P+1)) (localClock A)
  let T₂ := DepthFirst.visitTime P (8*A^2*(2*P+1)) (localClock A)
  have hvpos : 1 ≤ V := Nat.pow_pos (by omega)
  have hm : T₁ ≤ T₂ := by
    have ha : rad ≤ A := hr.trans (base_le_tape W)
    dsimp only [T₁, T₂, DepthFirst.visitTime]
    gcongr
  have hsteps : visits*T₁+1 ≤ V*(T₂+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.mul_le_mul (show visits ≤ V from hv) hm
    omega
  change initialLength ≤ 2*P+1 at hN
  have hroot : initialLength+2 ≤ (2*P+3)*V := by
    refine (show initialLength+2 ≤ 2*P+3 by omega).trans ?_
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*P+3) hvpos
  change component.haltTime initialLength P (8*rad^2*(2*P+1)) (localClock A) visits ≤
    ((push+1)*(T₂+1)+(2*P+3))*V
  calc
    _ = (push + 1) * (visits * T₁ + 1) + (initialLength + 2) := by
      unfold DepthFirst.Component.haltTime push
      ring
    _ ≤ (push+1)*(V*(T₂+1)) + (2*P+3)*V :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsteps) hroot
    _ = _ := by ring

set_option maxRecDepth 2048 in
/- From the prepared root, the actual finite DFS host computes exactly `finitePatternSearch`
with polynomial framing/local work times the checked bounded-traversal visit cap. -/
theorem run_prepared_root (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) :
    RunLe component.machine.m (hostPoly (wireSize a rad qs) * (8*rad^2+1)^k)
      (initList component.machine (preparedRoot a rad qs))
      (haltList component.machine [finitePatternSearch a rad qs k (fun _ => none)]) := by
  let W := wireSize a rad qs
  let A := tapeBound W
  let P := payloadBound A
  obtain ⟨visits, hcap, hvis⟩ := root_visits a rad qs hk hqs
  have hlocal : ∀ {w o}, visit a rad qs w o → w.length ≤ P → o.frameLength ≤ 8*rad^2*(2*P+1) →
      component.LocalRun (localClock A) w o := by
    intro w o h _ _
    obtain ⟨node, hn, rfl, rfl⟩ := h
    exact local_run_uniform a rad qs node hn
  have hr := component.runLe_halt hlocal hvis
  have hN : (preparedRoot a rad qs).length ≤ 2*P+1 := by
    have hl := wire_length_le a rad qs (k, fun _ => none) le_rfl
    change (wireNode a rad qs (k, fun _ => none)).length ≤ P at hl
    simp only [preparedRoot, DepthFirst.frames_cons, DepthFirst.frames_nil, List.append_nil,
      MetaMathlibExt.BitstringEncoding.length_delimit]
    omega
  exact hr.mono (host_time_le W rad k visits (preparedRoot a rad qs).length
    (type_sizes_le a rad qs).2.2.2.2 hcap hN)

/- Callable fixed-pattern host; `none` of the label type is a genuine halt instruction. -/
noncomputable abbrev callable := returnProg component.machine.m

set_option maxRecDepth 2048 in
/- Exact callable return with one answer bit and every other stack empty. -/
theorem run_prepared_return (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) :
    RunLe callable (hostPoly (wireSize a rad qs) * (8*rad^2+1)^k)
      (returnCfg none (initList component.machine (preparedRoot a rad qs)))
      ⟨some none, false, Function.update (fun _ => []) .output
        [finitePatternSearch a rad qs k (fun _ => none)]⟩ := by
  have h := return_runLe (run_prepared_root a rad qs hk hqs)
  rwa [Host.haltList_eq] at h

end Cslib.Complexity.ClosestPartialLabels

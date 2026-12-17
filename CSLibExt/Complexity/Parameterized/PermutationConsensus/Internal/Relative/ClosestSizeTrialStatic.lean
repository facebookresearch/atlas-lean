/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeTrialConcrete
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeKRootPolynomial
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.CompletePatternCallEnum
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyRelative

@[expose] public section

/-! # One size trial with both concrete subroutines and a static program -/

namespace Cslib.Complexity.ClosestSizeTrial

open _root_.Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch

set_option autoImplicit false

/- Canonical zero-based relative permutation family. -/
def targetWord {n : ℕ} (qs : List (Equiv.Perm (Fin n))) : List Bool :=
  bitEncode (qs.map PermutationPaddedDistance.values)

/- The leaf's parser and the root builder use the same five framed context fields. -/
theorem leafContext_eq {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (k rad : ℕ) :
    ClosestSizeKRoot.leafContext (targetWord qs) n k rad =
      CompletePatternCallContext.context n k rad qs := rfl

/- The static program for a fixed metric flag. The empty family is only a template for its code. -/
noncomputable def staticTrial (block : Bool) :=
  trial concretePrep (CompletePatternCall.component (n := 0) 0 [] (by simp) block)

/- Semantic input parameters do not change the actual program or any of the trial ports. -/
theorem trial_static {n : ℕ} (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) (block : Bool) :
    trial concretePrep (CompletePatternCall.component rad qs hqs block) = staticTrial block := rfl

/- The typed complete assignment test, including duplicate-table rejection. -/
noncomputable def leafTest {n k : ℕ} (block : Bool) (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (p : Partial k k) : Bool :=
  CompletePatternCall.rawVerdict rad qs block k (packedSlots p)

private theorem packedSlots_inj {k : ℕ} {p q : Partial k k}
    (h : packedSlots p = packedSlots q) : p = q := by
  unfold packedSlots at h
  have he := List.ofFn_inj.mp h
  funext i
  have hi := congrFun he i
  cases hp : p i <;> cases hq : q i
  · rfl
  · rename_i y
    simp only [hp, hq, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at hi
    exact (Nat.ne_of_lt y.isLt hi.symm).elim
  · rename_i y
    simp only [hp, hq, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at hi
    exact (Nat.ne_of_lt y.isLt hi).elim
  · simp only [hp, hq, Option.map_some, Option.getD_some] at hi
    exact congrArg some (Fin.ext hi)

/- The concrete leaf accepts exactly an eligible full permutation whose fixed-pattern search
succeeds. This is the premise of `enumSearch_correct`, not an assumption on the trial. -/
theorem leafTest_correct {n k : ℕ} (block : Bool) (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (p : Partial k k) : leafTest block rad qs p = true ↔
      ∃ a : Equiv.Perm (Fin k), p = full a.toEmbedding ∧ goodPattern block rad qs a = true := by
  have raw : leafTest block rad qs p = true ↔
      ∃ xs : List (Fin k), xs.map Fin.val = packedSlots p ∧
        CompletePatternCall.Accepts xs block rad qs := by
    classical
    unfold leafTest CompletePatternCall.rawVerdict
    simp
  rw [raw]
  unfold CompletePatternCall.Accepts
  constructor
  · rintro ⟨xs, hxs, a, rfl, ha, hs⟩
    have he : packedSlots (full a.toEmbedding) = (List.ofFn a).map Fin.val := by
      simp [packedSlots, full, List.map_ofFn, Function.comp_def]
    refine ⟨a, packedSlots_inj (hxs.symm.trans he.symm), ?_⟩
    change (PermutationPatternEligibility.eligible block a rad &&
      finitePatternSearch a rad qs k (fun _ => none)) = true
    simp only [ha, hs, Bool.true_and]
  · rintro ⟨a, rfl, ha⟩
    have he : (List.ofFn a).map Fin.val = packedSlots (full a.toEmbedding) := by
      simp [packedSlots, full, List.map_ofFn, Function.comp_def]
    have hparts : PermutationPatternEligibility.eligible block a rad = true ∧
        finitePatternSearch a rad qs k (fun _ => none) = true := by
      rw [← Bool.and_eq_true]
      exact ha
    exact ⟨List.ofFn a, he, a, rfl, hparts.1, hparts.2⟩

/- Both concrete components execute with the exact size-loop layout. `U` is any uniform
clock for the concrete leaf on length-`k` tables. -/
theorem static_run {n : ℕ} (block : Bool) (rad k U : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad)
    (time_le : ∀ row : List (Fin k), row.length = k →
      CompletePatternCall.time block k rad qs (bitEncode (row.map Fin.val)) ≤ U) :
    let T := staticTrial block
    let ctx := ClosestSizeKRoot.sharedContext (targetWord qs) n rad
    let answer := enumSearch (leafTest block rad qs) k (rootNode k).2
    RunLe T.prog (350 * (ClosestSizeKRoot.wireSize (targetWord qs) n k rad)^2 +
      dfsTime (CompletePatternCall.component rad qs hqs block)
        (ClosestSizeKRoot.leafContext (targetWord qs) n k rad) k U + 3)
      ⟨some T.entry, T.initial, T.input ctx k⟩
      ⟨some (T.exit answer), false, T.input ctx k⟩ := by
  let P := CompletePatternCall.component rad qs hqs block
  have spec : ClosestLazyEnum.Correct P k (ClosestSizeKRoot.leafContext (targetWord qs) n k rad)
      (leafTest block rad qs) U := by
    constructor
    · intro row hl
      exact ⟨hk, leafContext_eq qs k rad, row, hl, rfl⟩
    · intro p _
      rfl
    · exact time_le
  have hr := concrete_run P (targetWord qs) n k rad U (leafTest block rad qs) spec
  rw [trial_static] at hr
  exact hr.mono (Nat.add_le_add_right (Nat.add_le_add_right
    (ClosestSizeKRoot.clock_le_quadratic (targetWord qs) n k rad) _) _)

end Cslib.Complexity.ClosestSizeTrial

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestFixedPatternHost
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2Callable

/-! # Closest Fixed Pattern Polynomial -/

@[expose] public section

namespace Cslib.Complexity.ClosestPartialLabels

open Equiv Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.Internal.TM2Callable (returnCfg)

set_option autoImplicit false

/- A constant of the fixed classifier and its host, independent of the pattern and input. -/
noncomputable def hostCoefficient : ℕ :=
  100000 * ((MetaMathlibExt.TM2Composition.pushBound component.machine + 1)*3500 + 13)

/- A univariate monomial majorant for the exact host overhead polynomial. -/
lemma hostPoly_le_monomial (W : ℕ) : hostPoly W ≤ hostCoefficient*(W+1)^10 := by
  let A := tapeBound W
  let P := payloadBound A
  let push := MetaMathlibExt.TM2Composition.pushBound component.machine
  have hA : 1 ≤ A := tape_pos W
  have h₁ : A ≤ A^5 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 1 ≤ 5))
  have h₂ : A^2 ≤ A^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : A^3 ≤ A^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₀ : 1 ≤ A^5 := Nat.pow_pos (by omega)
  have hl := localClock_le_monomial A hA
  have ht : DepthFirst.visitTime P (8*A^2*(2*P+1)) (localClock A)+1 ≤ 3500*A^5 := by
    have he : DepthFirst.visitTime P (8*A^2*(2*P+1)) (localClock A)+1 =
        localClock A + 128*A^3 + 48*A^2 + 8*A + 9 := by
      unfold P payloadBound DepthFirst.visitTime
      ring
    rw [he]
    omega
  have hp : 2*P+3 ≤ 13*A^5 := by unfold P payloadBound; omega
  change (push+1)*(DepthFirst.visitTime P (8*A^2*(2*P+1)) (localClock A)+1) + (2*P+3) ≤ _
  calc
    _ ≤ (push+1)*(3500*A^5) + 13*A^5 := Nat.add_le_add (Nat.mul_le_mul_left _ ht) hp
    _ = ((push+1)*3500+13)*A^5 := by ring
    _ = hostCoefficient*(W+1)^10 := by unfold A tapeBound hostCoefficient push; ring

variable {n k : ℕ}

/- Callable fixed-pattern result in the monomial-times-visit-cap form. -/
theorem run_prepared_return_monomial (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) :
    RunLe callable (hostCoefficient*(wireSize a rad qs+1)^10 * (8*rad^2+1)^k)
      (returnCfg none (initList component.machine (preparedRoot a rad qs)))
      ⟨some none, false, Function.update (fun _ => []) .output
        [finitePatternSearch a rad qs k (fun _ => none)]⟩ :=
  (run_prepared_return a rad qs hk hqs).mono (Nat.mul_le_mul_right _ (hostPoly_le_monomial _))

set_option maxRecDepth 2048 in
/- Callable embedding of the fixed-pattern host, preserving every unrelated caller tape. -/
theorem run_prepared_return_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : DepthFirst.Stack K => Bool) Γ) (φ : Option (DepthFirst.Label Lab) → L)
    {M : L → TM2.Stmt Γ L Bool} (he : Embeds E φ callable M)
    (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2*rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2*rad) (S : ∀ j, List (Γ j))
    (ha : Agree E (initList component.machine (preparedRoot a rad qs)).stk S) :
    let out := Function.update (fun _ => []) (DepthFirst.Stack.output : DepthFirst.Stack K)
      [finitePatternSearch a rad qs k (fun _ => none)]
    ∃ T, RunLe M (hostCoefficient*(wireSize a rad qs+1)^10 * (8*rad^2+1)^k)
      ⟨some (φ (some .next)), false, S⟩ ⟨some (φ none), false, T⟩ ∧
      Agree E out T ∧ Frame E S T := by
  have hr := run_prepared_return_monomial a rad qs hk hqs
  exact runLe_embed φ he hr ha

end Cslib.Complexity.ClosestPartialLabels

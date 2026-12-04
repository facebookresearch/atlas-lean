/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ExactSubsetSum
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import MathlibExt.Computability.TuringMachine.Composition

/-!
# An executable recognizer for binary SUBSET-SUM

The decision problem used in the completeness theorem tests for a sublist. Here a recognizer
parses the actual word and runs the exact subset-sum algorithm, including on lists with repeated
entries. Equality of decision problems transfers completeness, not a polynomial bound on this
recognizer's execution.

Sources: Sipser, *Introduction to the Theory of Computation*, third edition, §§7.3–7.5;
Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, fourth edition, §35.5.
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open Cslib.Algorithms.Lean.ExactSubsetSum
open Cslib.CookLevin MetaMathlibExt.ComplexityTheory

/-- Read the target-first framed binary word; reject a malformed word. On a valid word,
accept precisely when the largest attainable sum at most the target equals the target. -/
def subsetSumDP (x : List Bool) : Bool :=
  match SSVerify.decodeSS x with
  | none => false
  | some (as, t) => decide ((exactSubsetSum as t).ret = t)

/-- On a canonical encoding, the DP recognizes the sublist specification, including an empty
selection for a zero target. -/
theorem subsetSumDP_encodeSS {as : List ℕ} {t : ℕ} :
    subsetSumDP (encodeSS as t) = true ↔ ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  rw [subsetSumDP, SSVerify.decodeSS_eq_some.mpr (rfl : encodeSS as t = _)]
  simp only [decide_eq_true_eq]
  obtain ⟨⟨ys, hy, hval⟩, hle, hmax⟩ := exactSubsetSum_optimal as t
  constructor
  · exact fun he => ⟨ys, hy, hval.trans he⟩
  · rintro ⟨l, hl, rfl⟩
    exact le_antisymm hle (hmax l hl le_rfl)

/-- The executable DP and the canonical NP-complete language agree on *every* bit string,
not only on outputs of the encoder. -/
theorem subsetSumDP_eq_subsetSumDec : subsetSumDP = subsetSumDec := by
  classical
  funext x
  cases hd : SSVerify.decodeSS x with
  | none =>
    have hno : ¬ ∃ as t, encodeSS as t = x ∧ ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
      rintro ⟨as, t, he, _⟩
      have := SSVerify.decodeSS_eq_some.mpr he
      simp_all
    simp only [subsetSumDP, hd, subsetSumDec, decide_eq_false hno]
  | some p =>
    obtain ⟨as, t⟩ := p
    obtain rfl := (SSVerify.decodeSS_eq_some.mp hd).symm
    exact Bool.eq_iff_iff.mpr (subsetSumDP_encodeSS.trans subsetSumDec_encodeSS_eq_true.symm)

/-- The language recognized by the DP is in NP and is hard for NP under polynomial-time
many-one reductions, with the canonical bit encodings and multi-stack machine model. -/
theorem subsetSumDP_npComplete : Cslib.Complexity.NPComplete subsetSumDP := by
  rw [subsetSumDP_eq_subsetSumDec]
  exact subsetSumDec_npComplete

/-- A polynomial-time machine for this language would put every language in NP in P.
No polynomial-time machine or separation is assumed to exist. -/
theorem np_subset_p_of_subsetSumDP_mem_p (h : subsetSumDP ∈ P) : NP ⊆ P := by
  intro L hL
  obtain ⟨f, hf, he⟩ := subsetSumDP_npComplete.2 L hL
  have hcomp : subsetSumDP ∘ f ∈ P := comp_mem_P h hf
  exact (show L = subsetSumDP ∘ f from funext he) ▸ hcomp

end Cslib.Complexity.Karp

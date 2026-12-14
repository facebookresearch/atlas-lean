/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst

/-!
# Polynomial-time Turing reductions
-/

@[expose] public section

namespace Cslib.Complexity

open Classes MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open PolynomialEncoding.StreamScan

/-- **Polynomial-time Turing reduction.** A binary language $L$ is Cook reducible to $K$ if a
polynomial-time deterministic computation decides $L$ with membership queries to $K$. A query
may depend on the input and the history of all previous queries and answers; the number and
lengths of the queries are polynomially bounded in the input length.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, web draft (2007),
Chapter 2, Exercise 12 (definition of Cook reducibility). -/
def PolyTuringRed (L K : DecisionProblem) : Prop := L ∈ PWithOracle K

private abbrev Input := List Bool × List (List Bool × Bool)

private theorem polyFirst : IsPolyTime (Prod.fst : Input → List Bool) := by
  apply polyEncoded (polyField true false)
  rintro ⟨x, h⟩
  change field true false (delimit (bitEncode x) ++ bitEncode h) = bitEncode x
  simp [field_delimit]

-- Skip the input frame, open the first history entry, and skip its query frame.
private def answerBits (s : List Bool) := field false true (field true false (field false true s))
private def answer (i : Input) := (answerBits (bitEncode i)).headD false

private theorem polyAnswer : IsPolyTime answer := by
  have hr : IsPolyTime answerBits := ((polyField false true).comp (polyField true false)).comp
    (polyField false true)
  have hh : IsPolyTime (fun s : List Bool => s.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  exact polyEncoded ((hr.comp hh).comp isPolyTime_singleton) (fun _ => rfl)

private theorem answer_single (x q : List Bool) (b : Bool) : answer (x, [(q, b)]) = b := by
  change (field false true (field true false (field false true
    (delimit (bitEncode x) ++ (delimit (delimit (bitEncode q) ++ [b]) ++ []))))).headD false = b
  rw [field_delimit]
  change (field false true (field true false
    (delimit (delimit (bitEncode q) ++ [b]) ++ []))).headD false = b
  rw [field_delimit]
  simp only [ite_true, Bool.false_eq_true, ite_false, List.append_nil]
  rw [field_delimit]
  simp

/-- **One query suffices for a polynomial-time many-one reduction.** If $L$ reduces many-one to
$K$ in polynomial time, a polynomial-time procedure computes one query of polynomially bounded
length. Its polynomial-time decision function returns the oracle's bit unchanged, and the
result decides $L$.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, January 2007 web version,
Chapter 2, Definition 2.7 (many-one reduction) and Exercise 12 (Cook reduction).
The one-query statement is proved here. -/
theorem PolyManyOneRed.exists_oneQuery {L K : DecisionProblem} (h : PolyManyOneRed L K) :
    ∃ (f : List Bool → List Bool) (q : Polynomial ℕ)
        (final : List Bool × List (List Bool × Bool) → Bool),
      IsPolyTime (fun i : List Bool × List (List Bool × Bool) => f i.1) ∧ IsPolyTime final ∧
      (∀ x b, final (x, [(f x, b)]) = b) ∧ ∀ x, (f x).length ≤ q.eval x.length ∧
        evalOracle (q.eval x.length) (fun i => f i.1) final K x 1 [] = L x := by
  obtain ⟨f, hf, hcorrect⟩ := h
  obtain ⟨q, hq⟩ := hf.length_bound
  refine ⟨f, q, answer, polyFirst.comp hf, polyAnswer, fun x b => answer_single x (f x) b,
    fun x => ⟨hq x, ?_⟩⟩
  simp [evalOracle, hq, answer_single, hcorrect]

/-- **Many-one reduction implies Cook reduction.** Every polynomial-time many-one reduction of
binary languages is a polynomial-time Turing reduction.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, January 2007 web version,
Chapter 2, Definition 2.7 (many-one reduction) and Exercise 12 (Cook reduction).
The implication is proved here. -/
theorem PolyManyOneRed.polyTuringRed {L K : DecisionProblem} (h : PolyManyOneRed L K) :
    PolyTuringRed L K := by
  obtain ⟨f, q, final, hf, hg, _, hrun⟩ := h.exists_oneQuery
  refine ⟨1, q, fun i => f i.1, final, hf, hg, fun x => ?_⟩
  simp only [Polynomial.eval_one, (hrun x).2]

end Cslib.Complexity

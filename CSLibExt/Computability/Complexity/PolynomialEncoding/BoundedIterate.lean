/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Bounded iteration with a polynomial bound on the intermediate values

`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate` runs a polynomial-time map `f` once more
than the length of the encoding of its argument, provided every application of `f` lengthens the
encoding by at most a constant. This file replaces that hypothesis by a polynomial bound on the
values actually reached, and starts the iteration from a polynomial-time function of the input:

* `isPolyTime_iterate_start`: if `start` and `f` are polynomial-time and, for every input `a`,
  the first `n + 1` iterates of `f` from `start a` have encodings of length at most `B(n)`, where
  `n` is the length of the encoding of `start a` and `B` is a polynomial, then
  `a ↦ f^[n + 1] (start a)` is polynomial-time.

The machine is the iterated machine of `MetaMathlibExt.TM2Iteration`, whose run lemma only needs
a bound on the values reached from the given argument.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open Turing StateTransition Function MetaMathlibExt MetaMathlibExt.TM2Composition
open MetaMathlibExt.TM2Iteration MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section machine

variable {β βΓ : Type} {eβ : β → List βΓ} {f : β → β} (h : TM2ComputableInPolyTime eβ eβ f)

/-- **Time bound of the bounded iteration.** For a machine with time bound $T$ and a bound $B$ on
the lengths of the values reached, the polynomial $4X + 2 + (X + 1)(T \circ B + 4B + 3)$. -/
private noncomputable def boundedIterTime (B : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp B + Polynomial.C 4 * B + Polynomial.C 3)

private theorem boundedIter_run (B : Polynomial ℕ) (b : β)
    (hB : ∀ i ≤ (eβ b).length + 1, (eβ (f^[i] b)).length ≤ B.eval (eβ b).length) :
    ∃ s ≤ (boundedIterTime h B).eval (eβ b).length,
      (flip bind (iterTM h.tm (glue h h)).step)^[s]
          (some (initList (iterTM h.tm (glue h h)) (inp h b))) =
        some (haltList (iterTM h.tm (glue h h)) (out h (f^[(eβ b).length + 1] b))) := by
  set N := (eβ b).length with hNdef
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h (B.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) hB
  refine ⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [boundedIterTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    change s' ≤ (N + 1) * (h.time.eval (B.eval N) + 4 * B.eval N + 3) at hs'
    omega
  · rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃

/-- **Bounded iteration from a start value.** For a map $g : \alpha \to \beta$ and a polynomial
$B$ bounding, for every $a$, the lengths of the encodings of the first $n + 1$ iterates of $f$
from $g(a)$, where $n$ is the length of the encoding of $g(a)$: the computation of
$a \mapsto f^{n+1}(g(a))$ with the input encoded as the encoding of $g(a)$, by the iterated
machine of $h$ with time bound `boundedIterTime h B`. -/
private noncomputable def boundedIterComputable {α : Type} (g : α → β) (B : Polynomial ℕ)
    (hB : ∀ a, ∀ i ≤ (eβ (g a)).length + 1,
      (eβ (f^[i] (g a))).length ≤ B.eval (eβ (g a)).length) :
    TM2ComputableInPolyTime (fun a => eβ (g a)) eβ
      (fun a => f^[(eβ (g a)).length + 1] (g a)) where
  tm := iterTM h.tm (glue h h)
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := boundedIterTime h B
  outputsFun a := Classical.choice <| by
    obtain ⟨s, hs, he⟩ := boundedIter_run h B (g a) (hB a)
    exact ⟨⟨⟨s, he⟩, hs⟩⟩

end machine

/-- **Bounded iteration from a polynomial-time start is polynomial-time.** Let `start : α → β`
and `f : β → β` be polynomial-time and let `B` be a polynomial such that for every `a`, writing
`n` for the length of the encoding of `start a`, the encodings of `f^[i] (start a)` for
`i ≤ n + 1` have length at most `B(n)`. Then `a ↦ f^[n + 1] (start a)` is polynomial-time. -/
theorem isPolyTime_iterate_start {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {start : α → β} {f : β → β} (hs : IsPolyTime start) (hf : IsPolyTime f) (B : Polynomial ℕ)
    (hB : ∀ a, ∀ i ≤ (bitEncode (start a)).length + 1,
      (bitEncode (f^[i] (start a))).length ≤ B.eval (bitEncode (start a)).length) :
    IsPolyTime fun a => f^[(bitEncode (start a)).length + 1] (start a) := by
  obtain ⟨h₁⟩ := hs
  obtain ⟨h⟩ := hf
  let h₁' : TM2ComputableInPolyTime (bitEncode (α := α)) (fun a => bitEncode (start a)) id :=
    { h₁ with outputsFun := h₁.outputsFun }
  exact ⟨compComputable h₁' (boundedIterComputable h start B hB)⟩

end Cslib.Complexity.PolynomialEncoding

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Bounded iteration with a polynomial bound on every iterate

`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate` iterates a polynomial-time map whose
application lengthens an encoding by at most a constant. This module keeps its machine and replaces
the hypothesis by a polynomial bound on the length of every iterate in terms of the length of the
start value. A step that appends a whole row to an output, for example, then lengthens the encoding
by a polynomial in the length of the start value even though the rows do not grow.

## Main declarations

* `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate_bound`: if `f` is polynomial-time and a
  polynomial `q` bounds the length of the encoding of `f^[i] b` by `q` at the length of the encoding
  of `b`, for every `i` up to the length of the encoding of `b` plus one, then
  `b ↦ f^[n + 1] b`, where `n` is the length of the encoding of `b`, is polynomial-time.
-/

@[expose] public section

namespace MetaMathlibExt.TM2Iteration

open Turing StateTransition Function TM2Composition

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section main

variable {β βΓ : Type} {eβ : β → List βΓ} {f : β → β} (h : TM2ComputableInPolyTime eβ eβ f)

/-- The time bound of the iterated machine when every iterate has length at most `q` at the length
of the start value.

Source: derived here. -/
noncomputable def iterTimeQ (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp q + Polynomial.C 4 * q + Polynomial.C 3)

theorem iter_run_q (q : Polynomial ℕ)
    (hq : ∀ b i, i ≤ (eβ b).length + 1 → (eβ (f^[i] b)).length ≤ q.eval (eβ b).length)
    (b : β) :
    ∃ s ≤ (iterTimeQ h q).eval (eβ b).length,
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
  obtain ⟨s', hs', P₃⟩ := run_loop h (q.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (fun i hi => hq b i hi)
  refine ⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [iterTimeQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    change s' ≤ (N + 1) * (h.time.eval (q.eval N) + 4 * q.eval N + 3) at hs'
    omega
  · rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃

/-- The iterated machine, under a polynomial bound on the length of every iterate.

Source: derived here. -/
noncomputable def iterComputableQ (q : Polynomial ℕ)
    (hq : ∀ b i, i ≤ (eβ b).length + 1 → (eβ (f^[i] b)).length ≤ q.eval (eβ b).length) :
    TM2ComputableInPolyTime eβ eβ (fun b => f^[(eβ b).length + 1] b) where
  tm := iterTM h.tm (glue h h)
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := iterTimeQ h q
  outputsFun b := Classical.choice <| by
    obtain ⟨s, hs, he⟩ := iter_run_q h q hq b
    exact ⟨⟨⟨s, he⟩, hs⟩⟩

end main

end MetaMathlibExt.TM2Iteration

namespace MetaMathlibExt.ComplexityTheory

open BitstringEncoding

/-- **Bounded iteration of a polynomial-time function under a polynomial length bound.** Let
$f : \beta \to \beta$ be polynomial-time computable for a type $\beta$ with a canonical bitstring
encoding $e$, and let $q$ be a polynomial such that $|e(f^i(b))| \le q(|e(b)|)$ for every
$b \in \beta$ and every $i \le |e(b)| + 1$. Then the map sending $b$ to $f^{n+1}(b)$, where
$n = |e(b)|$, is polynomial-time computable.

Source: derived here. -/
theorem IsPolyTime.iterate_bound {β : Type} [BitstringEncoding β] {f : β → β} (hf : IsPolyTime f)
    (q : Polynomial ℕ)
    (hq : ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ q.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  exact ⟨TM2Iteration.iterComputableQ h q hq⟩

end MetaMathlibExt.ComplexityTheory

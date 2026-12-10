/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Bounded iteration with a polynomial bound on every intermediate value

`MathlibExt.Computability.TuringMachine.Iteration` proves that `b ↦ f^[n + 1] b`, with `n` the
length of the encoding of `b`, is polynomial-time when `f` is and each application lengthens the
encoding by at most a constant. The same iterated machine is polynomial-time under the weaker
hypothesis that, for some polynomial `q`, every value `f^[i] b` with `i ≤ n + 1` has an encoding of
length at most `q(n)` (`isPolyTime_iterate_of_bound`); this file reruns the time analysis of that
machine under this hypothesis.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Poly

open Turing StateTransition Function MetaMathlibExt MetaMathlibExt.TM2Iteration
open MetaMathlibExt.TM2Composition

section main

variable {β βΓ : Type} {eβ : β → List βΓ} {f : β → β} (h : TM2ComputableInPolyTime eβ eβ f)

/-- **Time bound of the iterated machine under a length bound.** For a polynomial-time machine
with time bound $T$ and a polynomial $q$ bounding the lengths of all intermediate values, the
polynomial $4X + 2 + (X + 1)(T \circ q + 4q + 3)$. -/
noncomputable def iterTimeQ (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp q + Polynomial.C 4 * q + Polynomial.C 3)

theorem iter_run_q (q : Polynomial ℕ)
    (hq : ∀ b, ∀ i ≤ (eβ b).length + 1, (eβ (f^[i] b)).length ≤ q.eval (eβ b).length) (b : β) :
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

/-- **The iterated machine under a length bound.** The polynomial-time computation of
$b \mapsto f^{n+1}(b)$, $n = |e(b)|$, by the iterated machine of $h$, with time bound
`iterTimeQ h q`, when every $f^i(b)$ with $i \le n + 1$ has an encoding of length at most
$q(n)$. -/
noncomputable def iterComputableQ (q : Polynomial ℕ)
    (hq : ∀ b, ∀ i ≤ (eβ b).length + 1, (eβ (f^[i] b)).length ≤ q.eval (eβ b).length) :
    TM2ComputableInPolyTime eβ eβ (fun b => f^[(eβ b).length + 1] b) where
  tm := iterTM h.tm (glue h h)
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := iterTimeQ h q
  outputsFun b := Classical.choice <| by
    obtain ⟨s, hs, he⟩ := iter_run_q h q hq b
    exact ⟨⟨⟨s, he⟩, hs⟩⟩

end main

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory in
/-- **Bounded iteration under a polynomial length bound.** Let $f : \beta \to \beta$ be
polynomial-time computable and let $q$ be a polynomial such that, for every $b \in \beta$ with
encoding of length $n$, every $f^i(b)$ with $i \le n + 1$ has an encoding of length at most $q(n)$.
Then $b \mapsto f^{n+1}(b)$ is polynomial-time computable. -/
theorem isPolyTime_iterate_of_bound {β : Type} [BitstringEncoding β] {f : β → β}
    (hf : IsPolyTime f) (q : Polynomial ℕ)
    (hq : ∀ b, ∀ i ≤ (bitEncode b).length + 1,
      (bitEncode (f^[i] b)).length ≤ q.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  exact ⟨iterComputableQ h q hq⟩

end Cslib.Complexity.TQBF.Poly

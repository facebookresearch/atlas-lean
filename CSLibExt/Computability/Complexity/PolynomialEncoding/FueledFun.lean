/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Fueled
public import MathlibExt.Computability.TuringMachine.IterationBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fueled step machines computing functions

`Fueled` builds NP verifiers from step machines. This module builds *functions*: a polynomial-time
`init`, a step function with a raw implementation, and a polynomial-time `out` give the
polynomial-time function `a ↦ out (step^[n + 1] (init a))`, where `n` is the length of the encoding
of `init a`, provided that the encodings of the iterates stay polynomially long.

For a machine that appends to an output, `orbit_bound` derives such a bound from the sizes of its
two kinds of fields: those that are bounded by the start (`A`, growing by at most a constant per
step) and the output (`O`, growing per step by at most the size of the first kind).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

open MetaMathlibExt ComplexityTheory BitstringEncoding

/-- The iterates of a step function that appends to an output, where the other fields grow by a
constant per step and one step appends at most `k` times their size, have polynomially long
encodings. The output measure `O` is at most `K` times the length of the encoding.

Source: derived here. -/
theorem orbit_bound_weighted {β : Type} [BitstringEncoding β] (f : β → β) (A O : β → ℕ)
    (K k c₁ c₂ c₃ : ℕ) (hA : ∀ b, A (f b) ≤ A b + c₁) (hO : ∀ b, O (f b) ≤ O b + k * A b + c₂)
    (hs : ∀ b, (bitEncode b).length ≤ A b + O b + c₃) (hA' : ∀ b, A b ≤ (bitEncode b).length)
    (hO' : ∀ b, O b ≤ K * (bitEncode b).length) :
    ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ q.eval (bitEncode b).length := by
  refine ⟨Polynomial.X + Polynomial.C c₁ * (Polynomial.X + 1) + Polynomial.C K * Polynomial.X +
    (Polynomial.X + 1) * (Polynomial.C k * Polynomial.X + Polynomial.C c₂ +
      Polynomial.C k * Polynomial.C c₁ * (Polynomial.X + 1)) + Polynomial.C c₃,
    fun b i hi => ?_⟩
  have hAi : ∀ i, A (f^[i] b) ≤ A b + i * c₁ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have := hA (f^[i] b)
      rw [Nat.succ_mul]
      omega
  have hOi : ∀ i, O (f^[i] b) ≤ O b + i * (k * A b + c₂ + k * c₁ * i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hO (f^[i] b)
      have h2 := Nat.mul_le_mul_left k (hAi i)
      nlinarith [h1, h2, ih, Nat.zero_le (k * c₁ * i), Nat.zero_le (k * c₁)]
  have h1 := hs (f^[i] b)
  have h2 := hAi i
  have h3 := hOi i
  have hA0 := hA' b
  have hO0 := hO' b
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  set n := (bitEncode b).length
  have hi1 : i ≤ n + 1 := hi
  have e1 : i * c₁ ≤ c₁ * (n + 1) := by nlinarith
  have e2 : i * (k * A b + c₂ + k * c₁ * i) ≤ (n + 1) * (k * n + c₂ + k * c₁ * (n + 1)) := by
    apply Nat.mul_le_mul hi1
    have : k * c₁ * i ≤ k * c₁ * (n + 1) := Nat.mul_le_mul_left _ hi1
    have : k * A b ≤ k * n := Nat.mul_le_mul_left k hA0
    omega
  omega

/-- The iterates of a step function that appends to an output, where the other fields grow by a
constant per step and one step appends at most `k` times their size, have polynomially long
encodings.

Source: derived here. -/
theorem orbit_bound {β : Type} [BitstringEncoding β] (f : β → β) (A O : β → ℕ) (k c₁ c₂ c₃ : ℕ)
    (hA : ∀ b, A (f b) ≤ A b + c₁) (hO : ∀ b, O (f b) ≤ O b + k * A b + c₂)
    (hs : ∀ b, (bitEncode b).length ≤ A b + O b + c₃) (hA' : ∀ b, A b ≤ (bitEncode b).length)
    (hO' : ∀ b, O b ≤ (bitEncode b).length) :
    ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ q.eval (bitEncode b).length :=
  orbit_bound_weighted f A O 1 k c₁ c₂ c₃ hA hO hs hA' (fun b => by simpa using hO' b)

/-- A function computed by a fueled step machine is polynomial-time.

Source: derived here. -/
theorem isPolyTime_fueled {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {init : α → β} (hinit : IsPolyTime init) {step : β → β}
    (hstep : IsPolyTime step) (q : Polynomial ℕ)
    (hq : ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (step^[i] b)).length ≤ q.eval (bitEncode b).length)
    {out : β → γ} (hout : IsPolyTime out) :
    IsPolyTime (fun a => out (step^[(bitEncode (init a)).length + 1] (init a))) :=
  hinit.comp ((hstep.iterate_bound q hq).comp hout)

/-- The encoding of a list of bits has three bits per element.

Source: derived here. -/
theorem length_bitEncode_listBool (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitEncode_cons, List.length_append, ih, bitEncode_bool]
    simp [length_delimit]
    omega

theorem length_bitEncode_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    (bitEncode (l₁ ++ l₂)).length = (bitEncode l₁).length + (bitEncode l₂).length := by
  rw [Rep.bitEncode_append, List.length_append]

theorem length_bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  rw [bitEncode_cons, List.length_append, length_delimit]

theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

namespace Rep

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- Appending a constant list.

Source: derived here. -/
theorem append_const (c : List β) : Rep (fun l : List β => l ++ c) :=
  Rep.comp (f := fun l : List β => (l, c)) (g := fun p : List β × List β => p.1 ++ p.2)
    (Rep.pair Rep.id (Rep.const c)) Rep.append

/-- Prepending a constant list.

Source: derived here. -/
theorem const_append (c : List β) : Rep (fun l : List β => c ++ l) :=
  Rep.comp (f := fun l : List β => (c, l)) (g := fun p : List β × List β => p.1 ++ p.2)
    (Rep.pair (Rep.const c) Rep.id) Rep.append

/-- A function of the context in a triple `(a, b, context)`.

Source: derived here. -/
theorem ctx {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ] {f : γ → δ}
    (h : Rep f) : Rep (fun a : α × β × γ => f a.2.2) :=
  Rep.comp (f := fun a : α × β × γ => a.2.2) (g := f)
    (Rep.comp (f := fun a : α × β × γ => a.2) (g := fun u : β × γ => u.2) Rep.snd Rep.snd) h

/-- The second component of a triple.

Source: derived here. -/
theorem second {γ : Type} [BitstringEncoding γ] : Rep (fun a : α × β × γ => a.2.1) :=
  Rep.comp (f := fun a : α × β × γ => a.2) (g := fun u : β × γ => u.1) Rep.snd Rep.fst

end Rep

end Cslib.Complexity.PolynomialEncoding.Fueled

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# A bounded counter loop for a composable stack program

An input counter is unary and holds the number of iterations, not an input variable name. A
separate stack counts completed iterations. The host's `forLoop_le` theorem accounts for each
body call as well as transfer of the counter back to its original stack. The body has to supply
its own verified run bound, and its invariant can refer to the iteration index.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Bounded stack-program iteration on a unary count.**
Install a partial body inside an input-counted loop, preserving failure exits.

Source: introduced here. -/
def forUnary (counter done : K) (body : Program K Unit) : Program K Unit where
  Lab := Bool ⊕ body.Lab
  start := .inl false
  prog pc ret
    | .inl false => forHead counter done true (pc (.inr body.start)) (pc (.inl true))
    | .inl true => xfer done [⟨counter, true⟩] (pc (.inl true)) (ret (some ()))
    | .inr label => body.prog (fun inner => pc (.inr inner))
        (fun result => result.elim (ret none) (fun _ => pc (.inl false))) label

/-- **A bounded unary loop restores its counter and realizes its invariant.**
An actual bounded run follows from a uniform body bound and a store invariant. The two
counter stacks are restored; its extra step count is linear in the unary iteration count.

Source: derived here. -/
theorem forUnary_run (counter done : K) (hne : counter ≠ done) (body : Program K Unit)
    (n B : ℕ) (P : ℕ → Store K → Prop)
    (hP : ∀ i S T, (∀ k, k ≠ counter → k ≠ done → T k = S k) → P i S → P i T)
    (hBody : ∀ i < n, ∀ S : Store K, S counter = cnt true (n - 1 - i) →
      S done = cnt true (i + 1) → P i S →
      ∃ T, Works body B S (some ((), T)) ∧ T counter = S counter ∧ T done = S done ∧ P (i + 1) T)
    (S : Store K) (hc : S counter = cnt true n) (hd : S done = []) (h0 : P 0 S) :
    (forUnary counter done body).Runs (n * (B + 1) + n + 2) S
      (fun result T => result = some () ∧ T counter = cnt true n ∧ T done = [] ∧ P n T) := by
  intro L M pc ret hm v
  have hcall (i : ℕ) (hi : i < n) (A : Store K) (ha : A counter = cnt true (n - 1 - i))
      (hb : A done = cnt true (i + 1)) (hpi : P i A) :
      ∃ (w : Bool) (T : Store K),
        RunLe M B ⟨some (pc (.inr body.start)), Flag.tag true, A⟩
          ⟨some (pc (.inl false)), w, T⟩ ∧
        T counter = A counter ∧ T done = A done ∧ P (i + 1) T := by
    obtain ⟨T, hwork, ht₁, ht₂, ht₃⟩ := hBody i hi A ha hb hpi
    obtain ⟨result, U, w, hrun, hres⟩ := hwork L M (fun inner => pc (.inr inner))
      (fun result => result.elim (ret none) (fun _ => pc (.inl false))) (fun l => hm (.inr l))
      (Flag.tag true)
    rcases result with _ | u
    · cases hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
      exact ⟨w, _, hrun, ht₁, ht₂, ht₃⟩
  obtain ⟨T, hr, htc, htd, htp⟩ := forLoop_le (M := M) (c := counter) (cd := done)
    (uc := true) (ucd := true) (head := pc (.inl false)) (body := pc (.inr body.start))
    (rest := pc (.inl true)) (next := ret (some ()))
    (hm (.inl false)) (hm (.inl true)) hne n B P hP hcall v S hc hd h0
  exact ⟨some (), T, Flag.tag false, hr, rfl, htc, htd, htp⟩

/- Adding an input-sized unary counter is a word copy with a homogeneous input, not a loop
indexed by a natural number parsed from arbitrary binary input. -/
theorem addUnary_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (S : Store K) (m n : ℕ) (ha : S a = cnt true m) (hb : S b = cnt true n) (ht : S tmp = []) :
    Works (copy a b tmp) (2 * m + 2) S (some ((), update S b (cnt true (m + n)))) := by
  have h := copy_run a b tmp hab hat hbt S ht
  simpa only [ha, hb, cnt, List.length_replicate, List.reverse_replicate, List.replicate_add]
    using h

end Cslib.Complexity.PolynomialEncoding.StackWords

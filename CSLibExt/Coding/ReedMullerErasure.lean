/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Single-erasure recovery on a Reed–Muller evaluation grid

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.7, p. 287.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open Finset MvPolynomial

variable {F σ : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq F] [DecidableEq σ]

/-- **Recovering one polynomial evaluation.** On the full grid $F^s$ with $|F|=q$, if the
polynomial has total degree less than $s(q-1)$, its value at any point $a$ is the negative sum
of its evaluations at the remaining points. In particular this recovers the value at the origin.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.7, p. 287, for the origin; the formula here
permits an arbitrary erased point. -/
theorem eval_eq_neg_sum_erase (P : MvPolynomial σ F)
    (hdeg : P.totalDegree < Fintype.card σ * (Fintype.card F - 1)) (a : σ → F) :
    eval a P = -∑ z ∈ univ.erase a, eval z P := by
  apply eq_neg_of_add_eq_zero_left
  exact (add_sum_erase univ (fun z ↦ eval z P) (mem_univ a)).trans
    (P.sum_eval_eq_zero (by simpa [Nat.mul_comm] using hdeg))

/-- **Unique completion of a Reed–Muller word.** Suppose the unerased entries of $r$ agree
with some word of order $d<s(q-1)$ on $F^s$. Filling the erasure at $a$ gives a codeword
if and only if the inserted symbol is the negative sum of the unerased entries. No value of
$r(a)$ is used and there is no assumption that $r$ itself is a codeword.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.7, p. 287, for the polynomial identity at the
origin. The unique-completion statement at an arbitrary point is proved here. -/
theorem update_mem_code_iff_eq_neg_sum_erase {d : ℕ}
    (hd : d < Fintype.card σ * (Fintype.card F - 1)) (r : (σ → F) → F) (a : σ → F)
    (hr : ∃ w ∈ code F σ d, ∀ z ≠ a, r z = w z) (v : F) :
    Function.update r a v ∈ code F σ d ↔ v = -∑ z ∈ univ.erase a, r z := by
  have recover {w : (σ → F) → F} (hw : w ∈ code F σ d) (h : ∀ z ≠ a, r z = w z) :
      w a = -∑ z ∈ univ.erase a, r z := by
    obtain ⟨P, hP, heval⟩ := mem_code_iff.mp hw
    rw [← heval, eval_eq_neg_sum_erase P (hP.trans_lt hd)]
    congr 1
    exact sum_congr rfl fun z hz ↦ (heval z).trans (h z (mem_erase.mp hz).1).symm
  constructor
  · intro hv
    simpa using recover hv (fun z hz ↦ (Function.update_of_ne hz ..).symm)
  · obtain ⟨w, hw, h⟩ := hr
    intro hv
    suffices Function.update r a v = w by rwa [this]
    funext z
    by_cases hz : z = a
    · subst z
      simpa using hv.trans (recover hw h).symm
    · exact (Function.update_of_ne hz ..).trans (h z hz)

end Cslib.CodingTheory.ReedMuller

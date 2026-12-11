/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RareTapeAmplification
import Mathlib.Tactic.NormNum

/-!
# The exceptional starting tapes depend on the input

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.5, p. 205, asks for very few bad tape choices. The explicit
two-defect family here tests the interpretation as a per-input bound. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace RareTapeAmplificationTest

open MathlibExt.Complexity.RareTapeAmplification Finset

/-- **One bad tape per input, not the same one.** Fix any alphabet of at least sixteen starting
tapes, and two distinct tapes $u,v$. Every other row enumerates the four old coins perfectly.
The exceptional rows repeat coin zero or coin one. A binary input has old error one quarter;
using the same sampler and vote for both inputs, the wrong starting tapes form the singleton
$\{u\}$ on false and $\{v\}$ on true. Thus their number stays one as the alphabet grows, while
the error probability decreases as the reciprocal of its size.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.5, final item, p. 205, asks for amplification. This imperfect
extractor and its input-dependent exceptional sets are diagnostics supplied here. -/
theorem two_defects {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] (u v : Z) (huv : u ≠ v)
    (hsize : 16 ≤ Fintype.card Z) :
    let E := fun z (s : Fin 4) ↦ if z = u then 0 else if z = v then 1 else s
    let run := fun (x : Bool) (s : Fin 4) ↦ x ^^ decide (s = if x then 1 else 0)
    let bad := fun x ↦ univ.filter (fun z ↦ answer E run x z ≠ x)
    (∃ U : Finset Z, U.card = 16) ∧ Flat E 16 (1 / 8) ∧
      (∀ x, freq (univ.filter fun s ↦ run x s ≠ x) = 1/4) ∧
      (∀ x, bad x = {if x then v else u}) ∧ (∀ x, freq (bad x) = (Fintype.card Z : ℝ)⁻¹) := by
  intro E run bad
  have hE z (hz : z ∉ ({u,v} : Finset Z)) (T : Finset (Fin 4)) :
      freq (univ.filter fun s ↦ E z s ∈ T) = freq T := by
    simp only [mem_insert, mem_singleton, not_or] at hz; simp [E, hz.1, hz.2]
  have hflat := defects E {u,v} (K := 16) (by decide) hE
  have hsingle (x : Bool) : bad x = {if x then v else u} := by
    ext z; simp only [bad, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : z = u
    · subst z; cases x <;> simp [answer, run, E, huv]
    by_cases h1 : z = v
    · subst z; cases x <;> simp [answer, run, E, huv.symm]
    have hz : E z = id := by funext s; simp [E, h0, h1]
    have hv : answer E run x z = x := by
      unfold answer; rw [hz]; cases x <;> dsimp only [run, id] <;> decide +kernel
    rw [hv]; cases x <;> simp [h0, h1]
  obtain ⟨U,_,hU⟩ := exists_subset_card_eq (show 16 ≤ (univ : Finset Z).card by simpa using hsize)
  refine ⟨⟨U,hU⟩, ?_, ?_, hsingle, fun x ↦ by simp [freq, hsingle]⟩
  · convert hflat using 1; norm_num [huv]
  · intro x; cases x <;> norm_num [freq, run] <;> decide

end RareTapeAmplificationTest

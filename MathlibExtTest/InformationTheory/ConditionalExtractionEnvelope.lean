/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalExtractionEnvelope
import Mathlib.Tactic.NormNum

/-!
# A budget-crossing chord gives a strictly larger extraction error

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problems 6.7–6.8, pp. 206–207, define the guessing budget and
observation-tagged comparison. The binary public-seed example below is a finite-menu test.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.ConditionalExtractionEnvelope Finset
open MathlibExt.Probability.MarkovMixing MathlibExt.Probability.FiniteStatisticalDistance

namespace ConditionalExtractionEnvelopeTest

/-- **Mixing beats every affordable single source.** A public fair bit selects whether to flip
the input bit. The two posterior laws are uniform or concentrated at false. At guess budget
$3/4$ the only affordable pure law has zero error, but equal mixing with the point mass
achieves joint TV $1/4$, the exact maximum. Below $1/2$ no law is feasible; at $1/2$ and $1$
the maxima are respectively zero and $1/2$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.8, pp. 206–207, studies a general extractor transfer bound.
This exact binary diagnostic is for a specific menu, budget and revealed seed. -/
theorem strict_gain :
    let p := fun (i x : Bool) ↦ if i then (if x then (0 : ℝ) else 1) else 1/2
    let c := fun i ↦ peak (p i)
    let K := fun i ↦ output Bool.xor (p i)
    let ref := fun _ : Bool × Bool ↦ (1/4 : ℝ)
    let r := fun i ↦ tvDist (K i) ref
    let w := fun _ : Bool ↦ (1/2 : ℝ)
    candidates c r (1/4) = ∅ ∧ candidates c r (1/2) = {0} ∧ candidates c r 1 = {0,1/2} ∧
      candidates c r (3/4) = {0,1/4} ∧ (∀ i, c i ≤ 3/4 → r i = 0) ∧ Feasible c (3/4) w ∧
        tvDist (sharedMass w K) (sharedMass w (fun _ ↦ ref)) = 1/4 := by
  intro p c K ref r w
  have U : (univ : Finset Bool) = {true,false} := by decide
  have cp (i : Bool) : c i = if i then 1 else 1/2 := by
    cases i <;> norm_num [c,peak,U,p,sup'_insert]
  have rp (i : Bool) : r i = if i then 1/2 else 0 := by
    cases i <;> norm_num [r,K,ref,tvDist_eq_sum_abs_sub_div_two,output,Fintype.sum_prod_type,
      Fintype.sum_bool,p,sum_filter]
    norm_num [show #(({true,false} : Finset Bool).filter (· = false)) = 1 by decide,
      show #(({true,false} : Finset Bool).filter (· = true)) = 1 by decide]
  have enumerate (b v : ℝ) : v ∈ candidates c r b ↔
      (1/2 ≤ b ∧ 0 = v) ∨ (1 ≤ b ∧ 1/2 = v) ∨ (1/2 < b ∧ b < 1 ∧ b-1/2 = v) := by
    simp only [candidates,mem_union,mem_image,mem_filter,mem_univ,true_and,Prod.exists,
      Bool.exists_bool,cp,rp,Bool.false_eq_true,↓reduceIte]; constructor <;>
      rintro (h|h) <;> grind
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · ext v; norm_num [enumerate]
  · ext v; norm_num [enumerate,eq_comm]
  · ext v; norm_num [enumerate,eq_comm]
  · ext v; norm_num [enumerate,eq_comm]
  · intro i; cases i <;> norm_num [cp,rp]
  · refine ⟨fun _ ↦ by norm_num [w], ?_, ?_⟩ <;> norm_num [Fintype.sum_bool,cp,w]
  · rw [tvDist_sharedMass (show ∀ i, 0 ≤ w i by intro i; norm_num [w])]
    change (∑ i, w i * r i) = _; norm_num [Fintype.sum_bool,rp,w]

end ConditionalExtractionEnvelopeTest

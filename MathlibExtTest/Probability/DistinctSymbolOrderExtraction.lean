/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DistinctSymbolOrderExtraction
import Mathlib.Tactic

/-! # Permutation extraction conditional on distinct support

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, “IID-Bit Sources”, p. 167, whose von Neumann pair rule is the case of alphabet $\{0,1\}$ and $k=2$. Vadhan motivates exact extraction from biased draws. This block rule outputs an ordering rather than a bit and allows public disclosure of the whole accepted support. -/

open MathlibExt.Probability.DistinctSymbolOrderExtraction Finset
namespace DistinctSymbolOrderExtractionTest
-- For either ordering of two distinct Boolean symbols, the chance of that ordering
-- is 3/16 under a common bias of 1/4, even though the input symbol probabilities differ.
private noncomputable def p (b : Bool) : ℝ := if b then 1/4 else 3/4
example (σ : Equiv.Perm (Fin 2)) :
    (∏ i,p (fill (univ : Finset Bool) (by decide) σ i))=3/16 := by
  let e := (univ : Finset Bool).equivFinOfCardEq (show (univ : Finset Bool).card=2 by decide)
  change (∏ i,p (e.symm (σ i)).val)=_
  rw [Equiv.prod_comp σ (fun j ↦ p (e.symm j).val), Equiv.prod_comp e.symm (fun j ↦ p j.val)]
  change (∏ j ∈ (univ : Finset Bool).attach,p j.val)=_
  rw [prod_attach]; norm_num [Fintype.prod_bool,p]
end DistinctSymbolOrderExtractionTest

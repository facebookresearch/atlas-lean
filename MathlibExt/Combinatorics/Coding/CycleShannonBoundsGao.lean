/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.CycleCode
import all MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleSevenLowerBound
import Mathlib.Data.Nat.Digits.Defs

/-!
# Gao's length-200 code for the seven-cycle

Gao and Buys–Polak–Zuiddam use the same 367 starting words, eight pairs and forty-block product
tree for the seven-cycle, but different auxiliary sets. Here the auxiliary words are generated
from the common base by Gao's coordinate transformation and one replacement (§4). Kernel checks
verify pairwise separation, absence of words meeting both port labels, and the base profile with
321 neutral words (not 322). The product then gives Gao's printed size directly, without
truncating a larger code or enumerating the words in dimension 200.
-/

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

set_option linter.style.longLine false in
/-- **Gao's code size in dimension 200.** $M_{40}$ is the natural number
$4085567963379990282748597333793399773399910167372462
112610203714626938509773125898252337545387866277249$,
the cardinality Gao prints for a code of length $200$ for the $7$-cycle.

Source: Y. Gao, *A Recursive Construction Improving the Lower Bound on the Shannon Capacity of
$C_7$*, [Theorem 1, p. 1](https://arxiv.org/pdf/2607.27869v1#page=1). -/
@[expose] public def gao2026M40 : ℕ :=
  4085567963379990282748597333793399773399910167372462112610203714626938509773125898252337545387866277249

private def digitAt (w i : ℕ) := w / 7 ^ i % 7

-- In the first and fourth coordinates, 9 - d is 2 - d modulo 7 for a base-seven digit d.
private def auxiliaryWord (w : ℕ) : ℕ :=
  let d := digitAt w
  let t := Nat.ofDigits 7 [(9 - d 1) % 7, d 3, d 0, (9 - d 2) % 7, d 4]
  if t = Nat.ofDigits 7 [2, 4, 6, 3, 5] then Nat.ofDigits 7 [1, 5, 6, 3, 5] else t

private def gaoAux : List ℕ := baseWords.map auxiliaryWord

private lemma gaoAux_sep : gaoAux.Pairwise Sep := by decide +kernel

private lemma gaoAux_hits : ∀ x ∈ gaoAux, (hits false x && hits true x) = false := by
  decide +kernel

private def gaoProfile : BPZProfile := ⟨367, 8, 367, 321⟩

private lemma gaoRealized : Realized 5 gaoProfile :=
  ⟨baseWithAux gaoAux gaoAux_sep gaoAux_hits, by decide +kernel⟩

/-- **Gao's code of dimension 200 for the 7-cycle.** Let $M_{40}$ be Gao's printed dimension-200
cardinality, a natural number with 103 decimal digits. There is a finite set $A$ of words of
length $200$ over $\mathbb{Z}/7\mathbb{Z}$ that is an independent code for the $7$-cycle and has
exactly $M_{40}$ elements.

Source: Y. Gao, *A Recursive Construction Improving the Lower Bound on the Shannon Capacity of
$C_7$*, [Theorem 1, p. 1](https://arxiv.org/pdf/2607.27869v1#page=1) and §5, Proposition 8,
p. 6. -/
public theorem gao2026Construction :
    ∃ A : Finset (Fin 200 → ZMod 7), IsCycleCode 7 A ∧ A.card = gao2026M40 := by
  obtain ⟨T, hT⟩ := realizedForty gaoRealized
  obtain ⟨A, hA, hcard⟩ := T.exists_code
  rw [hT] at hcard
  exact ⟨A, hA, hcard.trans (by decide +kernel)⟩

/-- **Gao's lower bound for the capacity of the 7-cycle.** Let $M_{40}$ be Gao's printed
dimension-200 cardinality, a natural number with 103 decimal digits. The Shannon capacity of the
$7$-cycle is at least $M_{40}^{1/200}$, as an inequality in $[0, \infty]$.

Source: Y. Gao, *A Recursive Construction Improving the Lower Bound on the Shannon Capacity of
$C_7$*, [Theorem 1, p. 1](https://arxiv.org/pdf/2607.27869v1#page=1). -/
public theorem gao2026LowerBound :
    ENNReal.rpow (gao2026M40 : ENNReal) ((200 : ℝ)⁻¹) ≤ shannonCapacityCycle 7 :=
  cycleConstruction_implies_lowerBound 7 200 _ (by decide) gao2026Construction

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPairColumns

/-!
# Exact stack postcondition of the original natural-pair column parser

The parser's frame relation preserves all untouched stacks. Combine it with
the successful local store to obtain one exact store formula, convenient
for sequential composition with the graph checks.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt BitstringEncoding TM2Embedding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **On a successful parse only the consumed input and the two canonical columns change.**

Source: derived here. -/
def parsedPairColumnStore (k : ListNatPair.K ↪ K) (S : Store K) (xs : List (ℕ × ℕ)) : Store K :=
  update (setTwo S (k (.output false)) (k (.output true)) (bitEncode (xs.map Prod.fst))
    (bitEncode (xs.map Prod.snd))) (k .input) []

/-- **Actual raw pair-list parse with an exact whole-store postcondition.** The input
may be malformed or noncanonical, and the original decoder determines the result.

Source: derived here. -/
theorem projectNatPairs_exact_run (k : ListNatPair.K ↪ K) (S : Store K)
    (he : ∀ i, i ≠ ListNatPair.K.input → S (k i) = []) :
    Works (projectNatPairs k) (16 * (S (k .input)).length + 3) S
      ((bitDecode (α := List (ℕ × ℕ)) (S (k .input))).map fun xs =>
        ((), parsedPairColumnStore k S xs)) := by
  refine (projectNatPairs_run k S he).weaken le_rfl ?_
  intro ans T h
  obtain ⟨hAns, hFrame, hAgree⟩ := h
  cases hDec : bitDecode (α := List (ℕ × ℕ)) (S (k .input)) with
  | none =>
    have heq : ans = none := by simpa only [hDec, Option.map_none] using hAns
    simp only [heq, Option.map_none]
  | some xs =>
    have heq : ans = some () := by simpa only [hDec, Option.map_some] using hAns
    have hData := hAgree xs hDec
    let U := parsedPairColumnStore k S xs
    have hAt (i : ListNatPair.K) : U (k i) = pairListResult xs i := by
      have hp (j : ListNatPair.K) (hj : i ≠ j) := k.injective.ne hj
      by_cases h0 : i = .input
      · subst i
        change U (k .input) = []
        exact update_self _ _ _
      by_cases heL : i = .output false
      · subst i
        change U (k (.output false)) = bitEncode (xs.map Prod.fst)
        simp only [U, parsedPairColumnStore, setTwo, update_of_ne (hp _ h0),
          update_of_ne (hp (.output true) (by decide)), update_self]
      by_cases heR : i = .output true
      · subst i
        change U (k (.output true)) = bitEncode (xs.map Prod.snd)
        simp only [U, parsedPairColumnStore, setTwo, update_of_ne (hp _ h0), update_self]
      have hRest : pairListResult xs i = [] := by
        cases i with
        | input => exact (h0 rfl).elim
        | output b => cases b
                      · exact (heL rfl).elim
                      · exact (heR rfl).elim
        | acc b => cases b <;> rfl
        | pair j => cases j with
                    | pair z => cases z <;> rfl
                    | buffer | left | right => rfl
      simp only [U, parsedPairColumnStore, setTwo, update_of_ne (hp _ h0),
        update_of_ne (hp _ heL), update_of_ne (hp _ heR), he i h0, hRest]
    have hStore : T = U := by
      funext j
      by_cases hMem : ∃ i : ListNatPair.K, k i = j
      · obtain ⟨i, rfl⟩ := hMem
        have hi : T (k i) = pairListResult xs i := by
          simpa [pairListEmbedding] using hData i
        exact hi.trans (hAt i).symm
      · have hNot (i : ListNatPair.K) : j ≠ k i := fun hp => hMem ⟨i, hp.symm⟩
        have hj : T j = S j := hFrame j (fun i H => hMem ⟨i, H⟩)
        simp only [hj, U, parsedPairColumnStore, setTwo, update_of_ne (hNot .input),
          update_of_ne (hNot (.output false)), update_of_ne (hNot (.output true))]
    simp only [heq, hStore, Option.map_some]
    rfl

end Cslib.Complexity.PolynomialEncoding.StackWords

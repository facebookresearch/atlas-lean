/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.BinaryWordDeletion

/-!
# The Fibonacci switch

On the Fibonacci word, the substitution $a \mapsto aab$, $b \mapsto ab$ has the same effect
as deleting the first $b$ and then the first $a$. We prove this directly on finite prefixes:
the square of the Fibonacci substitution is conjugate to the switch by the word $ab$.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 45,
  pp. 21–22. https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

private def switchBlock (x : Bool) : List Bool :=
  if x then [true, true, false] else [true, false]

-- `fibMorph` uses the opposite Boolean encoding; complement its input and output
-- when comparing its square with the switch.
private theorem fibMorph_sq_append_ab (w : List Bool) :
    (fibMorph (fibMorph w)).map (!·) ++ [true, false] =
      [true, false] ++ (w.map (!·)).flatMap switchBlock := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [fibMorph, fibMorph_append, List.map_append, List.append_assoc, ih,
      List.map_cons, List.flatMap_cons]
    cases x <;> rfl

/-- **The Fibonacci switch.** Let $f = abaab\cdots$ be the Fibonacci word, the infinite
Fibonacci word with each $0$ written as $a$ and each $1$ as $b$, and let $\mu$ be the
substitution $a \mapsto aab$, $b \mapsto ab$. Then $D(f)$ is the image $\mu(f)$ of $f$ under
$\mu$, where $D$ deletes the first $b$ and the first $a$ of a word.

In the paper's description, $\mu(f)$ is the word obtained from $f$ by replacing each level-2
supertile $aba$ by $aab$ and keeping each $ab$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 45
(`jis-2025-25.1.5-thm-45`). -/
public theorem fibonacci_switch :
    IsSubstitutionImage (fun x => if x then [true, true, false] else [true,
        false]) (fun i => !fibInf i)
      (deletion (fun i => !fibInf i)) := by
  change IsSubstitutionImage switchBlock (fun i => !fibInf i) (deletion (fun i => !fibInf i))
  rw [deletion_of_head_ab (by decide : (!fibInf 0) = true) (by decide : (!fibInf 1) = false)]
  constructor
  · have hlength (w : List Bool) : w.length ≤ (w.flatMap switchBlock).length := by
      induction w with
      | nil => simp
      | cons x w ih =>
        rw [List.length_cons, List.flatMap_cons, List.length_append]
        have h : 1 ≤ (switchBlock x).length := by cases x <;> decide
        omega
    intro N
    refine ⟨N, ?_⟩
    simpa only [List.length_ofFn] using hlength (List.ofFn fun j : Fin N => !fibInf j)
  · intro m i hi
    let p := List.ofFn fun j : Fin m => fibInf j
    let q := (p.map (!·)).flatMap switchBlock
    have hq_eq : q = (List.ofFn fun j : Fin m => !fibInf j).flatMap switchBlock := by
      simp only [q, p, List.map_ofFn, Function.comp_def]
    rw [← hq_eq] at hi ⊢
    have hp : p <+: fibWord m := by
      rw [List.prefix_iff_getElem]
      have hlen : p.length ≤ (fibWord m).length := by
        simpa [p] using (Nat.le_of_succ_le (fibWord_length m))
      refine ⟨hlen, fun j hj => ?_⟩
      have hj' := hj.trans_le hlen
      simpa only [p, List.getElem_ofFn, ← List.getElem_eq_getD (h := hj') false] using
        (fibInf_agrees m j hj').symm
    obtain ⟨s, hs⟩ := hp
    cases s with
    | nil =>
      have hlen := fibWord_length m
      rw [← hs] at hlen
      simp [p] at hlen
    | cons b s =>
      -- One more source letter supplies the trailing `ab` used by the conjugacy.
      obtain ⟨t, ht⟩ : ∃ t, (fibMorph (fibMorph (b :: s))).map (!·) = [true, false] ++ t := by
        refine ⟨((fibMorph (fibMorph (b :: s))).map (!·)).drop 2, ?_⟩
        cases b <;> rfl
      have hq : (fibWord (m + 2)).map (!·) = ([true, false] ++ q) ++ t := by
        change (fibMorph (fibMorph (fibWord m))).map (!·) = _
        rw [← hs, fibMorph_append, fibMorph_append, List.map_append, ht, ← List.append_assoc,
          fibMorph_sq_append_ab]
      have hbound : i + 2 < (fibWord (m + 2)).length := by
        have hlen := congrArg List.length hq
        simp at hlen
        omega
      have hindex : ((fibWord (m + 2)).map (!·)).getD (i + 2) false = q.getD i false := by
        rw [hq, getD_append_prefix _ t _ (by simp; omega)]
        rfl
      have hmap : i + 2 < ((fibWord (m + 2)).map (!·)).length := by simpa using hbound
      rw [← List.getElem_eq_getD (h := hmap) false, List.getElem_map,
        List.getElem_eq_getD (h := hbound) false, fibInf_agrees _ _ hbound] at hindex
      exact hindex

end MetaMathlibExt

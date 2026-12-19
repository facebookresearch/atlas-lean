/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SymbolFixingWalk
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# A free, fixed, free ternary input

On two vertices let one of three symbols flip and the other two stay. A fixed flip in the
middle changes the sign of the bias, but not its magnitude; only the two free cells mix.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace SymbolFixingWalkTest

open MathlibExt.InformationTheory.SymbolFixingWalk MathlibExt.Probability.MarkovMixing Finset

/-- **A ternary permutation labeling.** On Boolean vertices, label zero exchanges the vertices;
labels one and two act by the identity. All three maps are bijections.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the hint concerns a ternary labeled graph; the example with one
flip and two identity labels on two vertices is chosen here. -/
@[expose] def labels (a : Fin 3) : Equiv.Perm Bool :=
  if a = 0 then Equiv.swap false true else Equiv.refl Bool

private lemma free (p : Bool → ℝ) (y : Bool) : advance labels none p y = (p (!y) + 2*p y)/3 := by
  cases y <;> simp [advance, labels, atom, Fin.sum_univ_succ] <;> ring

private lemma flip (p : Bool → ℝ) (y : Bool) : advance labels (some 0) p y = p (!y) := by
  cases y <;> simp [advance, labels, atom, ite_mul]

/-- **The middle fixed label contributes no mixing.** On the ternary labeling with one flip
and two identities, start at false. Two independent uniform symbols surrounding a forced zero
produce law $(4/9,5/9)$, with TV $1/18$ from fair. The averaged transition has spectral bound
$1/3$, so this attains the two-free-step bound, not a three-random-step estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem gives no numerical example; a free–forced-flip–free
input on the two-state graph is shown here to have TV 1/18. -/
theorem interleaved : let s := ![none, some (0 : Fin 3), none]
    let p := output labels false s
    Spectral labels (1/3) ∧ freeCount s = 2 ∧ p false = 4/9 ∧ p true = 5/9 ∧
      tvDist p (fun _ ↦ 1/2) = 1/18 := by
  intro s p
  refine ⟨⟨by norm_num, ?_⟩, by decide +revert +kernel, ?_⟩
  · intro f hf; rw [Fintype.sum_bool] at hf
    have H : f true = -f false := by linarith
    simp [free, H]; ring_nf; rfl
  · have hz (w : Fin 0 → Option (Fin 3)) (y : Bool) :
        output labels false w y = (if false = y then 1 else 0) := by simp [output, endpoint, source]
    have hq : p false = 4/9 ∧ p true = 5/9 := by
      dsimp only [p]; rw [output_succ labels false s, output_succ labels false (Fin.init s),
        output_succ labels false (Fin.init (Fin.init s))]
      change advance labels none (advance labels (some 0) (advance labels none _)) false = _ ∧ _
      norm_num [s, Fin.init, free, flip, hz]
    exact ⟨hq.1, hq.2, by norm_num [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool, hq.1, hq.2]⟩

end SymbolFixingWalkTest

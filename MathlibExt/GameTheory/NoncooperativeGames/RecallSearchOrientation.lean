/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Recall search can distinguish opposite orientations of the same offers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RecallSearchOrientation

/-- **Value of seeing one offer free and optionally inspecting the other.** Each offer
is uniform on zero, one and two. Given the first value, the next cyclic value occurs
with probability $p$, and the preceding one with probability $1-p$. Keeping the first
is free; learning the second costs $c$, after which the better of the two can be taken.
The decision to pay is made *after* seeing the first offer, without knowing the second.
Reversing the order replaces $p$ by $1-p$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, describes staged
choices. The dependent offer law, recall and inspection decision are defined here. -/
def value (p c : ℝ) :=
  let after := fun x y z : ℝ => max x (p * max x y + (1 - p) * max x z - c)
  (after 0 1 2 + after 1 2 0 + after 2 0 1) / 3

/-- **The better first inspection depends on information missing even from unordered pairs.**
Each directed successor pair has mass $p/3$ and its reverse has mass $(1-p)/3$.
Every orientation parameter therefore gives the same labeled one-dimensional marginals
and the same distribution on unordered pairs. For $0<p<1/2$, the first inspection in
the successor orientation strictly beats the reverse exactly when $p<c<2-p$. Outside
that open cost interval the values agree. Inside it the difference is one third of the
smallest of $c-p,1-2p,2-p-c$. Replacing $p$ by $1-p$ reverses which order is better
without changing either marginal or the unordered-pair frequencies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, concerns choices
following observations. The inspection premiums and the orientation reversal are proved here. -/
theorem orientation (p : ℝ) (bias : p ∈ Set.Ioo 0 (1 / 2)) :
    let mass := fun (t : ℝ) (i j : Fin 3) =>
      if i=j then 0 else if j=i + 1 then t / 3 else (1 - t) / 3
    (∀ t ∈ Set.Icc (0 : ℝ) 1,∀ i : Fin 3,
      mass t i 0 + mass t i 1 + mass t i 2=1 / 3 ∧ mass t 0 i + mass t 1 i + mass t 2 i=1 / 3 ∧
      ∀ j, j≠i → mass t i j + mass t j i=1 / 3) ∧
      ∀ c≥0, let G := value p c - value (1 - p) c
        G=max 0 (min (c - p) (min (1 - 2 * p) (2 - p - c))) / 3 ∧
          (0<G ↔ c ∈ Set.Ioo p (2 - p)) ∧ (G=0 ↔ c≤p ∨ 2 - p≤c) := by
  intro mass
  refine ⟨?_, ?_⟩
  · intro t _ i; fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
      first | (intro j ne; fin_cases j <;> first | exact (ne rfl).elim | norm_num [mass]; ring) |
        (norm_num [mass]; ring)
  · intro c nn G
    have law : G=max 0 (min (c - p) (min (1 - 2 * p) (2 - p - c))) / 3 := by
      dsimp only [G, value]; norm_num; grind [bias.1, bias.2]
    refine ⟨law, ?_, ?_⟩ <;> rw [law] <;> grind [bias.1, bias.2]

end MathlibExt.GameTheory.RecallSearchOrientation

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.TwoProverGame
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Anchoring a two-prover game

The α-anchored game of a two-prover game adds a fresh anchor question `none` for each prover.
The referee samples the original question pair, independently replaces each question by the
anchor with probability `α`, and accepts automatically when either question is the anchor.

## References

* M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel Repetition for Nonlocal Games*,
  SIAM Journal on Computing 51(2), 2022.
-/

@[expose] public section

namespace Cslib.Complexity.PCP.TwoProverGame

/-- **Anchor coin.** For `α ∈ [0, 1]`, the law on `Bool` that gives `true` probability `α`
and `false` probability `1 - α`. -/
noncomputable def anchorCoin (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal α else ENNReal.ofReal (1 - α)) (by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal α + ENNReal.ofReal (1 - α) = 1
    rw [← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2)]
    simp)

/-- **The α-anchored game.** For finite question types `X`, `Y` and answer types `A`, `B`,
and `α ∈ [0, 1]`, the anchored game has question types `Option X`, `Option Y`, with `none`
as the fresh anchor, and the same answer types `A`, `B`. Its referee samples the original
question pair jointly from `G.questionLaw`, then independently replaces each question by
`none` with probability `α`; both replacement choices are independent of the original pair.
It accepts automatically if either question is `none`, and otherwise uses `G.accept`.

Source: M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel Repetition for Nonlocal Games*,
SIAM Journal on Computing 51(2), 2022. -/
noncomputable def anchoredGame {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    (G : TwoProverGame X Y A B) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TwoProverGame (Option X) (Option Y) A B where
  questionLaw := G.questionLaw.bind fun q =>
    (anchorCoin α hα).bind fun anchorX =>
      (anchorCoin α hα).map fun anchorY =>
        (if anchorX then none else some q.1, if anchorY then none else some q.2)
  accept := fun x y a b =>
    match x, y with
    | some x, some y => G.accept x y a b
    | _, _ => true

end Cslib.Complexity.PCP.TwoProverGame

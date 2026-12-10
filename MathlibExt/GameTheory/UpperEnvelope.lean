/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.GameTheory.UpperEnvelope

open Convexity Finset LemkeHowsonWanted
variable {M : Type*} [Fintype M] [Nonempty M]

/-- **Upper envelope for two opposing actions.** At probability $q$ of the second column,
the envelope is the greatest height among the affine payoff lines joining each row's two
endpoint payoffs.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §3.12, Figure 3.7 and discussion, pp. 87–89, on $[0,1]$. -/
noncomputable def height (A : M → Fin 2 → ℝ) (q : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => (1 - q) * A i 0 + q * A i 1

omit [Fintype M] [Nonempty M] in
private theorem rowValue (A : M → Fin 2 → ℝ) (i : M) (y : StdSimplex ℝ (Fin 2)) :
    ∑ j, A i j * y.weights j = (1 - y.weights 1) * A i 0 + y.weights 1 * A i 1 := by
  have h := y.total_of_fintype; rw [Fin.sum_univ_two] at h ⊢
  rw [show 1 - y.weights 1 = y.weights 0 by linarith]; ring

/-- **Best responses are exactly the lines touching the upper envelope.** Against any
mixture of two columns with second-column probability $q$, a row is a pure best response
if and only if its line has height equal to the envelope at $q$. This permits ties at the
top but not intersections of lines strictly below it.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §3.12, pp. 87–89, especially the discussion of Figure 3.7. -/
theorem bestResponse_iff_touches (A : M → Fin 2 → ℝ) (y : StdSimplex ℝ (Fin 2)) (i : M) :
    i ∈ bestResponses₁ A y ↔
      (1 - y.weights 1) * A i 0 + y.weights 1 * A i 1 = height A (y.weights 1) := by
  classical
  simp only [bestResponses₁, mem_filter, mem_univ, true_and, rowValue]
  let f i := (1 - y.weights 1) * A i 0 + y.weights 1 * A i 1
  change (∀ k, f k ≤ f i) ↔ f i = univ.sup' univ_nonempty f
  constructor
  · intro h
    exact le_antisymm (le_sup' f (mem_univ i)) (sup'_le _ _ (fun k _ => h k))
  · intro h k; rw [h]; exact le_sup' f (mem_univ k)

/-- **Only top intersections can support mixing.** If two rows have positive probability in
an equilibrium against a two-column mixture, both lines reach the envelope at the same column
probability. A crossing below a third line therefore cannot support mixing between those rows.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §3.12, pp. 88–89, discussion of the upper-envelope test. -/
theorem used_rows_touch {A B : M → Fin 2 → ℝ} {x : StdSimplex ℝ M} {y : StdSimplex ℝ (Fin 2)}
    (he : IsBimatrixNash A B x y) {i k : M} (hi : 0 < x.weights i) (hk : 0 < x.weights k) :
    let q := y.weights 1
    (1 - q) * A i 0 + q * A i 1 = height A q ∧ (1 - q) * A k 0 + q * A k 1 = height A q :=
  let br := ((isBimatrixNash_iff A B x y).mp he).1
  ⟨(bestResponse_iff_touches _ _ _).mp (br i hi.ne'),
    (bestResponse_iff_touches _ _ _).mp (br k hk.ne')⟩

end MathlibExt.GameTheory.UpperEnvelope

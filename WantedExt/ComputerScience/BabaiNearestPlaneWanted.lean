/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane
public import MathlibExt.LinearAlgebra.Matrix.QR

@[expose] public section

open InnerProductSpace
open scoped Matrix

namespace Cslib.Algorithms.NumericalLinearAlgebra.Babai

/-- **Babai's nearest-plane algorithm.** For a finite ordered linearly independent family
`b` and a target `t` in a real inner product space, start with residual `r = t` and process
indices in descending order. Round the projection onto each unnormalized Gram–Schmidt
vector to the nearest integer, subtract that integer multiple of the original vector,
and return `y = t - r`. The output belongs to the integer span of `b` and satisfies
`|inner ℝ (gramSchmidt ℝ b j) (t - y)| ≤ ‖gramSchmidt ℝ b j‖ ^ 2 / 2` for every `j`.
Half-integer ties round toward positive infinity.

For integer-coordinate families in finite-dimensional Euclidean space and rational targets,
the Gram–Schmidt recurrence and the descending sweep can be evaluated in exact rational
arithmetic, yielding the same output after casting to the reals. The target is assumed
rational for this computational refinement. Linear independence is sufficient for the
nearest-plane guarantee; the family may be a basis of its span. The unnormalized vectors
are those normalized to form `MathlibExt.LinearAlgebra.Matrix.QR.qrQ`.

Sources: L. Babai, "On Lovász' Lattice Reduction and the Nearest Lattice Point Problem",
Combinatorica 6(1), 1986, pp. 1–13; O. Regev, *Lattices in Computer Science*,
Tel Aviv University, 2004, Lecture 3, §1. -/
theorem_wanted babaiNearestPlane_guarantees {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (b : Fin n → E) (hb : LinearIndependent ℝ b) (t : E) :
    let v := gramSchmidt ℝ b
    let r := (List.finRange n).foldr
      (fun j r => r - (round (inner ℝ r (v j) / inner ℝ (v j) (v j)) : ℝ) • b j) t
    babaiNearestPlane b t = t - r ∧
      babaiNearestPlane b t ∈ Submodule.span ℤ (Set.range b) ∧
      (∀ j : Fin n, |inner ℝ (v j) (t - babaiNearestPlane b t)| ≤ ‖v j‖ ^ 2 / 2) ∧
      ∀ (d k : ℕ) (a : Fin k → Fin d → ℤ) (s : Fin d → ℚ),
        let aQ : Fin k → Fin d → ℚ := fun j i => (a j i : ℚ)
        ∃ w : Fin k → Fin d → ℚ,
          (∀ j, w j = aQ j - ∑ i ∈ Finset.Iio j,
            ((w i ⬝ᵥ aQ j) / (w i ⬝ᵥ w i)) • w i) ∧
          babaiNearestPlane (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))
              (WithLp.toLp 2 (fun i => (s i : ℝ))) =
            WithLp.toLp 2 (fun i => ((s - (List.finRange k).foldr
              (fun j r => r - (round ((r ⬝ᵥ w j) / (w j ⬝ᵥ w j)) : ℚ) • aQ j) s) i : ℝ))

end Cslib.Algorithms.NumericalLinearAlgebra.Babai

end

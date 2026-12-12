/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming

/-! # Euclidean coordinates for the binary Hamming cube -/

@[expose] public section

namespace HammingCube

/-- For any coordinate type `ι`, map a Boolean word to the real zero-one vector
whose coordinates are zero for `false` and one for `true`. Finiteness is needed for the
Euclidean norm formula, not for the vector itself.
Sources:
O'Connell et al., *Haplotype estimation for biobank-scale data sets*, Online Methods,
“Divisive K-Means clustering to partition the data”, https://doi.org/10.1038/ng.3583. -/
noncomputable def vertex {ι : Type*} (x : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => if x i then 1 else 0

/-- For any two Boolean words on the same finite coordinate type, the squared Euclidean
norm of the difference of their zero-one vectors is the number of differing coordinates.
This also holds for an empty coordinate type.
Sources:
Derived here from zero-one coding; O'Connell et al., Online Methods,
“Divisive K-Means clustering to partition the data”, https://doi.org/10.1038/ng.3583. -/
theorem norm_vertex_sub_sq {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    ‖vertex x - vertex y‖ ^ 2 = (hammingDist x y : ℝ) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, hammingDist, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change ((if x i then (1 : ℝ) else 0) - (if y i then 1 else 0)) ^ 2 = _
  cases x i <;> cases y i <;> norm_num

end HammingCube

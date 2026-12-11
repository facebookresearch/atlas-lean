/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.AntipodalCover

@[expose] public section

open Metric MathlibExt.Topology.Homotopy.AntipodalCover

namespace MathlibExtTest.Topology.Homotopy.AntipodalCover

/-- The case $n = 2$: three closed sets covering $S^2$. -/
example (A : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hA : ∀ i, IsClosed (A i)) (hcover : ⋃ i, A i = Set.univ) :
    ∃ i, ∃ x, x ∈ A i ∧ -x ∈ A i :=
  exists_antipodal_mem_of_isClosed_cover A hA hcover

/-- Non-vacuity in the case $n = 1$: the two closed half-circles $x_0 \ge 0$ and $x_0 \le 0$
cover the circle. -/
example (A : Fin 2 → Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hA0 : A 0 = {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      0 ≤ (x : EuclideanSpace ℝ (Fin 2)) 0})
    (hA1 : A 1 = {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (x : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0}) :
    ∃ i, ∃ x, x ∈ A i ∧ -x ∈ A i := by
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (x : EuclideanSpace ℝ (Fin 2)) 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  refine exists_antipodal_mem_of_isClosed_cover A (fun i => ?_) ?_
  · fin_cases i
    · rw [Fin.zero_eta, hA0]
      exact isClosed_le continuous_const hc
    · rw [Fin.mk_one, hA1]
      exact isClosed_le hc continuous_const
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    rcases le_total 0 ((x : EuclideanSpace ℝ (Fin 2)) 0) with h | h
    · exact ⟨0, by rw [hA0]; exact h⟩
    · exact ⟨1, by rw [hA1]; exact h⟩

/-- The orthogonal projection of $S^2$ onto the plane of its first two coordinates is not
injective. -/
example : ¬ Function.Injective fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (WithLp.toLp 2 fun i : Fin 2 => (x : EuclideanSpace ℝ (Fin 3)) i.castSucc :
      EuclideanSpace ℝ (Fin 2)) :=
  not_injective_of_continuous _ <| (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous.comp continuous_subtype_val

/-- In particular the unit circle of $\mathbb{R}^2$ is not homeomorphic to a subset of the line. -/
example (s : Set (EuclideanSpace ℝ (Fin 1))) :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ s) :=
  isEmpty_homeomorph_sphere s

end MathlibExtTest.Topology.Homotopy.AntipodalCover

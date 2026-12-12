/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG
public import CSLibExt.MachineLearning.Factorization.NMF

@[expose] public section

namespace Cslib.CommunicationComplexity

open MathlibExt.Computability.CommunicationComplexity
open MachineLearning.NMF

/-- **Nonnegative rank gives a rectangle cover.** For a finite Boolean matrix viewed over the
reals, its set of one-entries is the union of a family of rectangles indexed by its nonnegative
rank. The rectangles need not be disjoint. For rank zero the family is empty.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
T. Roughgarden,
[*Communication Complexity (for Algorithm Designers)*](https://arxiv.org/abs/1509.06257v1),
September 2015, §5.3, p. 77, after (5.8), gives the rectangle cover of the support of a slack
matrix from its nonnegative rank. The version for every finite Boolean matrix, including rank
zero, is proved here. -/
theorem exists_rectangle_cover_nonnegRank {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) :
    ∃ R : Fin (nonnegRank (Protocol.commMatrix ℝ f)) → Finset X × Finset Y,
      ∀ x y, f x y = true ↔ ∃ i, x ∈ (R i).1 ∧ y ∈ (R i).2 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let M := Protocol.commMatrix ℝ f
  have hn (x : X) (y : Y) : 0 ≤ M x y := by simp [M, Protocol.commMatrix]; split <;> norm_num
  obtain ⟨A, B, hA, hB, h⟩ := exists_mul_eq_nonnegRank hn
  refine ⟨fun i => (Finset.univ.filter fun x => 0 < A x i,
    Finset.univ.filter fun y => 0 < B i y), fun x y => ?_⟩
  have val : 0 < M x y ↔ f x y = true := by cases hf : f x y <;> simp [M, Protocol.commMatrix, hf]
  rw [← val, ← h, Matrix.mul_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (0 < ∑ i, A x i * B i y) ↔ ∃ i, 0 < A x i ∧ 0 < B i y
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hA x i) (hB i y))]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  rw [mul_pos_iff]
  exact or_iff_left (fun hneg => (hA x i).not_gt hneg.1)

end Cslib.CommunicationComplexity

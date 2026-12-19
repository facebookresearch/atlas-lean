/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic

/-! # Gram–Schmidt along a family of independent frames -/
noncomputable section
open InnerProductSpace Function Set Topology

namespace StableStiefel
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

private lemma formula (v : Fin k → E) (i : Fin k) : gramSchmidt ℝ v i = v i -
    ∑ j ∈ Finset.Iio i, (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖ ^ 2) •
      gramSchmidt ℝ v j := by
  exact eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ v i).symm

/-- **Continuous Gram–Schmidt normalization on independent real frames.**
For a continuous family of ordered linearly independent vectors in a real inner product
space, the normalized Gram–Schmidt vectors form a continuous family.

Source: A. Hatcher notes continuity for finite Euclidean frames in *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). The arbitrary real inner product
space formulation is derived here. -/
public theorem continuous_normalize {A : Type*} [TopologicalSpace A] (v : A → Fin k → E)
    (hv : Continuous v) (ind : ∀ a, LinearIndependent ℝ (v a)) :
    Continuous (fun a ↦ gramSchmidtNormed ℝ (v a)) := by
  have c (i : Fin k) : Continuous (fun a ↦ gramSchmidt ℝ (v a) i) := by
    apply wellFounded_lt.induction i; intro i ih
    simp_rw [formula (v _) i]; apply ((continuous_apply i).comp hv).sub
    apply continuous_finsetSum; intro j hj
    have cj := ih j (Finset.mem_Iio.mp hj)
    exact ((cj.inner ((continuous_apply i).comp hv)).div (cj.norm.pow 2)
      (fun a ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (ind a))))).smul cj
  apply continuous_pi; intro i
  exact ((c i).norm.inv₀ (fun a ↦ norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (ind a)))).smul (c i)

/-- **Normalized Gram–Schmidt commutes with a linear isometric embedding.**
Applying a real linear isometry before normalizing a finite ordered family produces the
isometric images of its normalized vectors. The family need not be independent.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem normalize_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin k → E) :
    gramSchmidtNormed ℝ (e ∘ v) = e ∘ gramSchmidtNormed ℝ v := by
  -- The finite triangular recursion commutes with the isometry term by term.
  have nat (i : Fin k) : gramSchmidt ℝ (e ∘ v) i = e (gramSchmidt ℝ v i) := by
    apply wellFounded_lt.induction i; intro i ih
    rw [formula, formula v, map_sub, map_sum]; congr 1; apply Finset.sum_congr rfl
    intro j hj; rw [ih j (Finset.mem_Iio.mp hj), comp_apply, e.inner_map_map, e.norm_map, map_smul]
  funext i; simp only [gramSchmidtNormed, nat, e.norm_map, comp_apply, map_smul]

public theorem normalize_frame {v : Fin k → E}
    (h : Orthonormal ℝ v) : gramSchmidtNormed ℝ v = v := by
  funext i; simp [gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ h.2, h.1 i]

end StableStiefel
end

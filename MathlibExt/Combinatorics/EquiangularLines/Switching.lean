/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Basic

/-!
# Switching an equiangular family to bounded degree

For $0 < \alpha < 1$ there is $\Delta$ such that every finite family of unit vectors with pairwise
inner products $\pm\alpha$ can be re-signed (each vector replaced by itself or its negative) so
that each vector has inner product $-\alpha$ with at most $\Delta$ others.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Theorem 2.1 and Section 5 (after I. Balla,
F. Dräxler, P. Keevash, and B. Sudakov, *Equiangular lines and spherical codes in Euclidean
space*, Invent. Math. 211 (2018), 179–212, Lemmas 2.7 and 2.8).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

/-- **Switching to bounded degree.** For $0 < \alpha < 1$ there is $\Delta \in \mathbb{N}$ such that
for every family $v_1, \dots, v_N$ of unit vectors in $\mathbb{R}^d$ with
$|\langle v_i, v_j \rangle| = \alpha$ for $i \ne j$, there are signs $s_i \in \{1, -1\}$ such
that in the graph joining $i \ne j$ when $\langle s_i v_i, s_j v_j \rangle = -\alpha$, every vertex
has degree at most $\Delta$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Theorem 2.1. -/
theorem exists_signs_degree_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ Δ : ℕ, ∀ (d N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → (∀ i j, i ≠ j → |inner ℝ (v i) (v j)| = α) →
      ∃ s : Fin N → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, (negGraph (fun j => s j • v j) α).degree i ≤ Δ := by
  sorry

end MathlibExt.Combinatorics.EquiangularLines

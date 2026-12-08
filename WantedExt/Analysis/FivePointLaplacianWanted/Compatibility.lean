/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.FivePointLaplacianWanted

open MathlibExt.Analysis.Numerical.FivePointLaplacian

-- Keep the entire former wanted statement available through the original import path.
open Classical in
example (N : ℕ) (hN : 2 ≤ N) :
    ∃ e : Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N),
      (∀ i, (e i).val =
        (((i.val % (N - 1) : ℕ) : ℤ) + 1,
          ((i.val / (N - 1) : ℕ) : ℤ) + 1)) ∧
      (let A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian N
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
       A.IsSymm ∧ (-A).PosDef ∧
        (∀ i j : Fin ((N - 1) ^ 2),
          i.val / (N - 1) + 1 < j.val / (N - 1) ∨
            j.val / (N - 1) + 1 < i.val / (N - 1) → A i j = 0) ∧
        (∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 5) ∧
        (∀ (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ)
            (u : ↥(closedMesh N) → ℝ),
          let b : ↥(closedMesh N) → ℝ :=
            fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
          IsDiscreteDirichletSolution N f g u ↔
            (∀ p : ↥(boundaryMesh N),
              u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p) ∧
            A.mulVec
              (fun j => u ⟨(e j).val,
                (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) =
              fun i => f (e i) - fivePointLaplacian N b (e i))) :=
  exists_rowMajor_dirichletMatrix N hN

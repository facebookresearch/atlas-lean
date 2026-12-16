/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Certificate

/-!
# Decision witnesses with exactly the requested number of bins

The minimum solver returns no unused bins. A caller of the repository decision problem,
which asks for *exactly* a given count, can instead request the original-index groups
padded out to that count. No item identities are introduced or lost by padding.
-/

public section
namespace Cslib.Algorithms.Lean.OfflinePacking
open Online.BinPacking
open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible)

/-- **Construct the bins required by the exact-count decision formulation.** If
`solve items C = some (k, bs)` and `k ≤ K`, `withBudget items C K` is
`some (bs ++ replicate (K - k) [])`; otherwise it is `none`.

Source: constructive padding of the exact offline optimum here. -/
def withBudget (items : List ℕ) (C K : ℕ) : Option (Bins (Fin items.length)) := do
  let (k,bs) ← solve items C
  if k ≤ K then return bs ++ List.replicate (K-k) [] else none

-- The count includes the appended empty suffix.
/-- **Budgeted reconstruction is equivalent to `BinPackingFeasible` and its returned size lists are
actual witnesses.** `withBudget items C K` is `some` exactly when
`BinPackingFeasible (items, C, K)`, and every returned list has exactly `K` bins and size lists
forming a packing in the sense of `IsPacking`.

Source: `budget_iff` and direct replay of the padded result. -/
theorem withBudget_spec (items : List ℕ) (C K : ℕ) :
    ((withBudget items C K).isSome ↔ BinPackingFeasible (items,C,K)) ∧
      ∀ out, withBudget items C K = some out → out.length = K ∧
        IsPacking items C (sizes items out) := by
  rw [← budget_iff]; unfold withBudget; cases ret : solve items C with
  | none => simp
  | some pair =>
    obtain ⟨k,bs⟩ := pair; obtain ⟨_,ok,len,_,_⟩ := (solve_spec ..).2 _ _ ret
    by_cases le : k ≤ K
    · constructor
      · simp [le]
      · intro out hout; have same : bs ++ List.replicate (K-k) [] = out := by simpa [le] using hout
        subst out; refine ⟨by simp [len,Nat.add_sub_of_le le],?_⟩
        have eq : sizes items (bs ++ List.replicate (K-k) []) =
            sizes items bs ++ List.replicate (K-k) [] := by
          simp [sizes]
        rw [eq]; constructor
        · simpa using ok.1
        · intro b h; rcases List.mem_append.mp h with m|m
          · exact ok.2 b m
          · obtain rfl := (List.mem_replicate.mp m).2; simp
    · simp [le]

-- Compare at the larger capacity against the actual packing returned at the smaller capacity.
/-- **Increasing capacity cannot increase the attained minimum.** If `C ≤ D`,
`solve items C = some (k, bs)` and `solve items D = some (l, ds)`, then `l ≤ k`.

Source: monotonicity consequence of the exact optimum proved here. -/
theorem count_antitone {items : List ℕ} {C D k l bs ds} (cap : C ≤ D)
    (small : solve items C = some (k, bs)) (large : solve items D = some (l, ds)) : l ≤ k := by
  obtain ⟨_,valid,len,_,_⟩ := (solve_spec ..).2 _ _ small
  have bigger : IsPacking items D (sizes items bs) := ⟨valid.1,fun b m => (valid.2 b m).trans cap⟩
  simpa [sizes,len] using ((solve_spec ..).2 _ _ large).2.2.2.1 _ bigger

end Cslib.Algorithms.Lean.OfflinePacking

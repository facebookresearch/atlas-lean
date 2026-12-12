/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Gaps for contiguous copies in pair-disagreement rankings -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConsensusCloneGaps
open Finset

/-- **Disagreement of one copy inserted into an outside order.** The outside candidates
occupy $n$ positions. Placing one copy in gap $j$ puts those at positions $i<j$ before
it. Write $l_i,r_i$ for the ballot weight lost by putting that outsider before or after
the copy, respectively. The cost sums these pairwise disagreements. Copies have the
same comparisons to outsiders and retain a fixed internal order. Internal costs common
to every placement can be omitted; the fixed outside-only cost is added separately.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, describes collective
rankings. The insertion-gap disagreement score is defined here. -/
def gap {n : ℕ} (l r : Fin n → ℝ) (j : Fin (n + 1)) := ∑ i, if i.val < j.val then l i else r i

/-- **Grouping copies and the threshold that stabilizes the outside order.** In a finite
nonempty menu of outside orders write $a_s$ for outside disagreement and $d_s$ for the
least one-copy gap cost. A group of $m$ copies adds at least $md_s$; all copies at a
cheapest gap attain it. A placement in fixed internal order is optimal for that outside
order exactly when every occupied gap is cheapest. Fix $r$ minimizing first $d_s$, then
$a_s$. Its best grouped ranking wins globally exactly for counts at least the largest
positive ratio $(a_r-a_s)/(d_s-d_r)$ among strictly dearer per-copy orders, using zero
if no positive ratio occurs. Strictly above this threshold every winning order has both
$d_s=d_r$ and $a_s=a_r$. Equality may admit a more expensive per-copy order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, concerns social
rankings. The clone-gap cost and exact outside-order threshold are proved here. -/
theorem stabilize {I : Type*} [Fintype I] [Nonempty I] {n : ℕ} (a : I → ℝ)
    (l h : I → Fin n → ℝ) (r : I) :
    let G := fun s => gap (l s) (h s); let d := fun s => univ.inf' univ_nonempty (G s)
    let T := max 0
      (univ.sup' univ_nonempty (fun s => if d r < d s then (a r - a s) / (d s - d r) else 0))
    (∀ s, d r ≤ d s) → (∀ s, d s=d r → a r ≤ a s) → ∀ m : ℕ,
      let v := fun s => a s + (m : ℝ) * d s
      let score := fun s (g : Fin m → Fin (n + 1)) => a s+∑ i, G s (g i)
      (∀ s, (∃ j, score s (fun _ => j)=v s) ∧
        ∀ g, Monotone g → v s ≤ score s g ∧ (score s g=v s ↔ ∀ i, G s (g i)=d s)) ∧
        ((∀ s, v r ≤ v s) ↔ T ≤ m) ∧
          (T < m → ∀ s, v s=v r ↔ d s=d r ∧ a s=a r) := by
  classical
  intro G d T mini tie m v score
  have least s j : d s ≤ G s j := inf'_le (G s) (mem_univ j)
  have total s : (∑ _i : Fin m, d s)=(m : ℝ) * d s := by simp
  have curve s : v r ≤ v s ↔ (if d r < d s then (a r - a s) / (d s - d r) else 0) ≤ m := by
    dsimp [v]; split_ifs with cmp
    · rw [div_le_iff₀ (sub_pos.mpr cmp)]; constructor <;> intro z <;> linarith only [z]
    · have eq := le_antisymm (le_of_not_gt cmp) (mini s); have t := tie s eq
      rw [eq]; simp [t]
  refine ⟨?_, ?_, ?_⟩
  · intro s; obtain ⟨j, _, best⟩ := exists_mem_eq_inf' univ_nonempty (G s)
    refine ⟨⟨j, ?_⟩, ?_⟩
    · change a s + (∑ _i : Fin m, G s j)=a s + (m : ℝ) * d s
      change d s=G s j at best; rw [← best, total]
    · intro g _; have low := sum_le_sum (fun i (_ : i ∈ univ) => least s (g i))
      rw [total] at low; refine ⟨add_le_add_right low _, ?_⟩; constructor
      · intro eq i; by_contra ne
        have strict := sum_lt_sum (fun j (_ : j ∈ univ) => least s (g j))
          ⟨i, mem_univ i, lt_of_le_of_ne (least s (g i)) (Ne.symm ne)⟩
        rw [total] at strict; dsimp [score, v] at eq; linarith only [eq, strict]
      · intro eq; dsimp [score, v]; simp_rw [eq, total]
  · dsimp [T]; rw [max_le_iff, sup'_le_iff]
    simp only [Nat.cast_nonneg, true_and, mem_univ, true_implies]
    exact forall_congr' curve
  · intro high s; by_cases eq : d s=d r
    · dsimp [v]; rw [eq]; simp
    · have big := lt_of_le_of_ne (mini s) (Ne.symm eq)
      have cap : (a r - a s) / (d s - d r) ≤ T := by
        let ratio := fun i => if d r < d i then (a r - a i) / (d i - d r) else 0
        have z := le_sup' ratio (mem_univ s)
        have next : univ.sup' univ_nonempty ratio ≤ T := le_max_right ..
        simpa only [ratio, ite_eq_left big] using z.trans next
      have z := (div_lt_iff₀ (sub_pos.mpr big)).1 (cap.trans_lt high)
      have lt : v r < v s := by dsimp [v]; linarith only [z]
      simp [eq, lt.ne']

end MathlibExt.GameTheory.ConsensusCloneGaps

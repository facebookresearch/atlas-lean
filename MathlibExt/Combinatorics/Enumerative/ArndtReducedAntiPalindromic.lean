/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions

/-!
# Reduced anti-palindromic and Arndt compositions

Read the mirror pairs of a reduced anti-palindromic composition from the outside in. Each
pair becomes an adjacent descending pair, and an unpaired middle part becomes the last part.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Reduced anti-palindromic compositions.** For natural numbers $n$ and $m$, this is the number
of compositions $(\sigma_1, \ldots, \sigma_m)$ of $n$ into $m$ positive parts such that
$\sigma_i > \sigma_{m+1-i}$ for every $i$ with $2i < m + 1$.

A composition $(\sigma_1, \ldots, \sigma_m)$ is anti-palindromic when
$\sigma_i \ne \sigma_{m+1-i}$ for every $i$ with $2i \ne m + 1$. Two anti-palindromic compositions
are equivalent when one arises from the other by swapping the entries $\sigma_i$ and
$\sigma_{m+1-i}$ of some of the pairs; each class contains exactly one composition of the form
above, so this is also the number of classes, the reduced anti-palindromic compositions of $n$
with $m$ parts.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Section 2.1 (reduced anti-palindromic compositions and
the choice of representative after Theorem 7). -/
def reducedAntiPalindromicCompositionCount (n m : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple m n).filter fun c =>
    (∀ i, 0 < c i) ∧ ∀ i j : Fin m, (i : ℕ) + j + 1 = m → i < j → c j < c i).card

end

-- Even adjacent positions read the left half (including the center, if any).
-- Odd adjacent positions read the right half in reverse order.
private def outerIndex {m : ℕ} (i : Fin m) : Fin m :=
  ⟨if (i : ℕ) % 2 = 0 then (i : ℕ) / 2 else m - 1 - (i : ℕ) / 2, by
    have hi := i.isLt
    split <;> omega⟩

private def adjacentIndex {m : ℕ} (j : Fin m) : Fin m :=
  ⟨if (j : ℕ) < (m + 1) / 2 then 2 * (j : ℕ) else 2 * (m - 1 - (j : ℕ)) + 1, by
    have hj := j.isLt
    split <;> omega⟩

private def outerIndexEquiv (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := outerIndex
  invFun := adjacentIndex
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    dsimp only [outerIndex, adjacentIndex]
    split_ifs <;> omega
  right_inv j := by
    have hj := j.isLt
    apply Fin.ext
    dsimp only [outerIndex, adjacentIndex]
    split_ifs <;> omega

-- Among positions in `Fin m`, the consecutive pairs that start at an even index are exactly
-- the strictly ordered mirror pairs after reindexing. In particular the odd center is unpaired.
private theorem outerIndexEquiv_pair {m : ℕ} (i j : Fin m) :
    ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) ↔
      (outerIndexEquiv m i : ℕ) + (outerIndexEquiv m j : ℕ) + 1 = m ∧
        outerIndexEquiv m i < outerIndexEquiv m j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.lt_def]
  dsimp only [outerIndexEquiv, Equiv.coe_fn_mk, outerIndex]
  split_ifs <;> omega

/-- **Arndt compositions and reduced anti-palindromic compositions are equinumerous.** For all
natural numbers $n$ and $m$, the number of reduced anti-palindromic compositions of $n$ with $m$
parts equals the number of Arndt compositions of $n$ with $m$ parts, all positive integers being
allowed as parts.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 7 (`integers-2024-A35-thm-7`). -/
public theorem reducedAntiPalindromicCompositionCount_eq_arndtCompositionCount (n m : ℕ) :
    reducedAntiPalindromicCompositionCount n m = arndtCompositionCount (fun _ => True) n m := by
  let e := outerIndexEquiv m
  unfold reducedAntiPalindromicCompositionCount arndtCompositionCount
  apply Finset.card_nbij' (fun c i ↦ c (e i)) (fun c i ↦ c (e.symm i))
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hc ⊢
    refine ⟨(Equiv.sum_comp e c).trans hc.1, fun i ↦ ⟨hc.2.1 (e i), trivial⟩, ?_⟩
    intro i j hi hj
    obtain ⟨hsum, hlt⟩ := (outerIndexEquiv_pair i j).mp ⟨hi, hj⟩
    exact hc.2.2 (e i) (e j) hsum hlt
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hc ⊢
    refine ⟨(Equiv.sum_comp e.symm c).trans hc.1, fun i ↦ (hc.2.1 (e.symm i)).1, ?_⟩
    intro i j hsum hlt
    have hpair : (e (e.symm i) : ℕ) + (e (e.symm j) : ℕ) + 1 = m ∧
        e (e.symm i) < e (e.symm j) := by
      simpa only [Equiv.apply_symm_apply] using And.intro hsum hlt
    obtain ⟨hi, hj⟩ := (outerIndexEquiv_pair (e.symm i) (e.symm j)).mpr hpair
    exact hc.2.2 (e.symm i) (e.symm j) hi hj
  · intro c _
    funext i
    change c (e (e.symm i)) = c i
    rw [Equiv.apply_symm_apply]
  · intro c _
    funext i
    change c (e.symm (e i)) = c i
    rw [Equiv.symm_apply_apply]

end MetaMathlibExt

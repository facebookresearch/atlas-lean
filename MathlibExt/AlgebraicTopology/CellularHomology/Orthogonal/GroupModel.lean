/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.Orthogonal.WordIndices
public import MathlibExt.Topology.Constructions.OrthogonalReflectionCell

/-!
# The integral orthogonal cell calculation in each matrix dimension

The argument uses a matrix size of $m+1$. For $m$ even all the indices are paired. For
$m$ odd the largest is a singleton. The same cell labels detect the moving last-column chart
when they are evaluated as products of the two-reflection factors.
-/

public noncomputable section

namespace OrthogonalCells

@[expose] def groupShape (m : ℕ) : Shape := if m % 2 = 0 then odd (m/2) else even (m/2)

@[simp] lemma groupShape_paired (k : ℕ) : groupShape (2*k) = odd k := by simp [groupShape]
@[simp] lemma groupShape_single (k : ℕ) : groupShape (2*k+1) = even k := by
  have h : (2*k+1)/2 = k := by omega
  simp [groupShape, h]

lemma admissible (m : ℕ) (c : Cell (groupShape m)) : (labels _ c).Pairwise (· > ·) ∧
    ∀ j ∈ labels _ c, 0 < j ∧ j ≤ m := by
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' m
  · revert c; rw [groupShape_paired]; intro c
    exact ⟨labels_descending k c, fun _ => slots_bound k c⟩
  · revert c; rw [groupShape_single]; rintro ⟨b,c⟩
    have h := labels_descending k c
    have H := fun i (hi : i ∈ labels (pairs k) c) => slots_bound k c hi
    cases b
    · exact ⟨h,fun i hi => ⟨(H i hi).1,by have := (H i hi).2; omega⟩⟩
    · refine ⟨.cons (fun i hi => by have := (H i hi).2; change _ < 2*k+1; omega) h, ?_⟩
      intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨by dsimp [oddIndex]; omega, le_rfl⟩
      · exact ⟨(H i hi).1,by have := (H i hi).2; omega⟩

/-- **Integral homology of the signed special orthogonal cell complex.** For matrices of
size $m+1$ and any degree $n$, the integral homology of the decreasing-word incidence
complex is a direct sum of infinite cyclic groups and groups of order two. The multiplicities
are the counts of degree-$n$ free words and lower ends, respectively. Coordinates numbered
by finite ordinals are equivalent to the word-indexed coordinates.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the integral
cellular calculation. The explicit word counts in each degree are derived here. -/
def groupHomology (m : ℕ) (n : ℤ) : (chains (groupShape m)).homology n ≃+
    (Fin (Fintype.card (Index (groupShape m) n .free)) → ℤ) ×
      (Fin (Fintype.card (Index (groupShape m) n .low)) → ZMod 2) :=
  (homologyEquiv (groupShape m) n).toAddEquiv.trans
    ((LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm).toAddEquiv.prodCongr
      (LinearEquiv.funCongrLeft ℤ (ZMod 2) (Fintype.equivFin _).symm).toAddEquiv)

/-- **The moving last column detects the largest cell label.** Evaluate an admissible
word for $SO(k+2)$ as a product of two-reflection factors. Suppose that among its labels
the chosen normal has nonzero last coordinate exactly at $k+1$. The matrix moves the
last axis if and only if its word contains $k+1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.1, printed pp. 294–295, for recognizing the
highest index by projection to the last column. -/
theorem word_moves (k : ℕ) (c : Cell (groupShape (k + 1)))
    (v : ℕ → {x : Reflection.Vec k // x ≠ 0})
    (hv : ∀ i ∈ labels _ c, (v i).val (Fin.last (k + 1)) ≠ 0 ↔ i = k + 1) :
    Reflection.lastCol k (Reflection.normalWord k v (labels _ c)) ≠ Reflection.pole k ↔
      k+1 ∈ labels _ c := by
  obtain ⟨hs,hb⟩ := admissible (k + 1) c
  constructor
  · intro h; by_contra hn; apply h; apply Reflection.fixed_word
    intro i hi; by_contra h; exact hn (((hv i hi).mp h) ▸ hi)
  · intro hm; generalize he : labels _ c = l at hs hb hv hm ⊢
    cases l with
    | nil => cases hm
    | cons i l =>
      have h₁ := (List.pairwise_cons.mp hs).1
      have h₂ := (hb i List.mem_cons_self).2
      have hi : i = k+1 := (List.mem_cons.mp hm).elim Eq.symm (fun h => by have := h₁ _ h; omega)
      apply (Reflection.highest_factor k v i l ((hv i List.mem_cons_self).mpr hi) ?_).2
      intro j hj; by_contra h; have := (hv j (List.mem_cons_of_mem _ hj)).mp h
      have := h₁ j hj; omega

end OrthogonalCells

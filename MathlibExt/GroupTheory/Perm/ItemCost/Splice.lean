/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Perm.ItemCost.Adjustment
public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Item-cycle partitions under one arbitrary swap

Use all permutation orbits, including fixed items. When the two names belong to
separate orbits, left multiplication by their swap replaces just those two blocks
by their union. The reverse move handles an internal cut; no optimality assumption
is made on either permutation.
-/

@[expose] public section
namespace Equiv.Perm.ItemCost
open _root_.Finset Equiv MetaMathlibExt
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **All items sharing the permutation cycle of one named item**, itself included.

Source: finite class of Mathlib's `Equiv.Perm.SameCycle`. -/
def orbitSet (p : Perm α) (x : α) := univ.filter (p.SameCycle x ·)

/-- **Each orbit occurs just once**, including the singleton of each fixed point.

Source: finite image of the equivalence classes of `SameCycle`. -/
def blocks (p : Perm α) := univ.image (orbitSet p)

/-- **Membership in an orbit is precisely the same-cycle relation.**

Source: finite class definition here. -/
theorem mem_orbit {p : Perm α} {x y} : y ∈ orbitSet p x ↔ p.SameCycle x y := by simp [orbitSet]

/-- **Changing representative inside an orbit leaves the finite block unchanged.**

Source: symmetry and transitivity of `SameCycle`. -/
theorem orbit_eq {p : Perm α} {x y} (h : p.SameCycle x y) : orbitSet p x = orbitSet p y := by
  ext z; rw [mem_orbit,mem_orbit]; exact ⟨h.symm.trans,h.trans⟩

omit [Fintype α] in
private theorem joined [Finite α] {p : Perm α} {x y} (ne : ¬p.SameCycle x y) (u v) :
    (swap x y * p).SameCycle u v ↔ p.SameCycle u v ∨
      (p.SameCycle u x ∧ p.SameCycle y v) ∨ (p.SameCycle u y ∧ p.SameCycle x v) := by
  change SameCycle.setoid (swap x y * p) u v ↔ _
  rw [sameCycle_setoid_swap_mul_of_not_sameCycle ne,sup_sameCycle_setoid_swap_iff]; rfl

/-- **Exact partition update on joining distinct cycles.** The affected blocks are
removed from the original partition and the union is inserted once. Every unaffected
block, not just the number of unaffected blocks, is preserved.

Source: finite-block form of `sameCycle_setoid_swap_mul_of_not_sameCycle` and
`sup_sameCycle_setoid_swap_iff` from `TranspositionCycleCount`. -/
theorem blocks_join {p : Perm α} {x y} (ne : ¬p.SameCycle x y) :
    blocks (swap x y * p) = insert (orbitSet p x ∪ orbitSet p y)
      (((blocks p).erase (orbitSet p x)).erase (orbitSet p y)) := by
  let A := orbitSet p x; let B := orbitSet p y
  have full {u} (hu : p.SameCycle u x ∨ p.SameCycle u y) : orbitSet (swap x y * p) u = A ∪ B := by
    ext v; rw [mem_orbit,joined ne,mem_union,mem_orbit,mem_orbit]; rcases hu with h|h
    · constructor
      · rintro (v|⟨_,v⟩|⟨_,v⟩)
        · exact .inl (h.symm.trans v)
        · exact .inr v
        · exact .inl v
      · rintro (v|v)
        · exact .inl (h.trans v)
        · exact .inr (.inl ⟨h,v⟩)
    · constructor
      · rintro (v|⟨_,v⟩|⟨_,v⟩)
        · exact .inr (h.symm.trans v)
        · exact .inr v
        · exact .inl v
      · rintro (v|v)
        · exact .inr (.inr ⟨h,v⟩)
        · exact .inl (h.trans v)
  have same {u} (hx : ¬p.SameCycle u x) (hy : ¬p.SameCycle u y) :
      orbitSet (swap x y * p) u = orbitSet p u := by
    ext v; rw [mem_orbit,joined ne,mem_orbit]; simp [hx,hy]
  have diff {u v} (h : ¬p.SameCycle u v) : orbitSet p u ≠ orbitSet p v := by
    intro eq; have m := mem_orbit.mpr (SameCycle.refl p v); rw [← eq] at m; exact h (mem_orbit.mp m)
  ext C; simp only [blocks,mem_image,mem_univ,true_and,mem_insert,mem_erase]
  constructor
  · rintro ⟨u,rfl⟩; by_cases hx : p.SameCycle u x
    · exact .inl (full (.inl hx))
    by_cases hy : p.SameCycle u y
    · exact .inl (full (.inr hy))
    rw [same hx hy]; exact .inr ⟨diff hy,diff hx,u,rfl⟩
  · rintro (rfl|⟨hy,hx,u,rfl⟩)
    · exact ⟨x,full (.inl (SameCycle.refl p x))⟩
    · exact ⟨u,same (fun h => hx (orbit_eq h)) (fun h => hy (orbit_eq h))⟩

/-- **Weighted cycle potential on a permutation.** It sums the internal-or-borrowed
formula over its actual disjoint orbits, counting each fixed point with value zero.

Source: additive item-swap potential proved here. -/
def potential (w : α → ℕ) (g : ℕ) (p : Perm α) := ∑ C ∈ blocks p, block w g C

/-- **Identity has potential zero for every nonnegative price vector.**

Source: singleton blocks and the zero fixed-point bill. -/
theorem potential_one (w : α → ℕ) (g) : potential w g 1 = 0 := by
  apply sum_eq_zero; intro C m; obtain ⟨x,_,rfl⟩ := mem_image.mp m
  have h : orbitSet (1 : Perm α) x = {x} := by ext; simp [mem_orbit,eq_comm]
  rw [h,block_singleton]

private theorem join_delta {w : α → ℕ} {g : ℕ} (lower : ∀ x, g ≤ w x) {p : Perm α} {x y}
    (ne : ¬p.SameCycle x y) : let d := potential w g (swap x y * p) - potential w g p;
    -((w x : ℤ)+w y) ≤ d ∧ d ≤ (w x : ℤ)+w y := by
  let A := orbitSet p x; let B := orbitSet p y; let F := blocks p
  have hx : x ∈ A := mem_orbit.mpr (SameCycle.refl ..)
  have hy : y ∈ B := mem_orbit.mpr (SameCycle.refl ..)
  have dis : _root_.Disjoint A B := disjoint_left.mpr fun _ ma mb =>
    ne ((mem_orbit.mp ma).trans (mem_orbit.mp mb).symm)
  have ab : A ≠ B := fun eq => disjoint_left.mp dis hx (eq ▸ hx)
  have aF : A ∈ F := mem_image_of_mem _ (mem_univ _)
  have bF : B ∈ F.erase A := mem_erase.mpr ⟨ab.symm,mem_image_of_mem _ (mem_univ _)⟩
  have fresh : A ∪ B ∉ (F.erase A).erase B := by
    intro m; obtain ⟨u,_,h⟩ := mem_image.mp (mem_of_mem_erase (mem_of_mem_erase m))
    have xu : x ∈ orbitSet p u := h ▸ mem_union_left _ hx
    have yu : y ∈ orbitSet p u := h ▸ mem_union_right _ hy
    exact ne ((mem_orbit.mp xu).symm.trans (mem_orbit.mp yu))
  have oldA := add_sum_erase F (block w g) aF
  have oldB := add_sum_erase (F.erase A) (block w g) bF
  have bounds := block_splice lower dis hx hy
  unfold potential; rw [blocks_join ne]
  change _ ≤ (∑ C ∈ insert (A ∪ B) ((F.erase A).erase B), _) - _ ∧ _
  rw [sum_insert fresh]; dsimp only at bounds
  have total : (∑ C ∈ blocks p, block w g C) = ∑ C ∈ F, block w g C := rfl
  rw [total]; omega

/-- **One arbitrary swap can lower the potential by at most its item charge.** This
also covers swaps joining different target cycles, repeated swaps, and swapping an item
with itself. The cyclewise strategy is thus compared with unrestricted competitors.

Source: two-sided splice estimate proved here using the existing same-cycle swap law. -/
theorem potential_step (w : α → ℕ) (g : ℕ) (lower : ∀ x, g ≤ w x) (p : Perm α) (x y : α) :
    potential w g p ≤ (w x : ℤ)+w y + potential w g (swap x y * p) := by
  by_cases eq : x = y
  · subst y; simp [swap_self,← Perm.one_def]
  by_cases h : p.SameCycle x y
  · have ne : ¬(swap x y * p).SameCycle x y := fun sc => ((sameCycle_swap_mul_iff eq).mp sc) h
    have bound := (join_delta lower ne).2; rw [swap_mul_self_mul] at bound; omega
  · have bound := (join_delta lower h).1; omega

end Equiv.Perm.ItemCost

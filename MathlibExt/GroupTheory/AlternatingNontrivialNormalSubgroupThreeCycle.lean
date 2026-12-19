/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Nontrivial normal subgroups of `A_n` contain a 3-cycle

For `n ≥ 5`, a nontrivial normal subgroup of the alternating group of `Fin n` is the whole group by
Mathlib's `alternatingGroup.normal_subgroup_eq_bot_or_eq_top`, and the 3-cycle `(0 1 2)` lies in
the alternating group.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Lemma 4.36.
-/

namespace MetaMathlibExt

open Equiv

@[expose] public section

/-- **A nontrivial normal subgroup of the alternating group of degree at least five contains a
3-cycle.** Let $n \ge 5$ and let $N$ be a normal subgroup of the alternating group $A_n$ of
$\{1, \dots, n\}$ with $N \ne \{1\}$. Then $N$ contains a 3-cycle.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 4, Lemma 4.36, pp. 69–70. -/
public theorem exists_isThreeCycle_mem_of_normal_ne_bot (n : ℕ) (hn : 5 ≤ n)
    (N : Subgroup (alternatingGroup (Fin n))) [N.Normal] (hN : N ≠ ⊥) :
    ∃ g ∈ N, (g : Perm (Fin n)).IsThreeCycle := by
  have htop : N = ⊤ := (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin n)
    (by simpa using hn) (N := N)).resolve_left hN
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have h3 : (swap a b * swap a c).IsThreeCycle := Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  refine ⟨⟨swap a b * swap a c, h3.mem_alternatingGroup⟩, ?_, h3⟩
  rw [htop]
  exact Subgroup.mem_top _

end

end MetaMathlibExt

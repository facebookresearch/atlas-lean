/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Normal subgroups of `A_n` containing a 3-cycle

For `n ≥ 5`, a normal subgroup of the alternating group of `Fin n` that contains a 3-cycle is
nontrivial, hence the whole group by Mathlib's `alternatingGroup.normal_subgroup_eq_bot_or_eq_top`;
in particular it contains every 3-cycle, since 3-cycles are even.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Lemma 4.35.
-/

namespace MetaMathlibExt

open Equiv

@[expose] public section

/-- **A normal subgroup of the alternating group of degree at least five that contains a 3-cycle
is the whole group.** Let $n \ge 5$ and let $N$ be a normal subgroup of the alternating group
$A_n$ of $\{1, \dots, n\}$. If $N$ contains a 3-cycle, then $N$ contains every 3-cycle of
$\{1, \dots, n\}$, and $N = A_n$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 4, Lemma 4.35, p. 69. -/
public theorem alternatingGroup_normal_eq_top_of_isThreeCycle_mem (n : ℕ) (hn : 5 ≤ n)
    (N : Subgroup (alternatingGroup (Fin n))) [N.Normal] (g : alternatingGroup (Fin n))
    (hg : (g : Perm (Fin n)).IsThreeCycle) (hgN : g ∈ N) :
    (∀ h : alternatingGroup (Fin n), (h : Perm (Fin n)).IsThreeCycle → h ∈ N) ∧ N = ⊤ := by
  have hN : N = ⊤ := by
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin n)
      (by simpa using hn) (N := N) with h | h
    · exfalso
      rw [h, Subgroup.mem_bot] at hgN
      have h1 : (g : Perm (Fin n)) = 1 := by rw [hgN]; rfl
      exact hg.ne_one h1
    · exact h
  refine ⟨fun h _ => ?_, hN⟩
  rw [hN]
  exact Subgroup.mem_top h

end

end MetaMathlibExt

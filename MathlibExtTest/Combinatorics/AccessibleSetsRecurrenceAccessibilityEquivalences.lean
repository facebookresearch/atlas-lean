/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences

/-!
# Tests for recurrence and accessibility equivalences

Positive even gaps have monochromatic returns, while parity obstructs odd gaps. The three
recurrence and coloring equivalences transfer these positive and negative examples.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
Theorem 13.
-/

namespace MathlibExtTest.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences

open MetaMathlibExt

private theorem even_chromatic : IsChromaticallyIntersective {n : ℕ | 0 < n ∧ 2 ∣ n} := by
  refine ⟨fun _ hn => hn.1, fun r hr c => ?_⟩
  let q (i : Fin (r + 1)) : ℕ+ := ⟨2 * (i.val + 1), by omega⟩
  have hnot : ¬ Function.Injective (fun i => c (q i)) :=
    Fintype.not_injective_of_card_lt (fun i => c (q i)) (by simp)
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hnot
  rcases lt_or_gt_of_ne hne with hij | hij
  · refine ⟨q j, q i, he.symm, 2 * (j.val - i.val), ⟨by omega, ⟨j.val - i.val, rfl⟩⟩, ?_⟩
    dsimp [q]
    omega
  · refine ⟨q i, q j, he, 2 * (i.val - j.val), ⟨by omega, ⟨i.val - j.val, rfl⟩⟩, ?_⟩
    dsimp [q]
    omega

example : IsAccessible {n : ℕ | 0 < n ∧ 2 ∣ n} := by
  exact (recurrence_accessibility_equivalences {n : ℕ | 0 < n ∧ 2 ∣ n}
    (fun _ hn => hn.1)).2.2.mpr even_chromatic

example : IsTopologicalRecurrence {n : ℕ | 0 < n ∧ 2 ∣ n} := by
  have h := recurrence_accessibility_equivalences {n : ℕ | 0 < n ∧ 2 ∣ n}
    (fun _ hn => hn.1)
  exact h.1.mpr (h.2.1.mpr (h.2.2.mpr even_chromatic))

example (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    (hT : IsMinimalSystem T) (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ s : Fin 3 → ℤ, IsDDiffSequence {n : ℕ | 0 < n ∧ 2 ∣ n} s ∧
      (U ∩ ⋂ i : Fin 3, iteratePreimage T (s i) U).Nonempty := by
  have h := recurrence_accessibility_equivalences {n : ℕ | 0 < n ∧ 2 ∣ n}
    (fun _ hn => hn.1)
  exact h.2.1.mpr (h.2.2.mpr even_chromatic) X T hT U ho hne 3 (by decide)

private theorem odd_not_chromatic : ¬ IsChromaticallyIntersective {n : ℕ | n % 2 = 1} := by
  intro h
  let c (a : ℕ+) : Fin 2 := ⟨(a : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨a, b, hc, d, hd, hgap⟩ := h.2 2 (by decide) c
  have hmod : (a : ℕ) % 2 = (b : ℕ) % 2 := congrArg Fin.val hc
  change (a : ℤ) - (b : ℤ) = d at hgap
  have hab : (a : ℕ) = (b : ℕ) + d := by omega
  change d % 2 = 1 at hd
  omega

example : ¬ IsAccessible {n : ℕ | n % 2 = 1} := by
  intro h
  have hpos : {n : ℕ | n % 2 = 1} ⊆ Set.Ioi 0 := by
    intro n hn
    change n % 2 = 1 at hn
    change 0 < n
    omega
  exact odd_not_chromatic ((recurrence_accessibility_equivalences _ hpos).2.2.mp h)

example : ¬ IsTopologicalRecurrence {n : ℕ | n % 2 = 1} := by
  intro hrec
  have h := recurrence_accessibility_equivalences {n : ℕ | n % 2 = 1}
    (by intro n hn; change n % 2 = 1 at hn; change 0 < n; omega)
  exact odd_not_chromatic (h.2.2.mp (h.2.1.mp (h.1.mp hrec)))

end MathlibExtTest.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import Mathlib.Data.Fintype.Pigeonhole
import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrime
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrimePowerLowerBound
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-!
# Modular Schur numbers modulo 5

For positive `k` and `l`, the modular Schur number modulo 5 vanishes when `l ≡ 1 [MOD 5]`.
Otherwise it is 1 for one color, 4 for at least four colors, and either 4 (if `l = 2`) or `k`
(if `l ≠ 2`) for two or three colors. At arity two, explicit partitions attain length four.
At arity three, no two of the first four integers can share a color.

## References

* Jourdan D’orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho,
  *Modular Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, pp. 1–19,
  §6, Theorem 9 (pp. 13–14). The proof uses equation (1), Theorem 5 and Corollaries 2, 5, 6 and 8.
  https://math.colgate.edu/~integers/z62/z62.pdf
* Jonathan Chappelon, María Pastora Revuelta Marchena, and María Isabel Sanz Domínguez,
  *Modular Schur numbers*, Electronic Journal of Combinatorics 20(2) (2013), #P61,
  pp. 1–26, §1.1, equation (2) (the upper bound by the modulus minus one).
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p61
-/

namespace MetaMathlibExt

-- A length-five interval contains 5, which is congruent to the sum 5 + 5.
private theorem arityTwo_le_four {k : ℕ} (hk : 0 < k) : modularSchurNumber 5 k 2 ≤ 4 := by
  have h : ¬ 5 ≤ modularSchurNumber 5 k 2 := by
    intro hle
    obtain ⟨c, hc⟩ := (hasSumFreePartitionMod_iff_exists_fin_coloring hk).mp
      ((le_modularSchurNumber_iff (by decide) hk).mp hle)
    exact hc (fun _ => 4) 4 (fun _ => rfl) (by decide)
  omega

-- If each pair of distinct vertices has a forbidden triple, the coloring must be injective.
private theorem card_le_of_arityThree {k n : ℕ} (hk : 0 < k)
    (hpairs : ∀ a b : Fin n, a < b → ∃ (x : Fin 3 → Fin n) (y : Fin n),
      (∀ i, x i = a ∨ x i = b) ∧ (y = a ∨ y = b) ∧
        ((∑ i, ((x i).val + 1)) ≡ y.val + 1 [MOD 5]))
    (h : HasSumFreePartitionMod 5 k 3 n) : n ≤ k := by
  obtain ⟨c, hc⟩ := (hasSumFreePartitionMod_iff_exists_fin_coloring hk).mp h
  have hne (a b : Fin n) (hab : a < b) (he : c a = c b) : False := by
    obtain ⟨x, y, hx, hy, hsum⟩ := hpairs a b hab
    apply hc x y ?_ hsum
    intro i
    rcases hx i with hi | hi <;> rcases hy with hy' | hy' <;>
      rw [hi, hy'] <;> first | exact he | exact he.symm
  have hinj : Function.Injective c := by
    intro a b he
    rcases lt_trichotomy a b with hab | heq | hba
    · exact (hne a b hab he).elim
    · exact heq
    · exact (hne b a hba he.symm).elim
  simpa using Fintype.card_le_of_injective c hinj

/-- **Modular Schur numbers modulo 5.** Let $k$ and $l$ be positive integers and let $S_5(k, l)$
be the generalized Schur number modulo $5$. If $l \equiv 1 \pmod 5$, then $S_5(k, l) = 0$.
Otherwise $S_5(1, l) = 1$; if $k \in \{2, 3\}$ and $l \ne 2$, then $S_5(k, l) = k$; and if
$k \in \{2, 3\}$ and $l = 2$, or if $k \ge 4$, then $S_5(k, l) = 4$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 9
(`integers-2025-A62-thm-9`). -/
public theorem modularSchurNumber_five (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (l ≡ 1 [MOD 5] → modularSchurNumber 5 k l = 0) ∧
      (¬ l ≡ 1 [MOD 5] →
        (k = 1 → modularSchurNumber 5 k l = 1) ∧
        (((k = 2 ∨ k = 3) ∧ l ≠ 2) → modularSchurNumber 5 k l = k) ∧
        ((((k = 2 ∨ k = 3) ∧ l = 2) ∨ 4 ≤ k) → modularSchurNumber 5 k l = 4)) := by
  refine ⟨(modularSchurNumber_eq_zero_iff 5 k l (by decide) hk hl).mpr, ?_⟩
  intro hlmod
  have hlne : l ≠ 1 := by
    rintro rfl
    exact hlmod (Nat.ModEq.refl 1)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact (modularSchurNumber_one_eq_one_iff l 5 (by omega) (by decide) hlmod).mpr (by omega)
  · rintro ⟨hk23, hl₂⟩
    by_cases hl₃ : l = 3
    · subst l
      have hlower : k ≤ modularSchurNumber 5 k 3 := by
        simpa only [pow_one] using
          le_modularSchurNumber_prime_pow 5 1 k 3 Nat.prime_five (by decide) hl hlmod
            (by omega) (by omega)
      apply Nat.le_antisymm _ hlower
      by_contra! h
      have hpart := (le_modularSchurNumber_iff (by decide : 0 < (5 : ℕ)) hk).mp
        (Nat.succ_le_of_lt h)
      rcases hk23 with rfl | rfl
      · exact (by decide : ¬ 3 ≤ 2) (card_le_of_arityThree hk (by decide) hpart)
      · exact (by decide : ¬ 4 ≤ 3) (card_le_of_arityThree hk (by decide) hpart)
    · exact (modularSchurNumber_prime 5 l Nat.prime_five hl (by omega) hlmod).1 k
        (by omega) (by omega)
  · rintro (⟨hk23, rfl⟩ | hk₄)
    · apply Nat.le_antisymm (arityTwo_le_four hk)
      apply (le_modularSchurNumber_iff (by decide) hk).mpr
      apply (hasSumFreePartitionMod_iff_exists_fin_coloring hk).mpr
      rcases hk23 with rfl | rfl
      · exact ⟨![0, 1, 1, 0], by decide⟩
      · exact ⟨![0, 1, 2, 0], by decide⟩
    · simpa only [pow_one] using
        modularSchurNumber_prime_pow_eq 5 1 k l Nat.prime_five (by decide) hl hlmod hk₄

end MetaMathlibExt

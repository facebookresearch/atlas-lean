/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ImpartialPebblingGame
import MathlibExt.GameTheory.PebblingCompleteThree
import Mathlib.Tactic.FinCases

/-!
# Triangle pebbling with an empty pile

At the odd totals of Lemma 11, moving from the largest pile to the empty pile leaves
only the original donor able to move. Either of its replies gives an N-position by Lemma 9.

## References

* Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong,
  [*Generalized Impartial Two-player Pebbling Games on $K_3$ and $C_4$*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf),
  Journal of Integer Sequences 27 (2024), Article 24.5.8, Lemma 11, p. 6.
-/

namespace MetaMathlibExt

open SpragueGrundy

-- In the original labels, a move from the first vertex has two possible destinations.
private theorem steps_from_first (k x y z : ℕ) (σ : Equiv.Perm (Fin 3)) :
    pebblingStep k (![x, y, z] ∘ σ) (σ.symm 0) (σ.symm 1) = ![x - (k + 1), y + k, z] ∘ σ ∧
    pebblingStep k (![x, y, z] ∘ σ) (σ.symm 0) (σ.symm 2) = ![x - (k + 1), y, z + k] ∘ σ := by
  constructor <;> funext i <;> obtain ⟨v, rfl⟩ := σ.symm.surjective i <;>
    fin_cases v <;> simp [pebblingStep, σ.symm.injective.eq_iff]

-- If the other piles are too small to donate, these are all the legal replies.
private theorem reply_cases (k x y z : ℕ) (hy : y ≤ k) (hz : z ≤ k) (σ : Equiv.Perm (Fin 3))
    (c : Fin 3 → ℕ) (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k (![x, y, z] ∘ σ)) :
    c = ![x - (k + 1), y + k, z] ∘ σ ∨ c = ![x - (k + 1), y, z + k] ∘ σ := by
  obtain ⟨i, j, hadj, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  obtain ⟨u, rfl⟩ := σ.symm.surjective i
  obtain ⟨v, rfl⟩ := σ.symm.surjective j
  have hdonor : k + 1 ≤ ![x, y, z] u := by simpa using hi
  have hu : u = 0 := by fin_cases u <;> simp_all <;> omega
  subst u
  fin_cases v
  · exact (hadj.ne rfl).elim
  · exact Or.inl (steps_from_first k x y z σ).1
  · exact Or.inr (steps_from_first k x y z σ).2

-- Apply the bounded-pile criterion without sorting the piles or changing their labels.
private theorem isN_of_reply_bounds (k ℓ x y z : ℕ) (hℓ₁ : 1 ≤ ℓ) (hℓ : ℓ + 1 ≤ k)
    (hsum : x + y + z = 6 * k - 2 * (ℓ + 1) + 1) (hx : x ≤ 4 * k - ℓ)
    (hy : y ≤ 2 * k) (hz : z ≤ 2 * k) (hsmall : y ≤ k ∨ z ≤ k) (σ : Equiv.Perm (Fin 3)) :
    ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![x, y, z] ∘ σ) := by
  apply pebbling_completeThree_isN_of_le k (ℓ + 1) (by omega) (by omega) (by omega)
  · rw [show (∑ i, (![x, y, z] ∘ σ) i) = ∑ i, ![x, y, z] i from Equiv.sum_comp σ _]
    simpa [Fin.sum_univ_three, Nat.add_assoc] using hsum
  · intro i
    obtain ⟨v, rfl⟩ := σ.symm.surjective i
    fin_cases v <;> simp <;> omega
  · rcases hsmall with h | h
    · exact ⟨σ.symm 1, by simpa using (show y ≤ 2 * k - (ℓ + 1) by omega)⟩
    · exact ⟨σ.symm 2, by simpa using (show z ≤ 2 * k - (ℓ + 1) by omega)⟩

/-- **Pebbling on the triangle: N-positions with an empty vertex.** Let $k$ be a natural number
and consider the $(k+1:k)$-pebbling game on the complete graph $K_3$, where a move removes $k+1$
pebbles from one vertex and adds $k$ pebbles to another. Let $\ell$ be an integer with
$1 \le \ell \le k - 1$, and let $a_1, a_2$ be natural numbers with $a_1 + a_2 = 6k - 2\ell + 1$
and $a_2 \le k$. Every position whose three piles are $a_1$, $a_2$ and $0$ in some order is an
N-position, that is, not a P-position.

The paper's ordering $a_1 \ge a_2$ follows from these hypotheses.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Lemma 11. -/
public theorem pebbling_completeThree_isN_of_zero (k ℓ a₁ a₂ : ℕ) (hℓ₁ : 1 ≤ ℓ)
    (hℓ : ℓ + 1 ≤ k) (hsum : a₁ + a₂ = 6 * k - 2 * ℓ + 1) (ha₂ : a₂ ≤ k)
    (σ : Equiv.Perm (Fin 3)) :
    ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![a₁, a₂, 0] ∘ σ) := by
  -- Fill the empty pile, leaving the other small pile alone.
  let x := a₁ - (k + 1)
  let b := ![x, a₂, k] ∘ σ
  have hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k (![a₁, a₂, 0] ∘ σ) := by
    refine (mem_pebblingMoves _ _ _ _).2 ⟨σ.symm 0, σ.symm 2, σ.symm.injective.ne (by decide),
      ?_, ?_⟩
    · simpa using (show k + 1 ≤ a₁ by omega)
    · simpa [b, x] using (steps_from_first k a₁ a₂ 0 σ).2
  intro hP
  apply (isP_iff _ _).1 hP b hb
  refine (isP_iff _ _).2 fun c hc => ?_
  -- In each reply the small pile that did not receive the transfer still has at most k.
  rcases reply_cases k x a₂ k ha₂ le_rfl σ c hc with rfl | rfl <;>
    apply isN_of_reply_bounds k ℓ _ _ _ hℓ₁ hℓ <;> omega

end MetaMathlibExt

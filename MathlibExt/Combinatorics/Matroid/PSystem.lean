/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.CompleteLattice.Finset

/-!
# p-systems

On a finite ground set, a p-system is an independence family whose inclusion-maximal members
within any one subset of the ground set have sizes within a factor of `p` of each other.

## References

- Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, SIAM Journal on
  Computing 40(6) (2011), pp. 1740–1766, Appendix B, p. 1762.
- T. A. Jenkyns, *The Efficacy of the “Greedy” Algorithm*, Proceedings of the 7th Southeastern
  Conference on Combinatorics, Graph Theory and Computing (1976), pp. 341–350, cited as [25]
  by Calinescu et al.
-/

public section

namespace Finset

variable {α : Type*}

/-- **p-system on a finite ground set.** For a finite set $E$, a family $\mathcal I$ of finite
sets, and a natural number $p$, this means that $\mathcal I$ contains $\emptyset$, is closed
under taking subsets, and has every member contained in $E$. Moreover, for every $Y \subseteq E$
and every ordered pair of inclusion-maximal members $A,B$ of $\mathcal I$ contained in $Y$,
$|A| \le p |B|$. The bound uses multiplication, not division, so it applies unchanged when $Y$
is empty or $|B|=0$; the parameter $p=0$ is allowed.

See Calinescu, Chekuri, Pál, and Vondrák, *Maximizing a Monotone Submodular Function Subject to a
Matroid Constraint*, Appendix B, p. 1762. -/
def IsPSystem (E : Finset α) (𝓘 : Set (Finset α)) (p : ℕ) : Prop :=
  ∅ ∈ 𝓘 ∧ IsLowerSet 𝓘 ∧ 𝓘 ⊆ Set.Iic E ∧
    ∀ (Y : Finset α), Y ⊆ E → ∀ A B : Finset α,
      Maximal (fun I => I ∈ 𝓘 ∧ I ⊆ Y) A → Maximal (fun I => I ∈ 𝓘 ∧ I ⊆ Y) B →
      A.card ≤ p * B.card

/-- **p-system criterion using single-element extensions.** On a type with decidable equality,
a family $\mathcal I$ is a $p$-system on the finite ground set $E$, for $p \in \mathbb N$,
if and only if it contains the empty set, is closed under subsets, consists of subsets of $E$,
and satisfies the following test for every $Y\subseteq E$: if $A$ and $B$ are members contained
in $Y$ and neither can be extended to another member by adding an element from $Y$ outside it,
then $|A| \le p |B|$. -/
theorem isPSystem_iff_forall_insert [DecidableEq α] (E : Finset α) (𝓘 : Set (Finset α))
    (p : ℕ) : E.IsPSystem 𝓘 p ↔
    ∅ ∈ 𝓘 ∧ IsLowerSet 𝓘 ∧ 𝓘 ⊆ Set.Iic E ∧
      ∀ (Y : Finset α), Y ⊆ E → ∀ A B : Finset α,
        (A ∈ 𝓘 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘) →
        (B ∈ 𝓘 ∧ B ⊆ Y ∧ ∀ e ∈ Y \ B, insert e B ∉ 𝓘) → A.card ≤ p * B.card := by
  unfold IsPSystem
  refine and_congr_right fun _ => and_congr_right fun hdown => and_congr_right fun _ => ?_
  have hmax (Y A : Finset α) : Maximal (fun I => I ∈ 𝓘 ∧ I ⊆ Y) A ↔
      A ∈ 𝓘 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘 := by
    rw [maximal_iff_forall_insert (P := fun I => I ∈ 𝓘 ∧ I ⊆ Y)
      (fun _ _ h hST => ⟨hdown hST h.1, hST.trans h.2⟩)]
    constructor
    · rintro ⟨⟨hA, hAY⟩, h⟩
      refine ⟨hA, hAY, fun e he hins => ?_⟩
      obtain ⟨heY, heA⟩ := mem_sdiff.mp he
      exact h e heA ⟨hins, insert_subset heY hAY⟩
    · rintro ⟨hA, hAY, h⟩
      exact ⟨⟨hA, hAY⟩, fun e heA hins =>
        h e (mem_sdiff.mpr ⟨hins.2 (mem_insert_self _ _), heA⟩) hins.1⟩
  simp only [hmax]

end Finset

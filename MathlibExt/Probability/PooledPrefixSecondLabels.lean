/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two deadlines for exact finite random labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, changing the random-choice model, p. 41. Vadhan asks about simulating finite
random choices. The two-deadline fairness distinction, sharp counts and attaining tapes are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.PooledPrefixSecondLabels
open Finset

/-- **Pooled capacity for a fair second label.** Given $r$ successful prefixes for
one first label and $K$ equally likely completions per prefix, assign distinct tapes to
$n$ second labels with exactly $u$ copies apiece. Remaining tapes abstain. The construction
need not balance the second label separately inside each first-stage prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, changing the random-choice model, p. 41. Vadhan asks about exact finite
choices in a random computation model. The pooled deadline capacity is defined here. -/
def pooled (r K n u : ℕ) := Nonempty ((Fin n × Fin u) ↪ (Fin r × Fin K))

/-- **Pooling prefix residues can strictly improve exact second-label yield.**
With $M$ equally likely prefixes and $m>0$ first labels, the largest fair prefix count per
first label is the integer quotient $r=M/m$. Suppose each prefix has $K$ equally likely
completions and there are $n>0$ second labels. Conditional only on the emitted first label,
the greatest count per second label is the rounded-down quotient of $rK$ by $n$. Conditional
on each full successful prefix separately, the greatest count is $r$ times the rounded-down
quotient of $K$ by $n$. Their difference comes exactly from pooling the remainders.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, changing the random-choice model, p. 41. Vadhan considers the simulation of
finite uniform choices. Both deadline capacities and the residue gain are proved here. -/
theorem capacities (M m K n : ℕ) (first : 0 < m) (second : 0 < n) :
    let r := M/m; let localFit := fun u ↦ ∃ c : Fin r → ℕ,(∑ i,c i)=u ∧
      ∀ i,Nonempty ((Fin n × Fin (c i)) ↪ Fin K)
    (∀ a,Nonempty ((Fin m × Fin a) ↪ Fin M) ↔ a ≤ r) ∧
      (∀ u,pooled r K n u ↔ u ≤ r*K/n) ∧
      (localFit (r*(K/n)) ∧ ∀ u,localFit u → u ≤ r*(K/n)) ∧
      r*K/n=r*(K/n)+r*(K%n)/n ∧ (pooled 2 2 3 1 ∧ ¬Nonempty ((Fin 3 × Fin 1) ↪ Fin 2)) := by
  classical
  intro r localFit
  have pack {X Y : Type} [Fintype X] [Fintype Y] :
      Nonempty (X ↪ Y) ↔ Fintype.card X ≤ Fintype.card Y :=
    ⟨fun ⟨e⟩ ↦ Fintype.card_le_of_embedding e,Function.Embedding.nonempty_of_card_le⟩
  have one a : Nonempty ((Fin m × Fin a) ↪ Fin M) ↔ a ≤ r := by
    dsimp only [r]; rw [pack,Nat.le_div_iff_mul_le first]; simp [Nat.mul_comm]
  have two (a b c d : ℕ) : pooled a b c d ↔ c*d ≤ a*b := by simp [pooled,pack]
  have loc (a : ℕ) : Nonempty ((Fin n × Fin a) ↪ Fin K) ↔ a ≤ K/n := by
    rw [pack,Nat.le_div_iff_mul_le second]; simp [Nat.mul_comm]
  refine ⟨one,?_,⟨?_,?_⟩,?_,?_⟩
  · intro a; rw [two,Nat.le_div_iff_mul_le second,Nat.mul_comm n]
  · refine ⟨fun _ ↦ K/n,by simp,fun _ ↦ (loc _).mpr le_rfl⟩
  · rintro u ⟨c,eq,bound⟩; rw [← eq]
    calc (∑ i,c i) ≤ ∑ _ : Fin r,K/n := sum_le_sum (fun i _ ↦ (loc _).mp (bound i))
         _ = _ := by simp
  · calc r*K/n = (n*(r*(K/n))+r*(K%n))/n := by
           congr 1; calc r*K = r*(n*(K/n)+K%n) := congrArg (r*·) (Nat.div_add_mod K n).symm
                         _ = _ := by ring
         _ = _ := Nat.mul_add_div second _ _
  · rw [two,pack]; norm_num

end MathlibExt.Probability.PooledPrefixSecondLabels

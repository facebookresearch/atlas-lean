/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Merging uniform subset reservoirs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples uniform oracle inputs
independently. The two-stage without-replacement merge and the uniqueness of its split
probabilities are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MergedReservoirSplitLaw
open Finset

/-- **Probability of a prescribed subset after reservoir subsampling.** Keep a
uniform $r$-subset of a finite shard, then retain a uniform subset of the desired size
from that reservoir. The numerator counts reservoirs containing the prescribed answer.
The probabilistic interpretation requires the requested size to fit and $r$ not to
exceed the shard size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples oracle inputs
uniformly and independently. The two-stage without-replacement experiment here is different. -/
noncomputable def atom {A : Type*} [DecidableEq A] (shard target : Finset A) (r : ℕ) :=
  ((shard.powersetCard r).filter (target ⊆ ·)).card /
    (((shard.card.choose r : ℕ):ℝ)*r.choose target.card)

private theorem atomLaw {X : Type*} [DecidableEq X] (F U : Finset X) (m : ℕ)
    (sub : U ⊆ F) (lo : U.card ≤ m) (hi : m ≤ F.card) : atom F U m=1/F.card.choose U.card := by
  dsimp [atom]; rw [card_filter_powersetCard_subset U F m sub lo]
  have id := Nat.choose_mul (n := F.card) lo
  have a : (0:ℝ)<F.card.choose m := by exact_mod_cast Nat.choose_pos hi
  have c : (0:ℝ)<m.choose U.card := by exact_mod_cast Nat.choose_pos lo
  have d : (0:ℝ)<F.card.choose U.card := by exact_mod_cast Nat.choose_pos (lo.trans hi)
  apply (div_eq_div_iff (mul_pos a c).ne' d.ne').mpr
  exact_mod_cast (by simpa [Nat.mul_comm] using id.symm)

/-- **Unique split probabilities for merging two independent uniform reservoirs.**
Fix one feasible split $i+j=k$ of a sample between two disjoint finite shards, each
with its own uniform reservoir of sufficient capacity. Conditional on that split the
specified pair of subsets has probability inverse to the product of the two binomial
counts, regardless of the reservoir sizes. If the split is chosen independently with
probability $b$, its contribution equals the uniform global $k$-subset atom precisely
when $b$ is the hypergeometric mass at that split. This applies to each feasible split,
including empty parts; a global merge must support every split with positive target mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan estimates an oracle average
from independent uniform queries. The without-replacement merge criterion is proved here. -/
theorem merge {A B : Type*} [DecidableEq A] [DecidableEq B]
    (L S : Finset A) (R T : Finset B) (r t : ℕ) (sl : S ⊆ L) (tr : T ⊆ R)
    (iFit : S.card ≤ r) (jFit : T.card ≤ t) (rFit : r ≤ L.card) (tFit : t ≤ R.card) (b : ℝ) :
    let C : ℝ := L.card.choose S.card* (R.card.choose T.card : ℝ)
    let N : ℝ := (L.card+R.card).choose (S.card+T.card)
    atom L S r*atom R T t=1/C ∧
      (b*atom L S r*atom R T t=1/N ↔ b=C/N) := by
  intro C N
  have lc : (0:ℝ)<L.card.choose S.card := by exact_mod_cast Nat.choose_pos (iFit.trans rFit)
  have rc : (0:ℝ)<R.card.choose T.card := by exact_mod_cast Nat.choose_pos (jFit.trans tFit)
  have cp : 0<C := mul_pos lc rc
  have np : 0<N := by
    dsimp [N]
    exact_mod_cast Nat.choose_pos (Nat.add_le_add (iFit.trans rFit) (jFit.trans tFit))
  have product : atom L S r*atom R T t=1/C := by
    rw [atomLaw L S r sl iFit rFit,atomLaw R T t tr jFit tFit]; dsimp [C]; ring
  refine ⟨product,?_⟩; rw [mul_assoc,product]
  constructor <;> intro eq <;> field_simp at eq ⊢ <;> linarith

end MathlibExt.Probability.MergedReservoirSplitLaw

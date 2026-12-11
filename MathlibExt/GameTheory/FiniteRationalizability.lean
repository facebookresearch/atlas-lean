/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.FixedPoints
public import MathlibExt.GameTheory.BestReplyAlternative

/-!
# Finite rationalizability and iterated deletion

Let `G` be a strategic game with finitely many players and finite nonempty action sets.
A *joint belief* of player `i` is a probability vector on the opponents' pure profiles
`∀ j : {j // j ≠ i}, S j`; it may correlate opponents. An action is a *best reply* to a belief
when no action of `i` in the whole original game has a larger expected payoff. A family
`X : ∀ i, Set (S i)` is *self-justifying* when each of its actions is a best reply to some belief
supported on the opponents' actions in the family, and an action is *rationalizable* when it lies
in a self-justifying family (Osborne and Rubinstein, Definition 55.1).

The first part is order theory for a monotone operator `F` on families of action sets: the
deletion sequence `X₀ = ⊤`, `Xₙ₊₁ = Xₙ ⊓ F Xₙ` is decreasing. Suppose that every action type is
nonempty and that `F` sends every family of nonempty sets to a family of nonempty sets;
monotonicity alone does not suffice, and neither does the second condition when some action type
is empty, since it then holds vacuously. Then every `Xₙ` has nonempty components. If moreover there
are finitely many players and every action type is finite, then with `N = ∑ i, (|S i| - 1)` the
transition from index `N` to index `N + 1` deletes nothing, and `X_N` is the greatest post-fixed
point `OrderHom.gfp F`. Instantiating `F` with best replies to supported beliefs in a game, whose
action sets are nonempty and which has these properties, gives iterated elimination of never-best
replies: its limit is the set of rationalizable actions, it is nonempty for every player, and it
is reached within the round bound.

The second part concerns legal schedules of strict deletion by mixed strategies started from the
whole game. Each step deletes one or more surviving actions; every deleted action must be strictly
dominated, against every surviving opponent profile, by a mixture supported on its owner's
surviving actions. One-at-a-time, simultaneous and arbitrary batch deletions are special cases.
Each schedule from the whole game keeps every self-justifying family, keeps every player's survivor
set nonempty, and has at most `∑ i, (|S i| - 1)` steps. A best reply among all original actions to
a belief supported on a state reachable from the whole game survives in that state, so on such a
state a best reply among surviving own actions is a best reply among all actions
(`isBestResponseToBelief_of_reflTransGen`). Hence a terminal state reachable from the whole game,
in which every survivor is a best reply among survivors, is exactly the set of rationalizable
actions. The finite alternative of Osborne and Rubinstein, Lemma 60.1, imported from
`MathlibExt.GameTheory.BestReplyAlternative`, says that an undominated survivor of a terminal
state is such a best reply; hence all terminal states reachable from the whole game agree with the
rationalizable family and with the limit of never-best-reply elimination (Proposition 61.2).
Terminality alone is not enough: a terminal state that cannot be reached from the whole game can
differ from the rationalizable family.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §4.1 and §4.2,
  Definition 55.1, Lemma 60.1, Definition 60.2 and Proposition 61.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity Finset
open scoped BigOperators

namespace FiniteRationalizability

variable {ι : Type*} {S : ι → Type*}

/-! ### Counting surviving actions -/

section Count

variable [Fintype ι]

/-- The sum over players of the cardinalities `Set.ncard (X i)` of their survivor sets. Since
`Set.ncard` assigns `0` to an infinite set, an infinite survivor set contributes zero; the count is
the total number of surviving actions when every survivor set is finite, for instance when every
action type is finite. -/
noncomputable def survivorCount (X : ∀ i, Set (S i)) : ℕ :=
  ∑ i, (X i).ncard

/-- With finite action types, a strictly smaller family has a strictly smaller count. -/
theorem survivorCount_lt_survivorCount [∀ i, Finite (S i)] {X Y : ∀ i, Set (S i)} (h : X < Y) :
    survivorCount X < survivorCount Y := by
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ Y i := by
    by_contra hc
    push Not at hc
    exact h.ne (funext hc)
  apply Finset.sum_lt_sum
  · intro j _
    exact Set.ncard_le_ncard (h.le j)
  · exact ⟨i, Finset.mem_univ _,
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨h.le i, hi⟩)⟩

/-- With finite action types, a family of nonempty sets counts at least one action per
player. -/
theorem card_le_survivorCount [∀ i, Finite (S i)] {X : ∀ i, Set (S i)} (h : ∀ i, (X i).Nonempty) :
    Fintype.card ι ≤ survivorCount X := by
  unfold survivorCount
  calc Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i, (X i).ncard := Finset.sum_le_sum fun i _ ↦ (Set.ncard_pos).mpr (h i)

/-- With finite action types, a family counts at most as many actions as the whole game. -/
theorem survivorCount_le [∀ i, Fintype (S i)] (X : ∀ i, Set (S i)) :
    survivorCount X ≤ ∑ i, Fintype.card (S i) := by
  unfold survivorCount
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (X i).ncard ≤ (Set.univ : Set (S i)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card (S i) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Strict round bound.** With finitely many players and finite nonempty action types, a chain
of `n` strict shrinkings of families that ends in a family of nonempty sets has
`n ≤ ∑ i, (|S i| - 1)`. -/
theorem length_le_sum_card_sub_one [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (Y : ℕ → ∀ i, Set (S i)) (n : ℕ)
    (hstep : ∀ k < n, Y (k + 1) < Y k) (hne : ∀ i, (Y n i).Nonempty) :
    n ≤ ∑ i, (Fintype.card (S i) - 1) := by
  have key : ∀ k ≤ n, survivorCount (Y k) + k ≤ survivorCount (Y 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := survivorCount_lt_survivorCount (hstep k (by omega))
      have h2 := ih (by omega)
      omega
  have h1 := key n le_rfl
  have h2 := card_le_survivorCount hne
  have h3 := survivorCount_le (Y 0)
  have h4 : ∑ i, (Fintype.card (S i) - 1) + Fintype.card ι = ∑ i, Fintype.card (S i) := by
    rw [← Finset.card_univ (α := ι), Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel Fintype.card_pos
  omega

end Count

/-! ### Deletion by a monotone operator -/

/-- The deletion sequence of a monotone operator `F`: start from all actions and, in each round,
keep exactly the survivors that `F` returns for the current survivors. -/
def deletionIter (F : (∀ i, Set (S i)) →o (∀ i, Set (S i))) : ℕ → ∀ i, Set (S i)
  | 0 => ⊤
  | n + 1 => deletionIter F n ⊓ F (deletionIter F n)

variable (F : (∀ i, Set (S i)) →o (∀ i, Set (S i)))

@[simp] theorem deletionIter_zero : deletionIter F 0 = ⊤ := rfl

theorem deletionIter_succ (n : ℕ) :
    deletionIter F (n + 1) = deletionIter F n ⊓ F (deletionIter F n) := rfl

theorem deletionIter_succ_le (n : ℕ) : deletionIter F (n + 1) ≤ deletionIter F n :=
  inf_le_left

theorem antitone_deletionIter : Antitone (deletionIter F) :=
  antitone_nat_of_succ_le (deletionIter_succ_le F)

/-- The operator never returns an action that has already been deleted. -/
theorem map_deletionIter_le (n : ℕ) : F (deletionIter F n) ≤ deletionIter F n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    have h := F.mono (deletionIter_succ_le F n)
    exact le_inf (h.trans ih) h

/-- Consequently each round is one application of `F`. -/
theorem deletionIter_succ_eq (n : ℕ) : deletionIter F (n + 1) = F (deletionIter F n) :=
  inf_eq_right.mpr (map_deletionIter_le F n)

/-- Every post-fixed point survives every round. -/
theorem le_deletionIter {X : ∀ i, Set (S i)} (hX : X ≤ F X) (n : ℕ) : X ≤ deletionIter F n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact le_inf ih (hX.trans (F.mono ih))

/-- Once a round deletes nothing, no later round deletes anything. -/
theorem deletionIter_add_eq {k : ℕ} (h : deletionIter F (k + 1) = deletionIter F k) (m : ℕ) :
    deletionIter F (k + m) = deletionIter F k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, deletionIter_succ_eq, ih, ← deletionIter_succ_eq, h]

/-- If every action type is nonempty and the monotone operator `F` sends every family of nonempty
sets to a family of nonempty sets, every round leaves each player at least one action. No finiteness
is needed. -/
theorem deletionIter_nonempty [∀ i, Nonempty (S i)]
    (hF : ∀ X : ∀ i, Set (S i), (∀ i, (X i).Nonempty) → ∀ i, (F X i).Nonempty) (n : ℕ) (i : ι) :
    (deletionIter F n i).Nonempty := by
  induction n generalizing i with
  | zero => exact Set.univ_nonempty
  | succ n ih => rw [deletionIter_succ_eq]; exact hF _ ih i

section Stabilization

variable [Fintype ι] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
  (hF : ∀ X : ∀ i, Set (S i), (∀ i, (X i).Nonempty) → ∀ i, (F X i).Nonempty)
include hF

/-- **Stabilization within the round bound.** Assume finitely many players and finite nonempty
action types, and that the monotone operator `F` sends every family of nonempty sets to a family of
nonempty sets. With `N = ∑ i, (|S i| - 1)`, the transition from index `N` to index `N + 1` deletes
nothing. -/
theorem deletionIter_succ_sum_eq :
    deletionIter F ((∑ i, (Fintype.card (S i) - 1)) + 1) =
      deletionIter F (∑ i, (Fintype.card (S i) - 1)) := by
  set N := ∑ i, (Fintype.card (S i) - 1)
  by_contra hne
  have hstrict : ∀ k < N + 1, deletionIter F (k + 1) < deletionIter F k := by
    intro k hk
    refine lt_of_le_of_ne (deletionIter_succ_le F k) fun heq ↦ hne ?_
    have h1 := deletionIter_add_eq F heq (N + 1 - k)
    have h2 := deletionIter_add_eq F heq (N - k)
    rw [show k + (N + 1 - k) = N + 1 by omega] at h1
    rw [show k + (N - k) = N by omega] at h2
    rw [h1, h2]
  have := length_le_sum_card_sub_one (deletionIter F) (N + 1) hstrict
    (deletionIter_nonempty F hF (N + 1))
  omega

/-- Assume finitely many players and finite nonempty action types, and that the monotone operator
`F` sends every family of nonempty sets to a family of nonempty sets. With `N = ∑ i, (|S i| - 1)`,
every index `m ≥ N` has the same survivors as index `N`. -/
theorem deletionIter_eq_of_le {m : ℕ} (hm : ∑ i, (Fintype.card (S i) - 1) ≤ m) :
    deletionIter F m = deletionIter F (∑ i, (Fintype.card (S i) - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact deletionIter_add_eq F (deletionIter_succ_sum_eq F hF) d

/-- Assume finitely many players and finite nonempty action types, and that the monotone operator
`F` sends every family of nonempty sets to a family of nonempty sets. With `N = ∑ i, (|S i| - 1)`,
only a transition from an index `k < N` to `k + 1` can delete an action. -/
theorem lt_of_deletionIter_succ_ne {k : ℕ} (h : deletionIter F (k + 1) ≠ deletionIter F k) :
    k < ∑ i, (Fintype.card (S i) - 1) := by
  by_contra hk
  push Not at hk
  exact h ((deletionIter_eq_of_le F hF (by omega)).trans (deletionIter_eq_of_le F hF hk).symm)

/-- **The limit is the greatest post-fixed point.** Assume finitely many players and finite nonempty
action types, and that the monotone operator `F` sends every family of nonempty sets to a family of
nonempty sets. With `N = ∑ i, (|S i| - 1)`, the survivors at index `N` are `OrderHom.gfp F`, the
supremum of all families `X` with `X ≤ F X`. -/
theorem deletionIter_sum_eq_gfp :
    deletionIter F (∑ i, (Fintype.card (S i) - 1)) = OrderHom.gfp F := by
  refine le_antisymm (OrderHom.le_gfp F (le_of_eq ?_))
    (le_deletionIter F (OrderHom.map_gfp F).ge _)
  calc deletionIter F (∑ i, (Fintype.card (S i) - 1))
      = deletionIter F ((∑ i, (Fintype.card (S i) - 1)) + 1) :=
        (deletionIter_succ_sum_eq F hF).symm
    _ = F (deletionIter F (∑ i, (Fintype.card (S i) - 1))) := deletionIter_succ_eq F _

end Stabilization

end FiniteRationalizability

namespace StrategicGame

open FiniteRationalizability

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-! ### Joint beliefs and best replies

Joint beliefs, opponent profiles and expected payoffs are those of
`MathlibExt.GameTheory.BestReplyAlternative`: a belief of player `i` is a point of
`StdSimplex ℝ (OpponentProfile S i)`, and a best reply among all original actions is
`G.IsBestResponseToBelief i μ Set.univ a`. -/

/-- The best-reply operator: for each player, the actions that are best replies among all of that
player's actions to some joint belief supported on the opponents' sets in `X`. It is monotone. -/
def bestReplySet (G : StrategicGame ι S) : (∀ j, Set (S j)) →o (∀ j, Set (S j)) where
  toFun X i := {a | ∃ μ : StdSimplex ℝ (OpponentProfile S i),
    IsBeliefWithin μ X ∧ G.IsBestResponseToBelief i μ Set.univ a}
  monotone' _ _ h _ := fun _ ⟨μ, hμ, ha⟩ ↦ ⟨μ, fun τ hτ j ↦ h j (hμ τ hτ j), ha⟩

/-- **Self-justifying family** (Osborne and Rubinstein, Definition 55.1): every action in the
family is a best reply among all actions to a joint belief supported on the opponents' actions in
the family. -/
def IsSelfJustifying (G : StrategicGame ι S) (X : ∀ j, Set (S j)) : Prop :=
  ∀ i, ∀ a ∈ X i, ∃ μ : StdSimplex ℝ (OpponentProfile S i),
    IsBeliefWithin μ X ∧ G.IsBestResponseToBelief i μ Set.univ a

theorem isSelfJustifying_iff_le (G : StrategicGame ι S) (X : ∀ j, Set (S j)) :
    G.IsSelfJustifying X ↔ X ≤ G.bestReplySet X :=
  Iff.rfl

/-- An action is **rationalizable** if it belongs to some self-justifying family. -/
def IsRationalizable (G : StrategicGame ι S) (i : ι) (a : S i) : Prop :=
  ∃ X : ∀ j, Set (S j), G.IsSelfJustifying X ∧ a ∈ X i

/-- The family of rationalizable actions. -/
def rationalizableSet (G : StrategicGame ι S) : ∀ i, Set (S i) :=
  fun i ↦ {a | G.IsRationalizable i a}

/-- The rationalizable actions form the greatest post-fixed point of the best-reply operator. -/
theorem rationalizableSet_eq_gfp (G : StrategicGame ι S) :
    G.rationalizableSet = OrderHom.gfp G.bestReplySet := by
  refine le_antisymm (fun i a ⟨X, hX, ha⟩ ↦
    OrderHom.le_gfp _ ((G.isSelfJustifying_iff_le X).1 hX) i ha) fun _ _ ha ↦ ?_
  exact ⟨_, (OrderHom.map_gfp G.bestReplySet).ge, ha⟩

/-- The family of rationalizable actions is itself self-justifying. -/
theorem isSelfJustifying_rationalizableSet (G : StrategicGame ι S) :
    G.IsSelfJustifying G.rationalizableSet := by
  rw [rationalizableSet_eq_gfp]
  exact (OrderHom.map_gfp G.bestReplySet).ge

/-- Every self-justifying family is contained in the family of rationalizable actions. -/
theorem IsSelfJustifying.le_rationalizableSet {G : StrategicGame ι S} {X : ∀ j, Set (S j)}
    (hX : G.IsSelfJustifying X) : X ≤ G.rationalizableSet :=
  fun _ _ ha ↦ ⟨X, hX, ha⟩

/-- Every finite belief has a best reply among all actions. -/
theorem exists_isBestResponseToBelief (G : StrategicGame ι S) (i : ι)
    (μ : StdSimplex ℝ (OpponentProfile S i)) : ∃ a, G.IsBestResponseToBelief i μ Set.univ a := by
  have := G.strategy_nonempty i
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (G.beliefPayoff i μ)
    Finset.univ_nonempty
  exact ⟨a, fun b _ ↦ ha b (Finset.mem_univ b)⟩

/-- If every player's set in `X` is nonempty, every player has a best reply to a belief supported
on the opponents' sets. -/
theorem bestReplySet_nonempty (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (hX : ∀ j, (X j).Nonempty) (i : ι) : (G.bestReplySet X i).Nonempty := by
  let τ : OpponentProfile S i := fun j ↦ (hX j.1).some
  obtain ⟨a, ha⟩ := G.exists_isBestResponseToBelief i (StdSimplex.single τ)
  refine ⟨a, StdSimplex.single τ, fun τ' hτ' j ↦ ?_, ha⟩
  have : τ' = τ := by
    by_contra hne
    exact hτ' (by simp [Ne.symm hne])
  subst this
  exact (hX j.1).some_mem

/-! ### Iterated elimination of never-best replies -/

/-- Survivors after `n` rounds of simultaneous elimination of never-best replies: in each round
keep the surviving actions that are best replies, among all original actions, to some joint
belief supported on the opponents' surviving actions. -/
def neverBestReplyIter (G : StrategicGame ι S) (n : ℕ) : ∀ i, Set (S i) :=
  deletionIter G.bestReplySet n

theorem neverBestReplyIter_succ (G : StrategicGame ι S) (n : ℕ) (i : ι) :
    G.neverBestReplyIter (n + 1) i = {a ∈ G.neverBestReplyIter n i |
      ∃ μ : StdSimplex ℝ (OpponentProfile S i),
        IsBeliefWithin μ (G.neverBestReplyIter n) ∧ G.IsBestResponseToBelief i μ Set.univ a} :=
  rfl

/-- No round deletes every action of a player. -/
theorem neverBestReplyIter_nonempty (G : StrategicGame ι S) (n : ℕ) (i : ι) :
    (G.neverBestReplyIter n i).Nonempty :=
  have := G.strategy_nonempty
  deletionIter_nonempty _ (fun _ hX ↦ G.bestReplySet_nonempty hX) n i

/-- **Round bound.** Round `∑ i, (|S i| - 1)` of never-best-reply elimination deletes nothing. -/
theorem neverBestReplyIter_succ_sum_eq (G : StrategicGame ι S) :
    G.neverBestReplyIter ((∑ i, (Fintype.card (S i) - 1)) + 1) =
      G.neverBestReplyIter (∑ i, (Fintype.card (S i) - 1)) :=
  have := G.strategy_nonempty
  deletionIter_succ_sum_eq _ (fun _ hX ↦ G.bestReplySet_nonempty hX)

/-- Only the first `∑ i, (|S i| - 1)` rounds can delete an action. -/
theorem lt_of_neverBestReplyIter_succ_ne (G : StrategicGame ι S) {k : ℕ}
    (h : G.neverBestReplyIter (k + 1) ≠ G.neverBestReplyIter k) :
    k < ∑ i, (Fintype.card (S i) - 1) :=
  have := G.strategy_nonempty
  lt_of_deletionIter_succ_ne _ (fun _ hX ↦ G.bestReplySet_nonempty hX) h

/-- **Iterated elimination of never-best replies computes rationalizability.** From round
`∑ i, (|S i| - 1)` on, the survivors are exactly the rationalizable actions. -/
theorem neverBestReplyIter_eq_rationalizableSet (G : StrategicGame ι S) {m : ℕ}
    (hm : ∑ i, (Fintype.card (S i) - 1) ≤ m) :
    G.neverBestReplyIter m = G.rationalizableSet := by
  have := G.strategy_nonempty
  have hF : ∀ X : ∀ j, Set (S j), (∀ j, (X j).Nonempty) → ∀ j, (G.bestReplySet X j).Nonempty :=
    fun _ hX ↦ G.bestReplySet_nonempty hX
  rw [rationalizableSet_eq_gfp, neverBestReplyIter, deletionIter_eq_of_le _ hF hm,
    deletionIter_sum_eq_gfp _ hF]

/-- Every player has a rationalizable action. -/
theorem rationalizableSet_nonempty (G : StrategicGame ι S) (i : ι) :
    (G.rationalizableSet i).Nonempty := by
  rw [← G.neverBestReplyIter_eq_rationalizableSet le_rfl]
  exact G.neverBestReplyIter_nonempty _ i

/-! ### Strict dominance by mixtures and never-best replies -/

/-- A mixed strategy is supported in `A` if it puts positive mass only on actions in `A`. -/
def IsMixedSupportedIn {i : ι} (q : StdSimplex ℝ (S i)) (A : Set (S i)) : Prop :=
  ∀ b, q.weights b ≠ 0 → b ∈ A

/-- `a` is strictly dominated in the restricted game with action sets `X`: a mixture over player
`i`'s actions in `X i` has strictly larger payoff than `a` at every pure profile whose opponents'
actions lie in `X`. -/
def IsStrictlyDominatedIn (G : StrategicGame ι S) (X : ∀ j, Set (S j)) (i : ι) (a : S i) :
    Prop :=
  ∃ q : StdSimplex ℝ (S i), IsMixedSupportedIn q (X i) ∧ G.IsStrictlyDominatedByMixed i a q X

/-- A weighted average lies below any bound on the supported values. -/
theorem sum_weights_mul_le {α : Type*} [Fintype α] (q : StdSimplex ℝ α) (f : α → ℝ) {c : ℝ}
    (h : ∀ b, q.weights b ≠ 0 → f b ≤ c) : ∑ b, q.weights b * f b ≤ c := by
  calc ∑ b, q.weights b * f b ≤ ∑ b, q.weights b * c := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        by_cases hb : q.weights b = 0
        · simp [hb]
        · exact mul_le_mul_of_nonneg_left (h b hb) (q.weights_nonneg b)
    _ = c := by rw [← Finset.sum_mul, q.total_of_fintype, one_mul]

/-- **A strictly dominated action is never a best reply** (easy half of Osborne and Rubinstein,
Lemma 60.1). If a mixture, with any support, strictly beats `a` at every profile whose opponents'
actions lie in `X`, then against every joint belief supported on `X` some pure action earns
strictly more than `a`. -/
theorem exists_beliefPayoff_lt_of_isStrictlyDominatedByMixed (G : StrategicGame ι S) {i : ι}
    {a : S i} {q : StdSimplex ℝ (S i)} {X : ∀ j, Set (S j)}
    (hdom : G.IsStrictlyDominatedByMixed i a q X) {μ : StdSimplex ℝ (OpponentProfile S i)}
    (hμ : IsBeliefWithin μ X) : ∃ b, G.beliefPayoff i μ a < G.beliefPayoff i μ b := by
  set u : OpponentProfile S i → S i → ℝ := fun τ b ↦ G.payoff i ((Equiv.piSplitAt i S).symm (b, τ))
  have hpt : ∀ τ, μ.weights τ ≠ 0 → u τ a < ∑ b, q.weights b * u τ b := by
    intro τ hτ
    have h := hdom ((Equiv.piSplitAt i S).symm (a, τ)) fun j hj ↦ by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simpa [Equiv.piSplitAt, hji] using hμ τ hτ ⟨j, hji⟩
    simp only [update_eq_piSplitAt_symm, Equiv.apply_symm_apply, mul_neg,
      Finset.sum_neg_distrib, neg_lt_neg_iff] at h
    exact h
  have hswap : ∑ b, q.weights b * G.beliefPayoff i μ b =
      ∑ τ, μ.weights τ * ∑ b, q.weights b * u τ b := by
    simp only [beliefPayoff, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp only [u]; ring
  have hpos : G.beliefPayoff i μ a < ∑ b, q.weights b * G.beliefPayoff i μ b := by
    rw [hswap, ← sub_pos, beliefPayoff, ← Finset.sum_sub_distrib]
    obtain ⟨τ₀, hτ₀⟩ := μ.support_weights_nonempty
    rw [Finsupp.mem_support_iff] at hτ₀
    refine Finset.sum_pos' (fun τ _ ↦ ?_) ⟨τ₀, Finset.mem_univ _, ?_⟩
    · by_cases hτ : μ.weights τ = 0
      · simp [hτ]
      · rw [← mul_sub]
        exact mul_nonneg (μ.weights_nonneg τ) (sub_nonneg.mpr (hpt τ hτ).le)
    · rw [← mul_sub]
      exact mul_pos (lt_of_le_of_ne (μ.weights_nonneg τ₀) (Ne.symm hτ₀))
        (sub_pos.mpr (hpt τ₀ hτ₀))
  by_contra hno
  push Not at hno
  exact (sum_weights_mul_le q _ fun b _ ↦ hno b).not_gt hpos

/-- A strictly dominated action is not a best reply to any belief supported on the comparison
sets. -/
theorem not_isBestResponseToBelief_of_isStrictlyDominatedByMixed (G : StrategicGame ι S) {i : ι}
    {a : S i} {q : StdSimplex ℝ (S i)} {X : ∀ j, Set (S j)}
    (hdom : G.IsStrictlyDominatedByMixed i a q X) {μ : StdSimplex ℝ (OpponentProfile S i)}
    (hμ : IsBeliefWithin μ X) : ¬ G.IsBestResponseToBelief i μ Set.univ a := by
  intro hbest
  obtain ⟨b, hb⟩ := G.exists_beliefPayoff_lt_of_isStrictlyDominatedByMixed hdom hμ
  exact (hbest b (Set.mem_univ b)).not_gt hb

/-- A rationalizable action is never strictly dominated by a mixture against the opponents'
rationalizable actions (or any larger sets). -/
theorem IsRationalizable.not_isStrictlyDominatedByMixed {G : StrategicGame ι S} {i : ι} {a : S i}
    (ha : G.IsRationalizable i a) {X : ∀ j, Set (S j)} (hX : G.rationalizableSet ≤ X)
    (q : StdSimplex ℝ (S i)) : ¬ G.IsStrictlyDominatedByMixed i a q X := by
  intro hdom
  obtain ⟨μ, hμ, hbest⟩ := G.isSelfJustifying_rationalizableSet i a ha
  exact G.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed hdom
    (fun τ hτ j ↦ hX j.1 (hμ τ hτ j)) hbest

/-- An action with the largest payoff among the surviving own actions against one surviving
opponent profile is not strictly dominated in the restricted game. -/
theorem not_isStrictlyDominatedIn_of_forall_le (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    {i : ι} {a : S i} (σ : ∀ j, S j) (hσ : ∀ j ∈ Finset.univ.erase i, σ j ∈ X j)
    (hmax : ∀ b ∈ X i, G.payoff i (Function.update σ i b) ≤ G.payoff i (Function.update σ i a)) :
    ¬ G.IsStrictlyDominatedIn X i a := by
  rintro ⟨q, hq, hdom⟩
  have h := hdom σ hσ
  have hle : ∑ b, q.weights b * G.payoff i (Function.update σ i b) ≤
      G.payoff i (Function.update σ i a) :=
    sum_weights_mul_le q _ fun b hb ↦ hmax b (hq b hb)
  simp only [mul_neg, Finset.sum_neg_distrib, neg_lt_neg_iff] at h
  exact (hle.trans_lt h).false

/-- A sole survivor is not strictly dominated in a restricted game whose survivor sets are
nonempty. -/
theorem not_isStrictlyDominatedIn_of_eq_singleton (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (hX : ∀ j, (X j).Nonempty) {i : ι} {a : S i} (ha : X i = {a}) :
    ¬ G.IsStrictlyDominatedIn X i a :=
  G.not_isStrictlyDominatedIn_of_forall_le (fun j ↦ (hX j).some) (fun j _ ↦ (hX j).some_mem)
    fun b hb ↦ by rw [ha, Set.mem_singleton_iff] at hb; rw [hb]

/-! ### Legal schedules of strict deletion by mixtures -/

/-- One legal step of iterated strict deletion by mixtures (Osborne and Rubinstein,
Definition 60.2): from survivors `X` pass to survivors `Y ⊆ X`, deleting at least one action, and
delete only actions that are strictly dominated in the restricted game `X` by a mixture supported
on their owner's surviving actions. Any batch of such actions may be deleted at once. -/
structure IsStrictDeletionStep (G : StrategicGame ι S) (X Y : ∀ j, Set (S j)) : Prop where
  le : Y ≤ X
  ne : Y ≠ X
  dominated : ∀ i, ∀ a ∈ X i, a ∉ Y i → G.IsStrictlyDominatedIn X i a

/-- A state is terminal when no surviving action is strictly dominated in the restricted game.
Terminality alone does not identify the rationalizable family: the results below concern terminal
states reachable by legal steps from the whole game. -/
def IsStrictDeletionTerminal (G : StrategicGame ι S) (X : ∀ j, Set (S j)) : Prop :=
  ∀ i, ∀ a ∈ X i, ¬ G.IsStrictlyDominatedIn X i a

/-- Terminal states are exactly the states admitting no legal step. -/
theorem isStrictDeletionTerminal_iff (G : StrategicGame ι S) (X : ∀ j, Set (S j)) :
    G.IsStrictDeletionTerminal X ↔ ∀ Y, ¬ G.IsStrictDeletionStep X Y := by
  constructor
  · intro hX Y hstep
    obtain ⟨i, hi⟩ : ∃ i, Y i ≠ X i := by
      by_contra hc
      push Not at hc
      exact hstep.ne (funext hc)
    obtain ⟨a, haX, haY⟩ : ∃ a ∈ X i, a ∉ Y i := by
      by_contra hc
      push Not at hc
      exact hi (le_antisymm (hstep.le i) hc)
    exact hX i a haX (hstep.dominated i a haX haY)
  · intro hno i a ha hdom
    apply hno (Function.update X i (X i \ {a}))
    refine ⟨fun j ↦ ?_, fun heq ↦ ?_, fun j b hb hbY ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · have := congrFun heq i
      simp only [Function.update_self] at this
      have ha' := this ▸ ha
      simp at ha'
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
          not_not] at hbY
        rw [hbY hb]
        exact hdom
      · rw [Function.update_of_ne hj] at hbY
        exact absurd hb hbY

/-- A legal step keeps every self-justifying family contained in the survivors. -/
theorem IsSelfJustifying.le_of_isStrictDeletionStep {G : StrategicGame ι S}
    {Z X Y : ∀ j, Set (S j)} (hZ : G.IsSelfJustifying Z) (hZX : Z ≤ X)
    (hstep : G.IsStrictDeletionStep X Y) : Z ≤ Y := by
  intro i a ha
  by_contra haY
  obtain ⟨q, -, hdom⟩ := hstep.dominated i a (hZX i ha) haY
  obtain ⟨μ, hμ, hbest⟩ := hZ i a ha
  exact G.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed hdom
    (fun τ hτ j ↦ hZX j.1 (hμ τ hτ j)) hbest

/-- Every legal schedule started from the whole game keeps every rationalizable action. -/
theorem rationalizableSet_le_of_reflTransGen (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) : G.rationalizableSet ≤ X := by
  induction h with
  | refl => exact le_top
  | tail _ hstep ih =>
    exact G.isSelfJustifying_rationalizableSet.le_of_isStrictDeletionStep ih hstep

/-- If every player's current survivor set is nonempty, a legal step leaves every player's
survivor set nonempty: against a surviving profile of the opponents, a surviving action with the
largest payoff cannot be strictly beaten by a mixture of surviving actions. The hypothesis is
needed: if some opponent has no survivor, there is no admissible opponent profile, and every
surviving action is strictly dominated vacuously. -/
theorem IsStrictDeletionStep.nonempty {G : StrategicGame ι S} {X Y : ∀ j, Set (S j)}
    (hstep : G.IsStrictDeletionStep X Y) (hX : ∀ j, (X j).Nonempty) (i : ι) :
    (Y i).Nonempty := by
  let σ : ∀ j, S j := fun j ↦ (hX j).some
  have hσ : ∀ j, σ j ∈ X j := fun j ↦ (hX j).some_mem
  let f : S i → ℝ := fun b ↦ G.payoff i (Function.update σ i b)
  obtain ⟨a, haX, hamax⟩ := Finset.exists_max_image (Set.toFinite (X i)).toFinset f
    ((Set.Finite.toFinset_nonempty _).mpr (hX i))
  rw [Set.Finite.mem_toFinset] at haX
  refine ⟨a, ?_⟩
  by_contra haY
  exact G.not_isStrictlyDominatedIn_of_forall_le σ (fun j _ ↦ hσ j)
    (fun b hb ↦ hamax b ((Set.Finite.mem_toFinset _).mpr hb)) (hstep.dominated i a haX haY)

/-- Every state reachable by legal steps from the whole game leaves each player at least one
action. -/
theorem nonempty_of_reflTransGen (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) (i : ι) : (X i).Nonempty := by
  induction h generalizing i with
  | refl => have := G.strategy_nonempty i; exact Set.univ_nonempty
  | tail _ hstep ih => exact hstep.nonempty ih i

/-- **Strict round bound for schedules.** A legal schedule of `n` steps starting from the whole
game has `n ≤ ∑ i, (|S i| - 1)`, whatever the batches. -/
theorem length_le_of_isStrictDeletionStep (G : StrategicGame ι S) (Y : ℕ → ∀ j, Set (S j))
    (h0 : Y 0 = ⊤) (n : ℕ) (hstep : ∀ k < n, G.IsStrictDeletionStep (Y k) (Y (k + 1))) :
    n ≤ ∑ i, (Fintype.card (S i) - 1) := by
  have := G.strategy_nonempty
  have hreach : ∀ k ≤ n, Relation.ReflTransGen G.IsStrictDeletionStep ⊤ (Y k) := by
    intro k
    induction k with
    | zero => intro _; rw [h0]
    | succ k ih => intro hk; exact (ih (by omega)).tail (hstep k (by omega))
  exact length_le_sum_card_sub_one Y n
    (fun k hk ↦ lt_of_le_of_ne (hstep k hk).le (hstep k hk).ne)
    (G.nonempty_of_reflTransGen (hreach n le_rfl))

/-- From every state some legal schedule reaches a terminal state. -/
theorem exists_reflTransGen_isStrictDeletionTerminal (G : StrategicGame ι S)
    (X : ∀ j, Set (S j)) :
    ∃ Y, Relation.ReflTransGen G.IsStrictDeletionStep X Y ∧ G.IsStrictDeletionTerminal Y := by
  induction h : survivorCount X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hX : G.IsStrictDeletionTerminal X
    · exact ⟨X, .refl, hX⟩
    · rw [isStrictDeletionTerminal_iff] at hX
      push Not at hX
      obtain ⟨Y, hY⟩ := hX
      have hlt := survivorCount_lt_survivorCount (lt_of_le_of_ne hY.le hY.ne)
      obtain ⟨Z, hZ, hterm⟩ := ih _ (h ▸ hlt) Y rfl
      exact ⟨Z, Relation.ReflTransGen.head hY hZ, hterm⟩

/-- **Finite restriction lemma.** A best reply among all original actions to a belief supported
on a state reachable by legal steps from the whole game survives in that state. -/
theorem mem_of_reflTransGen_of_isBestResponseToBelief (G : StrategicGame ι S)
    {X : ∀ j, Set (S j)} (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) {i : ι}
    {μ : StdSimplex ℝ (OpponentProfile S i)} (hμ : IsBeliefWithin μ X) {b : S i}
    (hb : G.IsBestResponseToBelief i μ Set.univ b) : b ∈ X i := by
  suffices ∀ W, Relation.ReflTransGen G.IsStrictDeletionStep ⊤ W → X ≤ W → b ∈ W i from
    this X h le_rfl
  intro W hW
  induction hW with
  | refl => intro _; exact Set.mem_univ b
  | @tail V W _ hstep ih =>
    intro hXW
    have hbV := ih (hXW.trans hstep.le)
    by_contra hbW
    obtain ⟨q, -, hdom⟩ := hstep.dominated i b hbV hbW
    exact G.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed hdom
      (fun τ hτ j ↦ (hXW.trans hstep.le) j.1 (hμ τ hτ j)) hb

/-- On a state reachable by legal steps from the whole game, a best reply among the surviving own
actions to a belief supported on the survivors is a best reply among all original actions. -/
theorem isBestResponseToBelief_of_reflTransGen (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) {i : ι}
    {μ : StdSimplex ℝ (OpponentProfile S i)} (hμ : IsBeliefWithin μ X) {a : S i}
    (ha : G.IsBestResponseToBelief i μ (X i) a) :
    G.IsBestResponseToBelief i μ Set.univ a := by
  obtain ⟨b, hb⟩ := G.exists_isBestResponseToBelief i μ
  exact fun c _ ↦ (hb c (Set.mem_univ c)).trans
    (ha b (G.mem_of_reflTransGen_of_isBestResponseToBelief h hμ hb))

/-- Let `X` be reachable by legal steps from the whole game. If every survivor of `X` is a best
reply among survivors to a belief supported on the survivors, then `X` is exactly the set of
rationalizable actions. Terminal states have this property by the finite alternative of Osborne
and Rubinstein, Lemma 60.1. -/
theorem eq_rationalizableSet_of_reflTransGen (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X)
    (hbr : ∀ i, ∀ a ∈ X i, ∃ μ : StdSimplex ℝ (OpponentProfile S i),
      IsBeliefWithin μ X ∧ G.IsBestResponseToBelief i μ (X i) a) :
    X = G.rationalizableSet := by
  refine le_antisymm (IsSelfJustifying.le_rationalizableSet fun i a ha ↦ ?_)
    (G.rationalizableSet_le_of_reflTransGen h)
  obtain ⟨μ, hμ, hmax⟩ := hbr i a ha
  exact ⟨μ, hμ, G.isBestResponseToBelief_of_reflTransGen h hμ hmax⟩

/-- **Survivor-supported dominators suffice on reached states** (exercise on restricted games).
Let `X` be reached from the whole game by a legal schedule and `a ∈ X i`. If some mixture of
player `i`, with any support, strictly dominates `a` against the opponents' profiles in `X`, then
some mixture supported on the surviving own actions `X i` does as well. -/
theorem isStrictlyDominatedIn_of_isStrictlyDominatedByMixed_of_reflTransGen
    (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) {i : ι} {a : S i} (ha : a ∈ X i)
    {q : StdSimplex ℝ (S i)} (hq : G.IsStrictlyDominatedByMixed i a q X) :
    G.IsStrictlyDominatedIn X i a := by
  by_contra hnd
  obtain ⟨μ, hμ, hbest⟩ :=
    (G.exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed i (X i) X ha).2 hnd
  exact G.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed hq hμ
    (G.isBestResponseToBelief_of_reflTransGen h hμ hbest)

/-- On a state reachable by legal steps from the whole game, strict dominance of a survivor by a
mixture with unrestricted own support is equivalent to strict dominance by a mixture supported on
the surviving own actions, against the same opponent profiles. -/
theorem isStrictlyDominatedIn_iff_exists_isStrictlyDominatedByMixed_of_reflTransGen
    (G : StrategicGame ι S) {X : ∀ j, Set (S j)}
    (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) {i : ι} {a : S i} (ha : a ∈ X i) :
    G.IsStrictlyDominatedIn X i a ↔
      ∃ q : StdSimplex ℝ (S i), G.IsStrictlyDominatedByMixed i a q X :=
  ⟨fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩,
    fun ⟨_, hq⟩ ↦ G.isStrictlyDominatedIn_of_isStrictlyDominatedByMixed_of_reflTransGen h ha hq⟩

/-! ### Terminal schedules and rationalizability -/

/-- In a terminal state every survivor is a best reply among the surviving own actions to a joint
belief supported on the opponents' survivors. This is Osborne and Rubinstein, Lemma 60.1, applied
to the restricted game, with mixtures supported on surviving own actions. -/
theorem IsStrictDeletionTerminal.exists_isBestResponseToBelief {G : StrategicGame ι S}
    {X : ∀ j, Set (S j)} (hX : G.IsStrictDeletionTerminal X) {i : ι} {a : S i} (ha : a ∈ X i) :
    ∃ μ : StdSimplex ℝ (OpponentProfile S i),
      IsBeliefWithin μ X ∧ G.IsBestResponseToBelief i μ (X i) a :=
  (G.exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed i (X i) X ha).2
    (hX i a ha)

/-- **Terminal strict deletion computes rationalizability** (Osborne and Rubinstein,
Proposition 61.2). Every terminal state of every legal schedule of strict deletion by mixtures,
started from the whole game and deleting any batches in any order, is the family of rationalizable
actions. -/
theorem eq_rationalizableSet_of_isStrictDeletionTerminal (G : StrategicGame ι S)
    {X : ∀ j, Set (S j)} (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X)
    (hX : G.IsStrictDeletionTerminal X) : X = G.rationalizableSet :=
  G.eq_rationalizableSet_of_reflTransGen h fun _ _ ha ↦ hX.exists_isBestResponseToBelief ha

/-- **Order independence of strict deletion by mixtures.** Any two terminal states of legal
schedules from the whole game coincide. -/
theorem eq_of_isStrictDeletionTerminal (G : StrategicGame ι S) {X Y : ∀ j, Set (S j)}
    (hX : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) (hX' : G.IsStrictDeletionTerminal X)
    (hY : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ Y) (hY' : G.IsStrictDeletionTerminal Y) :
    X = Y :=
  (G.eq_rationalizableSet_of_isStrictDeletionTerminal hX hX').trans
    (G.eq_rationalizableSet_of_isStrictDeletionTerminal hY hY').symm

/-- Every terminal state reachable by legal strict deletions from the whole game equals the
survivors of iterated elimination of never-best replies after `∑ i, (|S i| - 1)` rounds. -/
theorem eq_neverBestReplyIter_of_isStrictDeletionTerminal (G : StrategicGame ι S)
    {X : ∀ j, Set (S j)} (h : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X)
    (hX : G.IsStrictDeletionTerminal X) :
    X = G.neverBestReplyIter (∑ i, (Fintype.card (S i) - 1)) :=
  (G.eq_rationalizableSet_of_isStrictDeletionTerminal h hX).trans
    (G.neverBestReplyIter_eq_rationalizableSet le_rfl).symm

/-- The rationalizable family is terminal for strict deletion by mixtures, and is reached by a
legal schedule from the whole game. -/
theorem reflTransGen_rationalizableSet (G : StrategicGame ι S) :
    Relation.ReflTransGen G.IsStrictDeletionStep ⊤ G.rationalizableSet ∧
      G.IsStrictDeletionTerminal G.rationalizableSet := by
  obtain ⟨X, hX, hterm⟩ := G.exists_reflTransGen_isStrictDeletionTerminal ⊤
  rw [← G.eq_rationalizableSet_of_isStrictDeletionTerminal hX hterm]
  exact ⟨hX, hterm⟩

/-- An action is rationalizable exactly when it belongs to every terminal state reachable by legal
strict deletions from the whole game. Such states exist and all coincide, so one of them
suffices. -/
theorem isRationalizable_iff_forall_isStrictDeletionTerminal (G : StrategicGame ι S) {i : ι}
    {a : S i} :
    G.IsRationalizable i a ↔ ∀ X : ∀ j, Set (S j),
      Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X → G.IsStrictDeletionTerminal X → a ∈ X i :=
  ⟨fun ha _ hX _ ↦ G.rationalizableSet_le_of_reflTransGen hX i ha,
    fun h ↦ h _ G.reflTransGen_rationalizableSet.1 G.reflTransGen_rationalizableSet.2⟩

end StrategicGame

end MathlibExt.GameTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecall

/-!
# Terminal-history probabilities split by one player

The probability that behavior play reaches a terminal history is the product of the local
probabilities met on its path. Fixing a focal player `i`, this product splits into the factor
contributed by chance and the other players, and the factor contributed by `i` along the
personal trace of `i`.

When `i` plays a complete pure plan, the own factor is the indicator that the plan agrees with
the trace. Hence, against fixed pure plans of the others, a mixed strategy of `i` gives a
terminal history the probability of the plans consistent with its personal trace, times the
same factor of chance and the others.

## Main definitions

* `ExtensiveFormGame.reach`: product of the local probabilities along a terminal history.
* `ExtensiveFormGame.otherReach`: the factor of chance and of the players other than `i`.
* `ExtensiveFormGame.ownReach`: the product of a behavior strategy along a list of own moves.
* `ExtensiveFormGame.Consistent`: a pure plan agrees with a list of own moves.
* `ExtensiveFormGame.seqMass`: the mass a mixed strategy gives the plans consistent with a list.

## Main statements

* `ExtensiveFormGame.behaviorDistribution_apply`: behavior leaf probability is `reach`.
* `ExtensiveFormGame.behaviorDistribution_update_apply`: a behavior strategy of `i` against
  pure opponents.
* `ExtensiveFormGame.bind_pureDistribution_update_apply`: a mixed strategy of `i` against pure
  opponents.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- The product of the chance probabilities and behavior probabilities met along a terminal
history. -/
noncomputable def reach (σ : ∀ i, BehaviorStrategy A i) :
    (t : ExtensiveFormGame ι I A) → t.Leaf → ℝ≥0∞
  | .terminal _, _ => 1
  | .chance law next, l => law l.1 * reach σ (next l.1) l.2
  | .decision i h next, l => σ i h l.1 * reach σ (next l.1) l.2

private theorem map_sigmaMk_apply_self {α : Type*} {β : α → Type*} (a : α) (q : PMF (β a))
    (x : β a) : (q.map (Sigma.mk a)) ⟨a, x⟩ = q x := by
  rw [PMF.map_apply, tsum_eq_single x, ite_eq_left rfl]
  intro y hy
  rw [ite_eq_right fun h => hy (eq_of_heq (Sigma.mk.inj h).2).symm]

private theorem map_sigmaMk_apply_of_ne {α : Type*} {β : α → Type*} {a b : α} (hab : b ≠ a)
    (q : PMF (β b)) (x : β a) : (q.map (Sigma.mk b)) ⟨a, x⟩ = 0 := by
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.2 fun y => ite_eq_right fun h => hab (Sigma.mk.inj h).1.symm

private theorem bind_map_sigmaMk_apply {α : Type*} {β : α → Type*} (p : PMF α)
    (f : ∀ a, PMF (β a)) (a : α) (x : β a) :
    (p.bind fun b => (f b).map (Sigma.mk b)) ⟨a, x⟩ = p a * f a x := by
  rw [PMF.bind_apply, tsum_eq_single a, map_sigmaMk_apply_self]
  intro b hb
  rw [map_sigmaMk_apply_of_ne hb, mul_zero]

/-- Behavior play reaches a terminal history with the product of the local probabilities on its
path. -/
theorem behaviorDistribution_apply (σ : ∀ i, BehaviorStrategy A i) :
    ∀ (t : ExtensiveFormGame ι I A) (l : t.Leaf), t.behaviorDistribution σ l = t.reach σ l
  | .terminal _, _ => PMF.pure_apply_self _
  | .chance law next, ⟨a, l⟩ =>
    (bind_map_sigmaMk_apply (β := fun b => (next b).Leaf) law _ a l).trans
      (congrArg (law a * ·) (behaviorDistribution_apply σ (next a) l))
  | .decision i h next, ⟨a, l⟩ =>
    (bind_map_sigmaMk_apply (β := fun b => (next b).Leaf) (σ i h) _ a l).trans
      (congrArg (σ i h a * ·) (behaviorDistribution_apply σ (next a) l))

/-- The probability that the behavior strategy `β` chooses every move of the list. -/
noncomputable def ownReach {i : ι} (β : BehaviorStrategy A i) (T : List (OwnMove A i)) :
    ℝ≥0∞ :=
  (T.map fun x => β x.1 x.2).prod

@[simp]
theorem ownReach_nil {i : ι} (β : BehaviorStrategy A i) : ownReach β [] = 1 := rfl

@[simp]
theorem ownReach_cons {i : ι} (β : BehaviorStrategy A i) (x : OwnMove A i)
    (T : List (OwnMove A i)) : ownReach β (x :: T) = β x.1 x.2 * ownReach β T := by
  simp [ownReach]

theorem ownReach_append {i : ι} (β : BehaviorStrategy A i) (T T' : List (OwnMove A i)) :
    ownReach β (T ++ T') = ownReach β T * ownReach β T' := by
  simp [ownReach]

/-- A pure plan of `i` agrees with every move of a list of own moves. -/
def Consistent {i : ι} (s : PureStrategy A i) (T : List (OwnMove A i)) : Prop :=
  ∀ x ∈ T, s x.1 = x.2

@[simp]
theorem consistent_nil {i : ι} (s : PureStrategy A i) : Consistent s [] := by
  simp [Consistent]

@[simp]
theorem consistent_cons {i : ι} (s : PureStrategy A i) (x : OwnMove A i)
    (T : List (OwnMove A i)) : Consistent s (x :: T) ↔ s x.1 = x.2 ∧ Consistent s T := by
  simp [Consistent]

theorem consistent_append {i : ι} (s : PureStrategy A i) (T T' : List (OwnMove A i)) :
    Consistent s (T ++ T') ↔ Consistent s T ∧ Consistent s T' := by
  simp only [Consistent, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

open Classical in
/-- A complete pure plan chooses a list of own moves with probability one if it agrees with
them and zero otherwise. -/
theorem ownReach_pure {i : ι} (s : PureStrategy A i) (T : List (OwnMove A i)) :
    ownReach (fun h => PMF.pure (s h)) T = if Consistent s T then 1 else 0 := by
  induction T with
  | nil => simp
  | cons x T ih =>
    rw [ownReach_cons, ih, PMF.pure_apply]
    by_cases hx : s x.1 = x.2
    · simp [hx]
    · simp [hx, Ne.symm hx]

/-- The mass that a mixed strategy gives to the pure plans consistent with a list of own moves:
the realization probability of that own sequence. -/
noncomputable def seqMass {i : ι} (μ : MixedStrategy A i) (T : List (OwnMove A i)) : ℝ≥0∞ :=
  μ.toOuterMeasure {s | Consistent s T}

theorem seqMass_eq_tsum {i : ι} (μ : MixedStrategy A i) (T : List (OwnMove A i)) :
    seqMass μ T = ∑' s, {s | Consistent s T}.indicator μ s :=
  PMF.toOuterMeasure_apply μ _

@[simp]
theorem seqMass_nil {i : ι} (μ : MixedStrategy A i) : seqMass μ [] = 1 := by
  simp [seqMass_eq_tsum]

theorem seqMass_le_one {i : ι} (μ : MixedStrategy A i) (T : List (OwnMove A i)) :
    seqMass μ T ≤ 1 := by
  rw [seqMass_eq_tsum, ← μ.tsum_coe]
  exact tsum_le_tsum fun s => Set.indicator_le_self _ _ s

theorem seqMass_append_le {i : ι} (μ : MixedStrategy A i) (T T' : List (OwnMove A i)) :
    seqMass μ (T ++ T') ≤ seqMass μ T :=
  μ.toOuterMeasure.mono fun s hs => ((consistent_append s T T').1 hs).1

/-- Pure plans as degenerate behavior strategies. -/
noncomputable def pureBehavior (π : ∀ i, PureStrategy A i) : ∀ i, BehaviorStrategy A i :=
  fun i h => PMF.pure (π i h)

theorem pureDistribution_eq (t : ExtensiveFormGame ι I A) (π : ∀ i, PureStrategy A i) :
    t.pureDistribution π = t.behaviorDistribution (pureBehavior π) :=
  rfl

variable [DecidableEq ι]

/-- The factor of chance and of the players other than `i` in the probability of a terminal
history: decisions of `i` contribute `1`. -/
noncomputable def otherReach (i : ι) (σ : ∀ i, BehaviorStrategy A i) :
    (t : ExtensiveFormGame ι I A) → t.Leaf → ℝ≥0∞
  | .terminal _, _ => 1
  | .chance law next, l => law l.1 * otherReach i σ (next l.1) l.2
  | .decision j h next, l => (if j = i then 1 else σ j h l.1) * otherReach i σ (next l.1) l.2

/-- The probability of a terminal history factors into the part of chance and the others and
the part of player `i` along its personal trace. -/
theorem reach_eq_otherReach_mul_ownReach (i : ι) (σ : ∀ i, BehaviorStrategy A i) :
    ∀ (t : ExtensiveFormGame ι I A) (l : t.Leaf),
      t.reach σ l = t.otherReach i σ l * ownReach (σ i) (t.trace i l)
  | .terminal _, l => by simp [reach, otherReach, trace]
  | .chance law next, ⟨a, l⟩ => by
    simp only [reach, otherReach, trace, reach_eq_otherReach_mul_ownReach i σ (next a) l,
      mul_assoc]
  | .decision j h next, ⟨a, l⟩ => by
    by_cases hj : j = i
    · subst hj
      simp only [reach, otherReach, trace, reach_eq_otherReach_mul_ownReach j σ (next a) l,
        ownMove_self, ↓reduceIte, List.singleton_append, ownReach_cons, one_mul]
      ring
    · simp only [reach, otherReach, trace, reach_eq_otherReach_mul_ownReach i σ (next a) l,
        ownMove_of_ne hj, hj, ↓reduceIte, List.nil_append, mul_assoc]

/-- The factor of chance and the others does not depend on the strategy of `i`. -/
theorem otherReach_congr (i : ι) {σ σ' : ∀ i, BehaviorStrategy A i}
    (hσ : ∀ j, j ≠ i → σ j = σ' j) :
    ∀ (t : ExtensiveFormGame ι I A) (l : t.Leaf), t.otherReach i σ l = t.otherReach i σ' l
  | .terminal _, _ => rfl
  | .chance law next, ⟨a, l⟩ => by
    simp only [otherReach, otherReach_congr i hσ (next a) l]
  | .decision j h next, ⟨a, l⟩ => by
    by_cases hj : j = i
    · simp only [otherReach, hj, ↓reduceIte, otherReach_congr i hσ (next a) l]
    · simp only [otherReach, hj, ↓reduceIte, hσ j hj, otherReach_congr i hσ (next a) l]

/-- Behavior play of `i` against pure plans `π` of the others: a terminal history `l` has
probability `otherReach i (pureBehavior π) l * ownReach β (trace i l)`, the product of the chance
probabilities and the indicators of the others' plans along `l`, times the probabilities that `β`
gives the moves of `i` along `l`. -/
theorem behaviorDistribution_update_apply (t : ExtensiveFormGame ι I A) (i : ι)
    (β : BehaviorStrategy A i) (π : ∀ i, PureStrategy A i) (l : t.Leaf) :
    t.behaviorDistribution (Function.update (pureBehavior π) i β) l =
      t.otherReach i (pureBehavior π) l * ownReach β (t.trace i l) := by
  rw [behaviorDistribution_apply, reach_eq_otherReach_mul_ownReach i, Function.update_self,
    otherReach_congr i (fun j hj => Function.update_of_ne hj _ _)]

/-- A pure plan of `i` against pure plans of the others reaches a terminal history with the
factor of chance and the others if it agrees with the personal trace, and zero otherwise. -/
theorem pureDistribution_update_apply (t : ExtensiveFormGame ι I A) (i : ι)
    (s : PureStrategy A i) (π : ∀ i, PureStrategy A i) (l : t.Leaf) :
    t.pureDistribution (Function.update π i s) l =
      {s | Consistent s (t.trace i l)}.indicator (fun _ => t.otherReach i (pureBehavior π) l) s
      := by
  classical
  have hp : pureBehavior (Function.update π i s) =
      Function.update (pureBehavior π) i (fun h => PMF.pure (s h)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      unfold pureBehavior
      simp
    · unfold pureBehavior
      simp [Function.update_of_ne hj]
  rw [pureDistribution_eq, hp, behaviorDistribution_update_apply, ownReach_pure,
    Set.indicator_apply]
  split_ifs <;> simp_all

/-- A mixed strategy of `i` against pure plans of the others gives a terminal history the
factor of chance and the others times the realization probability of the personal trace. -/
theorem bind_pureDistribution_update_apply (t : ExtensiveFormGame ι I A) (i : ι)
    (μ : MixedStrategy A i) (π : ∀ i, PureStrategy A i) (l : t.Leaf) :
    (μ.bind fun s => t.pureDistribution (Function.update π i s)) l =
      t.otherReach i (pureBehavior π) l * seqMass μ (t.trace i l) := by
  rw [PMF.bind_apply, seqMass_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [pureDistribution_update_apply]
  by_cases hs : Consistent s (t.trace i l)
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_comm]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero, mul_zero]

/-- Realization equivalence reduces to personal traces: a mixed and a behavior strategy of `i`
induce the same terminal-history law against all pure opponents once the realization
probability of every terminal personal trace equals its behavior probability. -/
theorem bind_pureDistribution_update_eq_behaviorDistribution (t : ExtensiveFormGame ι I A)
    (i : ι) (μ : MixedStrategy A i) (β : BehaviorStrategy A i)
    (hμβ : ∀ l : t.Leaf, seqMass μ (t.trace i l) = ownReach β (t.trace i l))
    (π : ∀ i, PureStrategy A i) :
    (μ.bind fun s => t.pureDistribution (Function.update π i s)) =
      t.behaviorDistribution (Function.update (pureBehavior π) i β) := by
  ext l
  rw [bind_pureDistribution_update_apply, behaviorDistribution_update_apply, hμβ]

end ExtensiveFormGame

end MathlibExt.GameTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecallOccurrence
public import MathlibExt.GameTheory.ExtensiveFormGame.LeafProbability
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.Probability.FiniteProbability

/-!
# The sequence-form best-response program

**One variable per distinct personal history.** For a player with perfect recall, feasible
nonnegative flows are exactly the realization probabilities of behavioral strategies. Against
fixed opponents, maximizing expected utility is a linear program in these flows. The index
set uses only sequences present in the tree, including paths having zero probability.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, Definitions 5.2.6 and 5.2.8–5.2.9, pp. 135–137, and (5.4)–(5.7),
p. 138. The source states the flow equivalence for games of perfect recall; the version
assuming only player $i$'s perfect recall is proved here. The fixed-opponent formulation allowing
chance moves and additional players is proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open Finset Convexity

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [DecidableEq ι]

private theorem past_root (t : ExtensiveFormGame ι I A) (i : ι) : t.ownPast i t.root = [] := by
  cases t <;> rfl

private theorem past_leaf (i : ι) : ∀ (t : ExtensiveFormGame ι I A) (l : t.Leaf),
    t.ownPast i (t.leafOccurrence l) = t.trace i l
  | .terminal _, _ => rfl
  | .chance _ next, ⟨a,l⟩ => past_leaf i (next a) l
  | .decision _ _ next, ⟨a,l⟩ => congrArg (_ ++ ·) (past_leaf i (next a) l)

private theorem past_extends [∀ j h, Nonempty (A j h)] (i : ι) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence),
      ∃ (l : t.Leaf) (q : List (OwnMove A i)), t.trace i l = t.ownPast i o ++ q
  | .terminal _, _ => ⟨PUnit.unit, [], rfl⟩
  | .chance law next, none => by
    obtain ⟨l⟩ := nonempty_leaf (chance law next)
    exact ⟨l, _, rfl⟩
  | .chance _ next, some ⟨a,o⟩ => by
    obtain ⟨l,q,h⟩ := past_extends i (next a) o
    exact ⟨⟨a,l⟩, q, h⟩
  | .decision j h next, none => by
    obtain ⟨l⟩ := nonempty_leaf (decision j h next)
    exact ⟨l, _, rfl⟩
  | .decision _ _ next, some ⟨a,o⟩ => by
    obtain ⟨l,q,he⟩ := past_extends i (next a) o
    exact ⟨⟨a,l⟩, q, by simp only [trace_decision, ownPast, he, List.append_assoc]⟩

private theorem exists_child_past {t : ExtensiveFormGame ι I A} {i : ι} {h : I i} {p}
    (ho : OccursAfter i h t p) (a : A i h) : ∃ o, t.ownPast i o = p ++ [⟨h,a⟩] := by
  induction ho with
  | here => exact ⟨some ⟨a, root _⟩, by simp [ownPast, past_root]⟩
  | @chance _ _ next b _ _ ih =>
    obtain ⟨o,he⟩ := ih
    exact ⟨some ⟨b,o⟩, he⟩
  | @decision _ _ next b _ _ ih =>
    obtain ⟨o,he⟩ := ih
    exact ⟨some ⟨b,o⟩, by simp [ownPast, he, List.append_assoc]⟩

variable [∀ j h, Fintype (A j h)] (t : ExtensiveFormGame ι I A) (i : ι)

/-- **Sequence coordinates.** A coordinate records the information sets visited and moves
chosen by player $i$ before a tree node. Multiple nodes with the same record use one variable.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, Definition 5.2.6, p. 135. -/
noncomputable def sequenceSet : Finset (List (OwnMove A i)) := by
  classical exact univ.image (t.ownPast i)

/-- **Linear coordinate bound.** For each player $i$, the number of realization variables is
at most the number of node occurrences, independently of how many complete plans $i$ has.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, pp. 137–138, for the linear representation size; the coordinate bound
using distinct personal histories is proved here. -/
theorem card_sequenceSet_le : (t.sequenceSet i).card ≤ Fintype.card t.Occurrence := by
  classical exact (card_image_le.trans_eq card_univ)

private theorem mem_sequences {s : List (OwnMove A i)} : s ∈ t.sequenceSet i ↔
    ∃ o, t.ownPast i o = s := by classical simp [sequenceSet]

/-- **Evaluation of a sequence vector.** Read the real variable indexed by $s$ when it occurs;
return zero for lists outside the coordinate set. Such lists add no variables to the program.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, Definitions 5.2.6 and 5.2.9, pp. 135, 137; zero extension is a
notational convention introduced here. -/
noncomputable def sequenceWeight (x : t.sequenceSet i → ℝ) (s : List (OwnMove A i)) : ℝ := by
  classical exact if hs : s ∈ t.sequenceSet i then x ⟨s,hs⟩ else 0

private theorem weight_mem (x : t.sequenceSet i → ℝ) {s} (hs : s ∈ t.sequenceSet i) :
    t.sequenceWeight i x s = x ⟨s,hs⟩ := by simp [sequenceWeight, hs]

/-- **Sequence-form feasibility.** The empty history has mass one. Every coordinate is
nonnegative. At an occurring information set $h$ with predecessor sequence $p$, the total on
its legal one-action extensions equals the mass on $p$.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, Definition 5.2.9, p. 137, and (5.5)–(5.7), p. 138. -/
def IsSequenceFlow (x : t.sequenceSet i → ℝ) : Prop :=
  t.sequenceWeight i x [] = 1 ∧ (∀ s, 0 ≤ x s) ∧ ∀ h p, OccursAfter i h t p →
    ∑ a, t.sequenceWeight i x (p ++ [⟨h,a⟩]) = t.sequenceWeight i x p

/-- **Realization vector.** At a sequence $s$, multiply the behavioral probabilities of the
player's moves in that sequence. Opponents and chance do not enter this product.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, Definition 5.2.8, p. 136. -/
noncomputable def sequenceVector (β : BehaviorStrategy A i) (s : t.sequenceSet i) : ℝ :=
  (ownReach β s.val).toReal

private theorem weight_vector (β : BehaviorStrategy A i) {s} (hs : s ∈ t.sequenceSet i) :
    t.sequenceWeight i (t.sequenceVector i β) s = (ownReach β s).toReal :=
  weight_mem t i _ hs

private theorem pred_mem {h p} (ho : OccursAfter i h t p) : p ∈ t.sequenceSet i := by
  obtain ⟨o, _, he⟩ := exists_occurrence_of_occursAfter ho
  exact (mem_sequences t i).2 ⟨o,he⟩

private theorem child_mem {h p} (ho : OccursAfter i h t p) (a : A i h) :
    p ++ [⟨h,a⟩] ∈ t.sequenceSet i := (mem_sequences t i).2 (exists_child_past ho a)

private theorem vector_feasible (β : BehaviorStrategy A i) :
    t.IsSequenceFlow i (t.sequenceVector i β) := by
  refine ⟨?_, fun _ => ENNReal.toReal_nonneg, fun h p ho => ?_⟩
  · rw [weight_vector _ _ _ ((mem_sequences t i).2 ⟨t.root, past_root t i⟩)]; simp
  · simp_rw [weight_vector _ _ _ (child_mem t i ho _), ownReach_append, ownReach_cons, ownReach_nil,
      mul_one, ENNReal.toReal_mul, ← mul_sum, Probability.FiniteProbability.sum_toReal_eq_one,
      mul_one, weight_vector _ _ _ (pred_mem t i ho)]

variable [∀ j h, Nonempty (A j h)]

/-- **Feasible flows are exactly behavioral realizations.** Suppose all action sets are finite and
nonempty and $i$ has perfect recall. A vector on the occurring sequences satisfies the linear
constraints exactly when some behavioral strategy has that realization vector.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, Definitions 5.2.8–5.2.9 and recovery of behavior, pp. 136–137,
for games of perfect recall. The version assuming only player $i$'s perfect recall is proved here.
-/
theorem isSequenceFlow_iff (hr : t.PerfectRecall i) (x : t.sequenceSet i → ℝ) :
    t.IsSequenceFlow i x ↔ ∃ β, t.sequenceVector i β = x := by
  classical
  refine ⟨fun ⟨hroot, hn, hf⟩ => ?_, fun ⟨β,he⟩ => he ▸ vector_feasible t i β⟩
  have localLaw (h : I i) : ∃ q : PMF (A i h), ∀ p, OccursAfter i h t p → ∀ a,
      t.sequenceWeight i x p * (q a).toReal = t.sequenceWeight i x (p ++ [⟨h,a⟩]) := by
    by_cases hex : ∃ p, OccursAfter i h t p
    · obtain ⟨p,hp⟩ := hex
      let w := fun a : A i h => t.sequenceWeight i x (p ++ [⟨h,a⟩])
      have hw (a) : 0 ≤ w a := by
        simpa only [w, weight_mem t i x (child_mem t i hp a)] using hn ⟨_, child_mem t i hp a⟩
      refine ⟨(StdSimplex.normalize w hw).toPMF, fun p' hp' a => ?_⟩
      have he : p' = p := (perfectRecall_iff_occursAfter.mp hr) h _ _ hp' hp
      subst p'
      change _ * _ = w a
      rw [← hf h p hp, StdSimplex.toPMF_apply,
        ENNReal.toReal_ofReal (StdSimplex.weights_nonneg _), StdSimplex.normalize_weights]
      change (∑ a, w a) * StdSimplex.normalizeWeights w a = w a
      rcases (sum_nonneg fun b _ => hw b).eq_or_lt with hz | hpos
      · rw [← hz, zero_mul, (sum_eq_zero_iff_of_nonneg fun b _ => hw b).mp hz.symm a (mem_univ a)]
      · rw [StdSimplex.normalizeWeights_of_pos hpos]; field_simp
    · exact ⟨PMF.pure (Classical.arbitrary _), fun p hp => (hex ⟨p,hp⟩).elim⟩
  choose β hβ using localLaw
  have realize (s : List (OwnMove A i)) (hs : s ∈ t.sequenceSet i) :
      (ownReach β s).toReal = t.sequenceWeight i x s := by
    induction s using List.reverseRecOn with
    | nil => simpa using hroot.symm
    | append_singleton p m ih =>
      obtain ⟨h,a⟩ := m
      obtain ⟨o,ho⟩ := (mem_sequences t i).mp hs
      obtain ⟨l,q,hl⟩ := past_extends i t o
      have occ : OccursAfter i h t p := occursAfter_of_trace_eq (l := l) (a := a)
        (by simpa [ho, List.append_assoc] using hl)
      simp only [ownReach_append, ownReach_cons, ownReach_nil, mul_one, ENNReal.toReal_mul,
        ih (pred_mem t i occ), hβ h p occ a]
  exact ⟨β, funext fun s => (realize s s.property).trans (weight_mem t i x s.property)⟩

open Classical in
/-- **Number of realization variables.** Let player $i$ have finitely many information sets and
every action set be finite and nonempty. Under perfect recall the empty history contributes one
coordinate. Each occurring information set $h$ contributes exactly one more coordinate per legal
action. Unused labels do not count, and repeated occurrences of one label do not add variables.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, pp. 137–138, for linear size; the exact count by occurring labels
and their legal actions is proved here. -/
theorem card_sequenceSet_eq [Fintype (I i)] (hr : t.PerfectRecall i) :
    (t.sequenceSet i).card = 1 + ∑ h : {h : I i // ∃ p, OccursAfter i h t p},
      Fintype.card (A i h.val) := by
  classical
  let H := {h : I i // ∃ p, OccursAfter i h t p}
  let U := Option (Σ h : H, A i h.val)
  have ep (h : H) : OccursAfter i h.val t (t.ownPrefix i h.val) := by
    obtain ⟨p,hp⟩ := h.property
    obtain ⟨l,q,a,he⟩ := exists_trace_eq_of_occursAfter hp
    rwa [hr.ownPrefix_eq he]
  let f : U → t.sequenceSet i
    | none => ⟨[], (mem_sequences t i).2 ⟨t.root, past_root t i⟩⟩
    | some ⟨h,a⟩ => ⟨_, child_mem t i (ep h) a⟩
  have inj : Function.Injective f := by
    rintro (_|⟨⟨h,h₁⟩,a⟩) (_|⟨⟨k,h₂⟩,b⟩) e
    · rfl
    all_goals have last := congrArg (fun s : t.sequenceSet i => s.val.getLast?) e
    all_goals simp only [f, List.getLast?_nil, List.getLast?_concat, reduceCtorEq,
      Option.some.injEq] at last
    obtain ⟨he,ha⟩ := Sigma.mk.inj last
    subst k
    cases eq_of_heq ha
    rfl
  have onto : Function.Surjective f := by
    rintro ⟨s,hs⟩
    obtain rfl | ⟨p,⟨h,a⟩,rfl⟩ := List.eq_nil_or_concat' s
    · exact ⟨none, rfl⟩
    · obtain ⟨o,ho⟩ := (mem_sequences t i).1 hs
      obtain ⟨l,q,hl⟩ := past_extends i t o
      have he : t.trace i l = p ++ ⟨h,a⟩ :: q := by simpa [ho] using hl
      have occ := occursAfter_of_trace_eq he
      refine ⟨some ⟨⟨h,p,occ⟩,a⟩, Subtype.ext ?_⟩
      exact congrArg (· ++ [⟨h,a⟩]) (hr.ownPrefix_eq he)
  have ec := Fintype.card_congr (Equiv.ofBijective f ⟨inj, onto⟩)
  simpa only [U, H, Fintype.card_option, Fintype.card_sigma, Fintype.card_coe, Nat.add_comm 1]
    using ec.symm

/-- **Fixed-opponent objective coefficient.** For a personal sequence $s$, collect the terminal
payoffs of player $i$ at leaves with that trace. Each payoff is weighted by the probability
factors due to chance and the other players, excluding $i$'s own actions.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, (5.4), p. 138, for the coefficient with the opponent held fixed;
the leaf-sum expression incorporating chance and any number of fixed opponents is given here. -/
noncomputable def sequenceCoefficient (σ : ∀ j, BehaviorStrategy A j)
    (s : t.sequenceSet i) : ℝ := by
  classical
  exact ∑ l ∈ univ.filter (fun l => t.trace i l = s.val),
    (t.otherReach i σ l).toReal * t.leafPayoff l i

omit [∀ j h, Nonempty (A j h)] in
private theorem payoff_as_objective (σ : ∀ j, BehaviorStrategy A j) (β : BehaviorStrategy A i) :
    t.expectedPayoff (t.behaviorDistribution (Function.update σ i β)) i =
      ∑ s, t.sequenceCoefficient i σ s * t.sequenceVector i β s := by
  classical
  let idx (l : t.Leaf) : t.sequenceSet i :=
    ⟨t.trace i l, (mem_sequences t i).2 ⟨t.leafOccurrence l, past_leaf i t l⟩⟩
  let c := fun l => (t.otherReach i σ l).toReal * t.leafPayoff l i
  calc _ = ∑ l, c l * t.sequenceVector i β (idx l) := by
          apply sum_congr rfl
          intro l _
          rw [behaviorDistribution_apply, reach_eq_otherReach_mul_ownReach i, Function.update_self,
            otherReach_congr i (fun j hj => Function.update_of_ne hj _ _), ENNReal.toReal_mul]
          change _ = (_ * _) * (ownReach β (t.trace i l)).toReal
          ring
    _ = _ := by
      rw [← sum_fiberwise univ idx (fun l => c l * t.sequenceVector i β (idx l))]
      apply sum_congr rfl
      intro s _
      have hf : univ.filter (fun l => idx l = s) = univ.filter (fun l => t.trace i l = s.val) := by
        ext; simp [idx, Subtype.ext_iff]
      rw [sequenceCoefficient, ← hf, sum_mul]
      exact sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]

/-- **Best responses by sequence form.** Assume finite nonempty action sets and perfect recall for
player $i$. Against fixed behavioral opponents, a strategy is a best response exactly when its
realization vector maximizes the linear objective over all nonnegative flows satisfying the root
and conservation equalities. The comparison is with every behavioral deviation.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §5.2.3, (5.4)–(5.7), p. 138, for two-player games of perfect recall; the
version assuming only player $i$'s perfect recall, with any number of fixed opponents and
chance-weighted coefficients, is proved here. -/
theorem bestResponse_iff_maximizes_sequenceFlow (hr : t.PerfectRecall i)
    (σ : ∀ j, BehaviorStrategy A j) (β : BehaviorStrategy A i) :
    (∀ δ, t.expectedPayoff (t.behaviorDistribution (Function.update σ i δ)) i ≤
      t.expectedPayoff (t.behaviorDistribution (Function.update σ i β)) i) ↔
      ∀ x, t.IsSequenceFlow i x → (∑ s, t.sequenceCoefficient i σ s * x s) ≤
        ∑ s, t.sequenceCoefficient i σ s * t.sequenceVector i β s := by
  simp only [payoff_as_objective]
  constructor
  · intro best x hx
    obtain ⟨δ,rfl⟩ := (t.isSequenceFlow_iff i hr x).mp hx
    exact best δ
  · exact fun best δ => best _ (vector_feasible t i δ)

end MathlibExt.GameTheory.ExtensiveFormGame

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.HOO
public import CSLibExt.MachineLearning.OptimisticOptimization.SmallSuboptimality
public import CSLibExt.MachineLearning.OptimisticOptimization.InteractionConcentration

/-!
# Plays below a suboptimal node by HOO

For hierarchical optimistic optimization (HOO) on a tree of coverings whose regions shrink
geometrically with constants `ν₁`, `ρ` and `ν₂`, with noisy evaluations whose mean-payoff function
`f` is weakly Lipschitz, a node `(h, i)` whose suboptimality `Δ_{h,i} = f* - sup_{P_{h,i}} f`
exceeds `ν₁ ρ^h` is played below at most `8 log n / (Δ_{h,i} - ν₁ ρ^h)² + 4` times in expectation
in the first `n ≥ 1` rounds (Bubeck, Munos, Stoltz and Szepesvári, Lemma 17). The bound is proved
here for tie-breaking rules given in advance, uniformly in these rules; the source's run, with a
fair coin at each tie, is treated in `HOORandomTies`.

## Main statements

* `HOO.integral_count_le`: the bound on the expected number of plays below the node, for given
  tie-breaking rules.
* `HOO.lt_uValue_or_exists_uValue_le`: the source's Lemma 14, a case study on the path of HOO.
* `HOO.measureReal_uValue_le_le`: the source's Lemma 15, optimal nodes are rarely underestimated.
* `HOO.measureReal_lt_uValue_le`: a strengthening of the source's Lemma 16, poor nodes are rarely
  overestimated once played often.

## Proof outline

Fix a path `(o_j)_j` of optimal nodes from the root, each a child of the previous one; it exists
as the region of a node is the union of those of its children. If round `t + 1` plays below
`(h, i)`, then the path of HOO leaves the optimal path at a child of the deepest `o_k` above
`(h, i)`, and as the B-values do not decrease along the path, either `f* < U_{h,i}(t)` or
`U_{o_j}(t) ≤ f*` for some `1 ≤ j ≤ t` (Lemma 14). The rounds playing below a node are selected
by the past, so the concentration of their rewards (`interaction_le_selectedSum_le`) bounds the
probability of each event: `t⁻³` for an optimal node and `t ≥ 1`, by the bound on the regions of
small suboptimality, and `t n⁻⁴` for `(h, i)` and `t ≤ n` after `u` plays, for an integer `u ≥ 1`
with `u ≥ 8 log n / (Δ_{h,i} - ν₁ ρ^h)²` (Lemmas 15 and 16). At most `u` rounds play below
`(h, i)` before `u` earlier rounds did, and summing the bounds over the other rounds gives the
result.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Appendix A.1, Lemmas 14–17.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory unitInterval

open scoped ENNReal

namespace Cslib.MachineLearning.OptimisticOptimization

namespace HOO

section Plays

variable (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2)

/-! ### A play below a node needs an overestimated node or an underestimated optimal node -/

section Path

variable {o : ℕ → Node 2} (ho0 : o 0 = Node.root)
  (hos : ∀ j, ∃ k : Fin 2, o (j + 1) = (o j).child k)
include ho0 hos

omit ho0 hos in
theorem fst_path (ho0 : o 0 = Node.root) (hos : ∀ j, ∃ k : Fin 2, o (j + 1) = (o j).child k)
    (j : ℕ) : (o j).1 = j := by
  induction j with
  | zero => rw [ho0]; rfl
  | succ j ih =>
    obtain ⟨k, hk⟩ := hos j
    rw [hk, Node.fst_child, ih]

/- Going down a path `o` from the root through children: if the B-value of `o j` for a finite set
`S` is at most a real number `c`, then the U-value of some `o j'` with `j' ≥ j` is at most `c`.
It is stated for every `m ≥ depth S + 1 - j`, the measure of the induction. -/
theorem exists_uValue_le_of_bValue_le (S : Finset (Node 2)) (u : Node 2 → EReal) (c : ℝ) :
    ∀ m j, depth (S : Set (Node 2)) + 1 - j ≤ m → bValue S u (o j) ≤ c →
      ∃ j', j ≤ j' ∧ u (o j') ≤ c := by
  intro m
  induction m with
  | zero =>
    intro j hj hB
    have hnot : o j ∉ S := fun h ↦ by
      have := le_depth_coe h
      rw [fst_path ho0 hos] at this
      omega
    rw [bValue_of_not_mem u hnot] at hB
    exact absurd hB (not_le.2 (EReal.coe_lt_top c))
  | succ m ih =>
    intro j hj hB
    by_cases hmem : o j ∈ S
    · rw [bValue_of_mem u hmem, min_le_iff] at hB
      rcases hB with hU | hmax
      · exact ⟨j, le_rfl, hU⟩
      · have hd := le_depth_coe hmem
        rw [fst_path ho0 hos] at hd
        obtain ⟨k, hk⟩ := hos j
        have hB' : bValue S u (o (j + 1)) ≤ c := by
          refine le_trans ?_ hmax
          rw [hk]
          fin_cases k
          · exact le_max_left _ _
          · exact le_max_right _ _
        obtain ⟨j', hj', hu⟩ := ih (j + 1) (by omega) hB'
        exact ⟨j', by omega, hu⟩
    · rw [bValue_of_not_mem u hmem] at hB
      exact absurd hB (not_le.2 (EReal.coe_lt_top c))

/- The case study of the source's Lemma 14. Let `o` be a path from the root through children and
`a` a node not on it. If HOO plays a descendant of `a` in round `t + 1`, then, with the U-values at
the end of round `t`, either `c < U_a(t)`, or `U_{o_j}(t) ≤ c` for some `1 ≤ j ≤ t`. -/
theorem lt_uValue_or_exists_uValue_le {t : ℕ} (y : Fin t → ℝ) {a : Node 2} (ha : a ≠ o a.1)
    (c : ℝ) (hb : IsDesc a (hooNode ν₁ ρ τ t y)) :
    (c : EReal) < uValue ν₁ ρ (nodes ν₁ ρ τ y) y a ∨
      ∃ j, 1 ≤ j ∧ j ≤ t ∧ uValue ν₁ ρ (nodes ν₁ ρ τ y) y (o j) ≤ c := by
  set S := tree (nodes ν₁ ρ τ y)
  set u := uValue ν₁ ρ (nodes ν₁ ρ τ y) y
  set B := hooBValue ν₁ ρ τ y
  have hbe : hooNode ν₁ ρ τ t y = descend (τ t) S B Node.root := hooNode_eq ν₁ ρ τ t y
  set b := hooNode ν₁ ρ τ t y
  by_cases hU : (c : EReal) < u a
  · exact Or.inl hU
  right
  rw [not_lt] at hU
  -- `a` is in `𝒯_t`, as otherwise its U-value would be `+∞`.
  have haS : a ∈ S := by
    by_contra haS
    have hc0 : count (nodes ν₁ ρ τ y) a = 0 := by
      by_contra h
      exact haS (mem_tree_of_count_ne_zero ν₁ ρ τ y h)
    have : u a = ⊤ := by simp [u, uValue, hc0]
    rw [this] at hU
    exact absurd hU (not_le.2 (EReal.coe_lt_top c))
  -- The deepest node `o k` of the path that is an ancestor of `a`.
  have hex : ∃ j, ¬IsDesc (o (j + 1)) a := ⟨a.1, fun h ↦ by
    have := depth_le_of_isDesc h
    rw [fst_path ho0 hos] at this
    omega⟩
  set k := Nat.find hex
  have hk : ¬IsDesc (o (k + 1)) a := Nat.find_spec hex
  have hka : IsDesc (o k) a := by
    rcases Nat.eq_zero_or_eq_succ_pred k with h0 | hs
    · rw [h0, ho0]
      exact isDesc_root a
    · have := Nat.find_min hex (show k.pred < k by omega)
      rw [not_not] at this
      rwa [show k.pred + 1 = k by omega] at this
  have hka' : o k ≠ a := fun e ↦ ha (by rw [← e, fst_path ho0 hos])
  have hkb : o k ≠ b := fun e ↦ hka' (isDesc_antisymm hka (e ▸ hb))
  have hkS : o k ∈ S := mem_of_isDesc_descend (τ t) S B Node.root (o k) (isDesc_root _)
    (hbe ▸ isDesc_trans hka hb) (hbe ▸ hkb)
  -- The descent moves from `o k` to the child of `o k` above `a`.
  obtain ⟨k', hk'⟩ := exists_child_isDesc hka hka'
  have hnext : (o k).child k' = nextChild (τ t) B (o k) :=
    eq_of_isDesc_of_isDesc (hbe ▸ isDesc_trans hk' hb)
      (isDesc_nextChild_descend (τ t) S B Node.root (o k) (isDesc_root _)
        (hbe ▸ isDesc_trans hka hb) hkS)
      (by rw [fst_nextChild, Node.fst_child])
  have h1 : B (o (k + 1)) ≤ B (nextChild (τ t) B (o k)) := by
    obtain ⟨k₁, hk₁⟩ := hos k
    refine le_trans ?_ (max_le_nextChild (τ t) B (o k))
    rw [hk₁]
    fin_cases k₁
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h2 : B (nextChild (τ t) B (o k)) ≤ B a := by
    rw [← hnext]
    exact bValue_le_of_isDesc_descend (τ t) S u Node.root _ a (isDesc_root _) hk' (hbe ▸ hb)
  have h3 : B a ≤ u a := by
    change bValue S u a ≤ u a
    rw [bValue_of_mem u haS]
    exact min_le_left _ _
  obtain ⟨j', hj', hu'⟩ := exists_uValue_le_of_bValue_le ho0 hos S u c _ (k + 1) le_rfl
    (h1.trans (h2.trans (h3.trans hU)))
  refine ⟨j', by omega, ?_, hu'⟩
  -- `o j'` has a play below it, of depth at most `t`.
  have hc : count (nodes ν₁ ρ τ y) (o j') ≠ 0 := by
    intro h0
    have : u (o j') = ⊤ := by simp [u, uValue, h0]
    rw [this] at hu'
    exact absurd hu' (not_le.2 (EReal.coe_lt_top c))
  obtain ⟨r, hr⟩ : ∃ r, IsDesc (o j') (nodes ν₁ ρ τ y r) := by
    by_contra hcon
    push Not at hcon
    exact hc (by simp [count, hcon])
  have h4 := depth_le_of_isDesc hr
  have h5 := fst_hooNode_le ν₁ ρ τ r (Fin.take r r.isLt.le y)
  rw [fst_path ho0 hos] at h4
  change j' ≤ (hooNode ν₁ ρ τ r (Fin.take r r.isLt.le y)).1 at h4
  omega

end Path

/-! ### Counting the plays below a node -/

section Counting

variable {n : ℕ} (d : Fin n → Prop) [DecidablePred d]

/- The rounds `r < m` satisfying `P`, counted in `Fin m` or in `Fin n`. -/
private theorem card_filter_castLE {m : ℕ} (hm : m ≤ n) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun r : Fin m ↦ P (Fin.castLE hm r)).card =
      (univ.filter fun r : Fin n ↦ (r : ℕ) < m ∧ P r).card := by
  refine Finset.card_bij (fun r _ ↦ Fin.castLE hm r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨by simp, hr⟩
  · intro r₁ _ r₂ _ h
    exact Fin.castLE_injective hm h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r, hr.1⟩, by simpa using hr.2, Fin.ext rfl⟩

/- The rounds `s` with `d s` and fewer than `u` earlier rounds with `d` are at most `u`. -/
private theorem card_filter_card_lt_le (u : ℕ) :
    (univ.filter fun s ↦ d s ∧ (univ.filter fun r ↦ r < s ∧ d r).card < u).card ≤ u := by
  set c : Fin n → ℕ := fun s ↦ (univ.filter fun r ↦ r < s ∧ d r).card
  have hmono : ∀ s s', d s → s < s' → c s < c s' := by
    intro s s' hs hss'
    apply Finset.card_lt_card
    refine ⟨fun r hr ↦ ?_, fun h ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr.1.trans hss', hr.2⟩
    · have := h (show s ∈ univ.filter fun r ↦ r < s' ∧ d r by simp [hss', hs])
      simp at this
  calc (univ.filter fun s ↦ d s ∧ c s < u).card ≤ (range u).card := by
        refine Finset.card_le_card_of_injOn c (fun s hs ↦ ?_) (fun s hs s' hs' h ↦ ?_)
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
          simpa using hs.2
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
          rcases lt_trichotomy s s' with h' | h' | h'
          · exact absurd h (hmono s s' hs.1 h').ne
          · exact h'
          · exact absurd h (hmono s' s hs'.1 h').ne'
    _ = u := card_range u

/- When `u` rounds satisfy `d`, each of them has fewer than `u` earlier rounds with `d`. -/
private theorem card_filter_lt_of_card_eq {u : ℕ} (hu : (univ.filter d).card = u) {s : Fin n}
    (hs : d s) : (univ.filter fun r ↦ r < s ∧ d r).card < u := by
  rw [← hu]
  apply Finset.card_lt_card
  refine ⟨fun r hr ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2
  · have := h (show s ∈ univ.filter d by simp [hs])
    simp at this

/- The rounds with `d` are at most `u` plus those with at least `u` earlier rounds with `d`. -/
private theorem card_filter_le_add (u : ℕ) :
    (univ.filter d).card ≤
      u + (univ.filter fun s ↦ d s ∧ u ≤ (univ.filter fun r ↦ r < s ∧ d r).card).card := by
  calc (univ.filter d).card
      ≤ ((univ.filter fun s ↦ d s ∧ (univ.filter fun r ↦ r < s ∧ d r).card < u) ∪
          (univ.filter fun s ↦ d s ∧ u ≤ (univ.filter fun r ↦ r < s ∧ d r).card)).card := by
        refine Finset.card_le_card fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hs ⊢
        rcases lt_or_ge (univ.filter fun r ↦ r < s ∧ d r).card u with h | h
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, h⟩
    _ ≤ _ := (Finset.card_union_le _ _).trans (by
        gcongr
        exact card_filter_card_lt_le d u)

end Counting

/-! ### The first plays below a node in a history -/

section Selection

variable {X : Type*} [MeasurableSpace X]

/- The histories of length `s` after which round `s + 1` plays a descendant of `a`, fewer than `u`
earlier rounds having done so: round `s + 1` is one of the first `u` plays below `a`. -/
def firstPlays (a : Node 2) (u s : ℕ) : Set (History X s) :=
  {η | IsDesc a (hooNode ν₁ ρ τ s (rewards η)) ∧ count (nodes ν₁ ρ τ (rewards η)) a < u}

/- The histories of length `s` after which round `s + 1` plays a descendant of `a`, at least `u`
earlier rounds having done so. -/
def laterPlays (a : Node 2) (u s : ℕ) : Set (History X s) :=
  {η | IsDesc a (hooNode ν₁ ρ τ s (rewards η)) ∧ u ≤ count (nodes ν₁ ρ τ (rewards η)) a}

theorem measurable_hooNode_nodes (s : ℕ) :
    Measurable fun η : History X s ↦ (hooNode ν₁ ρ τ s (rewards η), nodes ν₁ ρ τ (rewards η)) :=
  have hnodes : Measurable fun y : Fin s → ℝ ↦ nodes ν₁ ρ τ y :=
    measurable_pi_iff.2 fun r ↦ (measurable_hooNode ν₁ ρ τ r).comp
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  ((measurable_hooNode ν₁ ρ τ s).comp (measurable_rewards s)).prodMk
    (hnodes.comp (measurable_rewards s))

theorem measurableSet_firstPlays (a : Node 2) (u s : ℕ) :
    MeasurableSet (firstPlays (X := X) ν₁ ρ τ a u s) :=
  measurable_hooNode_nodes ν₁ ρ τ s (Set.to_countable
    {p : Node 2 × (Fin s → Node 2) | IsDesc a p.1 ∧ count p.2 a < u}).measurableSet

theorem measurableSet_laterPlays (a : Node 2) (u s : ℕ) :
    MeasurableSet (laterPlays (X := X) ν₁ ρ τ a u s) :=
  measurable_hooNode_nodes ν₁ ρ τ s (Set.to_countable
    {p : Node 2 × (Fin s → Node 2) | IsDesc a p.1 ∧ u ≤ count p.2 a}).measurableSet

omit [MeasurableSpace X] in
/- The number of plays below `a` in the first `s` rounds of a history. -/
theorem count_take {n : ℕ} (η : History X n) (a : Node 2) (s : Fin n) :
    count (nodes ν₁ ρ τ (rewards (Fin.take s s.isLt.le η))) a =
      (univ.filter fun r ↦ r < s ∧ IsDesc a (nodes ν₁ ρ τ (rewards η) r)).card := by
  have e : nodes ν₁ ρ τ (rewards (Fin.take s s.isLt.le η)) =
      fun r ↦ nodes ν₁ ρ τ (rewards η) (Fin.castLE s.isLt.le r) :=
    funext fun r ↦ nodes_take ν₁ ρ τ (rewards η) s.isLt.le r
  rw [count, e, card_filter_castLE s.isLt.le (fun r ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) r))]
  congr 1

omit [MeasurableSpace X] in
theorem mem_firstPlays_take {n : ℕ} (η : History X n) (a : Node 2) (u : ℕ) (s : Fin n) :
    Fin.take s s.isLt.le η ∈ firstPlays ν₁ ρ τ a u s ↔
      IsDesc a (nodes ν₁ ρ τ (rewards η) s) ∧
        (univ.filter fun r ↦ r < s ∧ IsDesc a (nodes ν₁ ρ τ (rewards η) r)).card < u := by
  rw [← count_take]
  rfl

omit [MeasurableSpace X] in
theorem mem_laterPlays_take {n : ℕ} (η : History X n) (a : Node 2) (u : ℕ) (s : Fin n) :
    Fin.take s s.isLt.le η ∈ laterPlays ν₁ ρ τ a u s ↔
      IsDesc a (nodes ν₁ ρ τ (rewards η) s) ∧
        u ≤ (univ.filter fun r ↦ r < s ∧ IsDesc a (nodes ν₁ ρ τ (rewards η) r)).card := by
  rw [← count_take]
  rfl

omit [MeasurableSpace X] in
/- At most `u` rounds are among the first `u` plays below `a`. -/
theorem selectedCount_firstPlays_le {n : ℕ} (η : History X n) (a : Node 2) (u : ℕ) :
    selectedCount (firstPlays ν₁ ρ τ a u) η ≤ u := by
  unfold selectedCount
  set d : Fin n → Prop := fun r ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) r)
  calc ∑ s : Fin n, (firstPlays ν₁ ρ τ a u s).indicator (fun _ ↦ (1 : ℝ)) (Fin.take s s.isLt.le η)
      = ∑ s : Fin n, if d s ∧ (univ.filter fun r ↦ r < s ∧ d r).card < u then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h : d s ∧ (univ.filter fun r ↦ r < s ∧ d r).card < u
        · rw [Set.indicator_of_mem ((mem_firstPlays_take ν₁ ρ τ η a u s).2 h),
            ite_eq_left_of_eq_true _ _ (eq_true h)]
        · rw [Set.indicator_of_notMem (fun h' ↦ h ((mem_firstPlays_take ν₁ ρ τ η a u s).1 h')),
            ite_eq_right_of_eq_false _ _ (eq_false h)]
    _ = ((univ.filter fun s ↦ d s ∧ (univ.filter fun r ↦ r < s ∧ d r).card < u).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ u := by exact_mod_cast card_filter_card_lt_le d u

/- When `u` rounds play below `a`, the first `u` plays below `a` are all of them. -/
theorem selectedSum_firstPlays_of_count_eq (ν : NoisyEvaluations X) {n : ℕ} (η : History X n)
    (a : Node 2) {u : ℕ} (hu : count (nodes ν₁ ρ τ (rewards η)) a = u) :
    selectedSum ν (firstPlays ν₁ ρ τ a u) η =
      ∑ s ∈ univ.filter fun s ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) s),
        (((η s).2 : ℝ) - meanPayoff ν (η s).1) := by
  unfold selectedSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : IsDesc a (nodes ν₁ ρ τ (rewards η) s)
  · rw [Set.indicator_of_mem ((mem_firstPlays_take ν₁ ρ τ η a u s).2
      ⟨hs, card_filter_lt_of_card_eq _ hu hs⟩), ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]
  · rw [Set.indicator_of_notMem (fun h ↦ hs ((mem_firstPlays_take ν₁ ρ τ η a u s).1 h).1),
      ite_eq_right_of_eq_false _ _ (eq_false hs), zero_mul]

omit [MeasurableSpace X] in
/- When some round plays below `a`, the sum of the rewards below `a` is the number of plays below
`a` times their average. -/
theorem sum_rewards_eq_count_mul_mean {n : ℕ} (η : History X n) (a : Node 2)
    (h : count (nodes ν₁ ρ τ (rewards η)) a ≠ 0) :
    ∑ s ∈ univ.filter fun s ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) s), ((η s).2 : ℝ) =
      count (nodes ν₁ ρ τ (rewards η)) a * mean (nodes ν₁ ρ τ (rewards η)) (rewards η) a := by
  unfold mean
  rw [mul_div_cancel₀ _ (by exact_mod_cast h)]
  rfl


/-! ### Bounding the plays below a node -/

omit [MeasurableSpace X] in
/- The plays below `a` are at most `u` plus the rounds that play below `a` after at least `u`
earlier rounds did. -/
theorem count_le_add_sum_laterPlays {n : ℕ} (η : History X n) (a : Node 2) (u : ℕ) :
    (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) ≤ u + ∑ s : Fin n,
      ((fun η : History X n ↦ Fin.take s s.isLt.le η) ⁻¹' laterPlays ν₁ ρ τ a u s).indicator
        (fun _ ↦ (1 : ℝ)) η := by
  set d : Fin n → Prop := fun r ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) r)
  have e : ∑ s : Fin n, ((fun η : History X n ↦ Fin.take s s.isLt.le η) ⁻¹'
      laterPlays ν₁ ρ τ a u s).indicator (fun _ ↦ (1 : ℝ)) η =
      ((univ.filter fun s ↦ d s ∧ u ≤ (univ.filter fun r ↦ r < s ∧ d r).card).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : d s ∧ u ≤ (univ.filter fun r ↦ r < s ∧ d r).card
    · rw [Set.indicator_of_mem (show η ∈ (fun η : History X n ↦ Fin.take s s.isLt.le η) ⁻¹'
        laterPlays ν₁ ρ τ a u s from (mem_laterPlays_take ν₁ ρ τ η a u s).2 h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [Set.indicator_of_notMem (show η ∉ (fun η : History X n ↦ Fin.take s s.isLt.le η) ⁻¹'
        laterPlays ν₁ ρ τ a u s from fun h' ↦ h ((mem_laterPlays_take ν₁ ρ τ η a u s).1 h')),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  rw [e]
  exact_mod_cast card_filter_le_add d u

end Selection


/- `∑_{s=1}^m 1 / s² ≤ 2 - 1 / m` for `m ≥ 1`. -/
private theorem sum_range_one_div_sq_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ s ∈ range m, 1 / ((s : ℝ) + 1) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / m - 1 / ((m : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    linarith

/-! ### Optimal nodes are rarely underestimated, poor nodes rarely overestimated -/

private theorem exp_neg_four_mul_log {m : ℝ} (hm : 0 < m) :
    Real.exp (-(4 * Real.log m)) = 1 / m ^ 4 := by
  rw [Real.exp_neg, show 4 * Real.log m = Real.log (m ^ 4) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity), one_div]

section Concentration

variable {X : Type*} [MeasurableSpace X] {T : TreeOfCoverings X} (κ : PointKernels T)
  {ν : NoisyEvaluations X} {π : Strategy X} (hπ : ∀ t η, π.kernel t η = hoo T ν₁ ρ τ κ t η)
include hπ

/- In the interaction of HOO, with point kernels `κ`, with noisy evaluations, almost surely the
point of each round lies in the region of the node played. -/
theorem interaction_point_notMem_region {n : ℕ} (s : Fin n) :
    interaction ν π n {η | (η s).1 ∉
      T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2} = 0 := by
  set g : History X s → Node 2 := fun η' ↦ hooNode ν₁ ρ τ s (rewards η')
  have hg : Measurable g := (measurable_hooNode ν₁ ρ τ s).comp (measurable_rewards s)
  set A : Set (History X s × X) := {p | p.2 ∉ T.region (g p.1).1 (g p.1).2}
  have hA : MeasurableSet A := by
    have e : A = ⋃ b : Node 2, (g ⁻¹' {b}) ×ˢ (T.region b.1 b.2)ᶜ := by
      ext p
      constructor
      · intro hp
        exact Set.mem_iUnion.2 ⟨g p.1, rfl, hp⟩
      · intro hp
        obtain ⟨b, hb, hb'⟩ := Set.mem_iUnion.1 hp
        have hb₁ : g p.1 = b := hb
        change p.2 ∉ T.region (g p.1).1 (g p.1).2
        rw [hb₁]
        exact hb'
    rw [e]
    exact MeasurableSet.iUnion fun b ↦
      (hg (measurableSet_singleton b)).prod (T.measurableSet_region _ _).compl
  have hset : {η : History X n | (η s).1 ∉
      T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2} =
      (fun η ↦ (Fin.take s s.isLt.le η, (η s).1)) ⁻¹' A := rfl
  rw [hset, ← Measure.map_apply (History.measurable_take_point s) hA,
    map_take_point_interaction, Measure.compProd_apply hA]
  have h0 : ∀ η' : History X s, π.kernel s η' (Prod.mk η' ⁻¹' A) = 0 := fun η' ↦ by
    have e : Prod.mk η' ⁻¹' A = (T.region (g η').1 (g η').2)ᶜ := rfl
    rw [e, prob_compl_eq_zero_iff (T.measurableSet_region _ _), hπ]
    exact hoo_region T ν₁ ρ τ κ s η'
  simp [h0]

/- The source's Lemma 15: an optimal node is rarely underestimated. In the interaction of HOO, with
point kernels `κ`, with noisy evaluations, if every point `x` of the region of `o` has
`f* - ν₁ ρ^h ≤ f(x)`, where `h` is the depth of `o`, then `ℙ(U_o(t) ≤ f*) ≤ t⁻³` for `t ≥ 1`. -/
theorem measureReal_uValue_le_le {o : Node 2} {fstar : ℝ}
    (hreg : ∀ x ∈ T.region o.1 o.2, fstar - ν₁ * ρ ^ (o.1 : ℝ) ≤ meanPayoff ν x) {t : ℕ}
    (ht : 1 ≤ t) :
    (interaction ν π t).real
        {η | uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) o ≤ fstar} ≤
      1 / (t : ℝ) ^ 3 := by
  set N : Set (History X t) := ⋃ s : Fin t, {η | (η s).1 ∉
    T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2}
  have hN : interaction ν π t N = 0 :=
    measure_iUnion_null fun s ↦ interaction_point_notMem_region ν₁ ρ τ κ hπ s
  set F : ℕ → Set (History X t) := fun u ↦
    {η | selectedSum ν (firstPlays ν₁ ρ τ o u) η ≤ -Real.sqrt (2 * u * Real.log t)}
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have hsub : {η | uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) o ≤ fstar} ⊆
      N ∪ ⋃ u ∈ Finset.Icc 1 t, F u := by
    intro η hη
    by_cases hηN : η ∈ N
    · exact Or.inl hηN
    right
    have hgood : ∀ s : Fin t, (η s).1 ∈
        T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2 := by
      intro s
      by_contra h
      exact hηN (Set.mem_iUnion.2 ⟨s, h⟩)
    have hη' : uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) o ≤ fstar := hη
    set u := count (nodes ν₁ ρ τ (rewards η)) o with hu_def
    have hu0 : u ≠ 0 := by
      intro h0
      rw [uValue, ite_eq_left_of_eq_true _ _ (eq_true h0)] at hη'
      exact absurd hη' (not_le.2 (EReal.coe_lt_top _))
    have hut : u ≤ t := (Finset.card_filter_le _ _).trans (by simp)
    refine Set.mem_iUnion₂.2 ⟨u, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hu0, hut⟩, ?_⟩
    rw [uValue, ite_eq_right_of_eq_false _ _ (eq_false hu0)] at hη'
    have hU := EReal.coe_le_coe_iff.1 hη'
    have hr : Real.rpow ρ o.1 = ρ ^ (o.1 : ℝ) := rfl
    rw [hr, show Real.rpow (2 * Real.log t / u) (1 / 2) = Real.sqrt (2 * Real.log t / u) from
      (Real.sqrt_eq_rpow _).symm] at hU
    have hu' : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hu0
    have hsq : (u : ℝ) * Real.sqrt (2 * Real.log t / u) = Real.sqrt (2 * u * Real.log t) := by
      rw [show 2 * (u : ℝ) * Real.log t = u ^ 2 * (2 * Real.log t / u) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu'.le]
    have hf : (u : ℝ) * (fstar - ν₁ * ρ ^ (o.1 : ℝ)) ≤
        ∑ s ∈ univ.filter fun s ↦ IsDesc o (nodes ν₁ ρ τ (rewards η) s),
          meanPayoff ν (η s).1 := by
      have hcard : (univ.filter fun s ↦ IsDesc o (nodes ν₁ ρ τ (rewards η) s)).card = u := rfl
      calc (u : ℝ) * (fstar - ν₁ * ρ ^ (o.1 : ℝ))
          = ∑ s ∈ univ.filter fun s ↦ IsDesc o (nodes ν₁ ρ τ (rewards η) s),
              (fstar - ν₁ * ρ ^ (o.1 : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun s hs ↦ hreg _
            (T.region_subset_of_isDescendant (Finset.mem_filter.1 hs).2 (hgood s))
    change selectedSum ν (firstPlays ν₁ ρ τ o u) η ≤ -Real.sqrt (2 * u * Real.log t)
    rw [selectedSum_firstPlays_of_count_eq ν₁ ρ τ ν η o hu_def.symm, Finset.sum_sub_distrib,
      sum_rewards_eq_count_mul_mean ν₁ ρ τ η o hu0, ← hsq]
    have := mul_le_mul_of_nonneg_left hU hu'.le
    nlinarith
  have hF : ∀ u ∈ Finset.Icc 1 t, (interaction ν π t).real (F u) ≤ 1 / (t : ℝ) ^ 4 := by
    intro u hu
    have hu' : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Icc.1 hu).1
    have hb := interaction_selectedSum_le_neg_le (ν := ν) (n := t) π
      (measurableSet_firstPlays ν₁ ρ τ o u) hu'
      (fun η ↦ selectedCount_firstPlays_le ν₁ ρ τ η o u)
      (Real.sqrt_nonneg (2 * u * Real.log t))
    have he : Real.exp (-(2 * Real.sqrt (2 * u * Real.log t) ^ 2 / u)) = 1 / (t : ℝ) ^ 4 := by
      rw [Real.sq_sqrt (by positivity),
        show 2 * (2 * (u : ℝ) * Real.log t) / u = 4 * Real.log t by field_simp; ring]
      exact exp_neg_four_mul_log ht'
    rw [he] at hb
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  calc (interaction ν π t).real
        {η | uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) o ≤ fstar}
      ≤ (interaction ν π t).real (N ∪ ⋃ u ∈ Finset.Icc 1 t, F u) := measureReal_mono hsub
    _ ≤ (interaction ν π t).real N + (interaction ν π t).real (⋃ u ∈ Finset.Icc 1 t, F u) :=
        measureReal_union_le _ _
    _ ≤ 0 + ∑ u ∈ Finset.Icc 1 t, 1 / (t : ℝ) ^ 4 := by
        gcongr
        · simp [measureReal_def, hN]
        · exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hF)
    _ = 1 / (t : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        field_simp
        ring

/- A strengthening of the source's Lemma 16: a poor node is rarely overestimated once played often.
In the interaction of HOO, with point kernels `κ`, with noisy evaluations, let `a` be a node of
depth `h` such that `f(x) ≤ f* - Δ` on its region, with `ν₁ ρ^h < Δ`, and let `u ≥ 1` with
`8 log n / (Δ - ν₁ ρ^h)² ≤ u`. Then `ℙ(f* < U_a(t) and T_a(t) ≥ u) ≤ t n⁻⁴` for `t ≤ n`. -/
theorem measureReal_lt_uValue_le {a : Node 2} {fstar Δ : ℝ}
    (hreg : ∀ x ∈ T.region a.1 a.2, meanPayoff ν x ≤ fstar - Δ) (hΔ : ν₁ * ρ ^ (a.1 : ℝ) < Δ)
    {n u t : ℕ} (hu1 : 1 ≤ u) (hu : 8 * Real.log n / (Δ - ν₁ * ρ ^ (a.1 : ℝ)) ^ 2 ≤ u)
    (htn : t ≤ n) :
    (interaction ν π t).real
        {η | (fstar : EReal) < uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) a ∧
          u ≤ count (nodes ν₁ ρ τ (rewards η)) a} ≤ t / (n : ℝ) ^ 4 := by
  set r := ν₁ * ρ ^ (a.1 : ℝ)
  set D := Δ - r
  have hD : 0 < D := by simp only [D]; linarith
  set N : Set (History X t) := ⋃ s : Fin t, {η | (η s).1 ∉
    T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2}
  have hN : interaction ν π t N = 0 :=
    measure_iUnion_null fun s ↦ interaction_point_notMem_region ν₁ ρ τ κ hπ s
  set F : ℕ → Set (History X t) := fun v ↦
    {η | v * D / 2 ≤ selectedSum ν (firstPlays ν₁ ρ τ a v) η}
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu1
  have h8 : 8 * Real.log n ≤ u * D ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hu
  have hsub : {η | (fstar : EReal) < uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) a ∧
      u ≤ count (nodes ν₁ ρ τ (rewards η)) a} ⊆ N ∪ ⋃ v ∈ Finset.Icc u t, F v := by
    rintro η ⟨hη, hcu⟩
    by_cases hηN : η ∈ N
    · exact Or.inl hηN
    right
    have hgood : ∀ s : Fin t, (η s).1 ∈
        T.region (nodes ν₁ ρ τ (rewards η) s).1 (nodes ν₁ ρ τ (rewards η) s).2 := by
      intro s
      by_contra h
      exact hηN (Set.mem_iUnion.2 ⟨s, h⟩)
    set v := count (nodes ν₁ ρ τ (rewards η)) a with hv_def
    have hv0 : v ≠ 0 := by omega
    have hvt : v ≤ t := (Finset.card_filter_le _ _).trans (by simp)
    refine Set.mem_iUnion₂.2 ⟨v, Finset.mem_Icc.2 ⟨hcu, hvt⟩, ?_⟩
    rw [uValue, ite_eq_right_of_eq_false _ _ (eq_false hv0)] at hη
    have hU := EReal.coe_lt_coe_iff.1 hη
    have hr : Real.rpow ρ a.1 = ρ ^ (a.1 : ℝ) := rfl
    rw [hr, show Real.rpow (2 * Real.log t / v) (1 / 2) = Real.sqrt (2 * Real.log t / v) from
      (Real.sqrt_eq_rpow _).symm] at hU
    have hv' : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero hv0
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hv0).trans hvt
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog : Real.log t ≤ Real.log n :=
      Real.log_le_log (by linarith) (by exact_mod_cast htn)
    have hsqrt : Real.sqrt (2 * Real.log t / v) ≤ D / 2 := by
      have h1 : 2 * Real.log t / v ≤ 2 * Real.log t / u :=
        div_le_div_of_nonneg_left (by positivity) hu' (by exact_mod_cast hcu)
      have h2 : 2 * Real.log t / u ≤ (D / 2) ^ 2 := by
        rw [div_le_iff₀ hu']
        nlinarith
      calc Real.sqrt (2 * Real.log t / v) ≤ Real.sqrt ((D / 2) ^ 2) :=
            Real.sqrt_le_sqrt (h1.trans h2)
        _ = D / 2 := Real.sqrt_sq (by positivity)
    have hf : ∑ s ∈ univ.filter fun s ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) s),
          meanPayoff ν (η s).1 ≤ (v : ℝ) * (fstar - Δ) := by
      have hcard : (univ.filter fun s ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) s)).card = v := rfl
      calc ∑ s ∈ univ.filter fun s ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) s), meanPayoff ν (η s).1
          ≤ ∑ s ∈ univ.filter fun s ↦ IsDesc a (nodes ν₁ ρ τ (rewards η) s), (fstar - Δ) :=
            Finset.sum_le_sum fun s hs ↦ hreg _
              (T.region_subset_of_isDescendant (Finset.mem_filter.1 hs).2 (hgood s))
        _ = (v : ℝ) * (fstar - Δ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    change (v : ℝ) * D / 2 ≤ selectedSum ν (firstPlays ν₁ ρ τ a v) η
    rw [selectedSum_firstPlays_of_count_eq ν₁ ρ τ ν η a hv_def.symm, Finset.sum_sub_distrib,
      sum_rewards_eq_count_mul_mean ν₁ ρ τ η a hv0]
    have hm : fstar - r - D / 2 < mean (nodes ν₁ ρ τ (rewards η)) (rewards η) a := by linarith
    have := mul_le_mul_of_nonneg_left hm.le hv'.le
    simp only [D] at this ⊢
    nlinarith
  have hF : ∀ v ∈ Finset.Icc u t, (interaction ν π t).real (F v) ≤ 1 / (n : ℝ) ^ 4 := by
    intro v hv
    have huv : u ≤ v := (Finset.mem_Icc.1 hv).1
    have hv' : (0 : ℝ) < v := by exact_mod_cast hu1.trans huv
    have hn : (0 : ℝ) < n := by
      exact_mod_cast (hu1.trans huv).trans ((Finset.mem_Icc.1 hv).2.trans htn)
    have hb := interaction_le_selectedSum_le (ν := ν) (n := t) π
      (measurableSet_firstPlays ν₁ ρ τ a v) hv'
      (fun η ↦ selectedCount_firstPlays_le ν₁ ρ τ η a v)
      (show 0 ≤ (v : ℝ) * D / 2 by positivity)
    have he : Real.exp (-(2 * ((v : ℝ) * D / 2) ^ 2 / v)) ≤ 1 / (n : ℝ) ^ 4 := by
      rw [← exp_neg_four_mul_log hn]
      refine Real.exp_le_exp.2 ?_
      have : 2 * ((v : ℝ) * D / 2) ^ 2 / v = v * D ^ 2 / 2 := by field_simp
      rw [this]
      have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
      nlinarith [sq_nonneg D]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hb.trans (ENNReal.ofReal_le_ofReal he))
  calc (interaction ν π t).real
        {η | (fstar : EReal) < uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) a ∧
          u ≤ count (nodes ν₁ ρ τ (rewards η)) a}
      ≤ (interaction ν π t).real (N ∪ ⋃ v ∈ Finset.Icc u t, F v) := measureReal_mono hsub
    _ ≤ (interaction ν π t).real N + (interaction ν π t).real (⋃ v ∈ Finset.Icc u t, F v) :=
        measureReal_union_le _ _
    _ ≤ 0 + ∑ v ∈ Finset.Icc u t, 1 / (n : ℝ) ^ 4 := by
        gcongr
        · simp [measureReal_def, hN]
        · exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hF)
    _ ≤ t / (n : ℝ) ^ 4 := by
        rw [zero_add, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_one_div (t : ℝ)]
        gcongr
        exact_mod_cast (show t + 1 - u ≤ t by omega)


/- The source's Lemma 14 with Lemmas 15 and 16. In the interaction of HOO, with point kernels `κ`,
with noisy evaluations, let `o` be a path from the root through children, with `f* - ν₁ ρ^j ≤ f` on
the region of `o_j` for every `j`, and let `a` be a node not on it, of depth `h`, such that
`f(x) ≤ f* - Δ` on its region, with `ν₁ ρ^h < Δ`. Let `u ≥ 1` with `8 log n / (Δ - ν₁ ρ^h)² ≤ u`.
Then, for `s ≤ n`, the probability that round `s + 1` plays below `a` after at least `u` earlier
rounds did is at most `n⁻³ + s⁻²`, and `0` if `s = 0`. -/
theorem measureReal_laterPlays_le {o : ℕ → Node 2} (ho0 : o 0 = Node.root)
    (hos : ∀ j, ∃ k : Fin 2, o (j + 1) = (o j).child k) {fstar : ℝ}
    (hopt : ∀ j, ∀ x ∈ T.region (o j).1 (o j).2,
      fstar - ν₁ * ρ ^ ((o j).1 : ℝ) ≤ meanPayoff ν x)
    {a : Node 2} (ha : a ≠ o a.1) {Δ : ℝ}
    (hreg : ∀ x ∈ T.region a.1 a.2, meanPayoff ν x ≤ fstar - Δ) (hΔ : ν₁ * ρ ^ (a.1 : ℝ) < Δ)
    {n u : ℕ} (hu1 : 1 ≤ u) (hu : 8 * Real.log n / (Δ - ν₁ * ρ ^ (a.1 : ℝ)) ^ 2 ≤ u)
    {s : ℕ} (hs : s ≤ n) :
    (interaction ν π s).real (laterPlays ν₁ ρ τ a u s) ≤
      if s = 0 then 0 else 1 / (n : ℝ) ^ 3 + 1 / (s : ℝ) ^ 2 := by
  rcases lt_or_ge s u with hsu | hsu
  · -- Fewer than `u` rounds have been played.
    have hempty : laterPlays (X := X) ν₁ ρ τ a u s = ∅ := by
      ext η
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h⟩
      have : count (nodes ν₁ ρ τ (rewards η)) a ≤ s :=
        (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [hempty, measureReal_empty]
    split_ifs <;> positivity
  have hs0 : s ≠ 0 := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs0)]
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hs1.trans hs
  set A : Set (History X s) := {η | (fstar : EReal) <
    uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) a ∧ u ≤ count (nodes ν₁ ρ τ (rewards η)) a}
  set B : ℕ → Set (History X s) := fun j ↦
    {η | uValue ν₁ ρ (nodes ν₁ ρ τ (rewards η)) (rewards η) (o j) ≤ fstar}
  have hsub : laterPlays ν₁ ρ τ a u s ⊆ A ∪ ⋃ j ∈ Finset.Icc 1 s, B j := by
    rintro η ⟨hb, hcu⟩
    rcases lt_uValue_or_exists_uValue_le ν₁ ρ τ ho0 hos (rewards η) ha fstar hb with
      h | ⟨j, hj1, hjs, hj⟩
    · exact Or.inl ⟨h, hcu⟩
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hjs⟩, hj⟩)
  have hA : (interaction ν π s).real A ≤ 1 / (n : ℝ) ^ 3 := by
    refine (measureReal_lt_uValue_le ν₁ ρ τ κ hπ hreg hΔ hu1 hu hs).trans ?_
    rw [show (1 : ℝ) / n ^ 3 = n / n ^ 4 by field_simp]
    gcongr
  have hB : ∀ j ∈ Finset.Icc 1 s, (interaction ν π s).real (B j) ≤ 1 / (s : ℝ) ^ 3 :=
    fun j _ ↦ measureReal_uValue_le_le ν₁ ρ τ κ hπ (hopt j) hs1
  calc (interaction ν π s).real (laterPlays ν₁ ρ τ a u s)
      ≤ (interaction ν π s).real (A ∪ ⋃ j ∈ Finset.Icc 1 s, B j) := measureReal_mono hsub
    _ ≤ (interaction ν π s).real A + (interaction ν π s).real (⋃ j ∈ Finset.Icc 1 s, B j) :=
        measureReal_union_le _ _
    _ ≤ 1 / (n : ℝ) ^ 3 + ∑ j ∈ Finset.Icc 1 s, 1 / (s : ℝ) ^ 3 := by
        gcongr
        exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hB)
    _ = 1 / (n : ℝ) ^ 3 + 1 / (s : ℝ) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        field_simp

end Concentration

end Plays

/-! ### Plays below a suboptimal node -/

/- `∑_{s < n} b_s ≤ 3` for `n ≥ 2` and the bounds `b_0 = 0` and `b_s = n⁻³ + s⁻²` of the rounds. -/
private theorem sum_ite_le_three {n : ℕ} (hn : 2 ≤ n) :
    ∑ s : Fin n, (if (s : ℕ) = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 3 + 1 / (s : ℝ) ^ 2) ≤ 3 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun s ↦ if s = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 3 + 1 / (s : ℝ) ^ 2) n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Finset.sum_range_succ']
  have e : ∀ s ∈ range m, (if s + 1 = 0 then (0 : ℝ) else
      1 / ((m + 1 : ℕ) : ℝ) ^ 3 + 1 / ((s + 1 : ℕ) : ℝ) ^ 2) =
      1 / ((m + 1 : ℕ) : ℝ) ^ 3 + 1 / ((s : ℝ) + 1) ^ 2 := by
    intro s _
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero s))]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ite_eq_left_of_eq_true _ _ (eq_true rfl), add_zero]
  have h2 := sum_range_one_div_sq_le hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ) ^ 3) ≤ 1 := by
    push_cast
    rw [mul_one_div, div_le_one (by positivity)]
    calc (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      _ = ((m : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 : 0 < 1 / (m : ℝ) := by positivity
  linarith

section Main

variable {X : Type*} [MeasurableSpace X]

/- The regions of the children of a node have the region of the node as their union. -/
private theorem region_child_union (T : TreeOfCoverings X) (b : Node 2) :
    T.region (b.child 0).1 (b.child 0).2 ∪ T.region (b.child 1).1 (b.child 1).2 =
      T.region b.1 b.2 := by
  have e0 : (b.child 0).2 = (⟨2 * b.2, TreeOfCoverings.two_mul_lt b.2⟩ : Fin (2 ^ (b.1 + 1))) :=
    Fin.ext (by simp [Node.child])
  have e1 : (b.child 1).2 =
      (⟨2 * b.2 + 1, TreeOfCoverings.two_mul_add_one_lt b.2⟩ : Fin (2 ^ (b.1 + 1))) :=
    Fin.ext (by simp [Node.child])
  rw [← T.union_children b.1 b.2]
  exact congrArg₂ (· ∪ ·) (congrArg (T.region (b.1 + 1)) e0) (congrArg (T.region (b.1 + 1)) e1)

/-- **Plays below a suboptimal node by HOO with given tie-breaking rules.** Let $(P_{h,i})$ be a
tree of coverings of a measurable space $\mathcal X$ and $\ell$ a dissimilarity such that the
regions shrink geometrically with constants $\nu_1$, $\rho$, $\nu_2$, and let the mean-payoff
function $f$ of a Markov kernel from $\mathcal X$ to $[0, 1]$ be weakly Lipschitz with respect to
$\ell$, with $f^* = \sup_{\mathcal X} f$. Consider a run of HOO with parameters $\nu_1$ and
$\rho$ and with a tie-breaking rule given for each round, and let
$\Delta_{h,i} = f^* - \sup_{P_{h,i}} f$. For every node $(h, i)$ with
$\Delta_{h,i} > \nu_1 \rho^h$ and every $n \ge 1$, the expected number of rounds $t \le n$ in
which HOO plays a descendant of $(h, i)$ satisfies

$$
\mathbb E[T_{h,i}(n)] \le \frac{8 \log n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4.
$$

The run is the interaction (`interaction`) of the noisy evaluations given by the Markov kernel
`ν` with a strategy `π` whose kernels are those of HOO (`hoo`, a strategy by
`exists_strategy_kernel_eq_hoo`), for any point kernels `κ` and any tie-breaking rule `τ`, and
`T_{h,i}(n)` is the number of plays below `(h, i)` (`count`) among the nodes
`nodes ν₁ ρ τ (rewards η)` that HOO plays in the first `n` rounds of a history `η`. The
tie-breaking rules are given in advance, a child at each node in each round. The source breaks ties
with a fair coin at each tie, and its run has another law: in the first round, each child of the
root has expected count `1/2` in the source's run and `0` or `1` with given rules. The bound for
the source's run is `integral_count_coinRun_le` (in `HOORandomTies`), which follows from this one,
as this one holds for all tie-breaking rules. As in `ShrinksGeometrically`, $\rho^h$ is the real
power `ρ ^ (h : ℝ)`, and `log` is the natural logarithm. The source takes $\nu_1 > 0$,
$0 < \rho < 1$ and $\nu_2 > 0$; the statement holds for all real constants. The space is
nonempty, as its regions are. Rounds and indices are counted from `0`, as for `hoo`: the source's
node $(h, i)$ is the node `(h, i - 1)` of `Node 2`.

The source states: "Under Assumptions A1 and A2, for all suboptimal nodes $(h, i)$ with
$\Delta_{h,i} > \nu_1 \rho^h$, we have, for all $n \ge 1$,
$\mathbb E[T_{h,i}(n)] \le \frac{8 \ln n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4$" (Lemma 17,
p. 1681), and proves it from its Lemmas 14, 15 and 16 (pp. 1678–1681). The proof here departs from
that proof as follows. The B- and U-values that choose the node of round $t$ are those at the
end of round $t - 1$; the source writes them at time $t$, and this is corrected here. The source's
Lemma 16 bounds the probability that $U_{h,i}(t) > f^*$ and $T_{h,i}(t) > u$, with a union bound
over the values $u + 1, \dots, t$ of $T_{h,i}(t)$. The values at the end of round $t$ need the
larger event with $T_{h,i}(t) \ge u$; the version here bounds it, a strengthening of the source's
Lemma 16, with a union bound over $u, \dots, t$, which has at most $t$ terms as $u \ge 1$, so the
bound $t n^{-4}$ is unchanged. For $n = 1$, the source's
$u = \lceil 8 \ln n / (\Delta_{h,i} - \nu_1 \rho^h)^2 \rceil$ is $0$, outside its Lemma 16, which
asks $u \ge 1$; the bound holds there as there is at most one play, and this case is treated
apart. The concentration of the rewards below a node is proved by integrating the rewards round by
round in the construction of the interaction (`lintegral_exp_selectedSum_le_one`), where the source
uses optional skipping and the Hoeffding–Azuma inequality.

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Appendix A.1, Lemma 17 and its proof (pp. 1678–1682). -/
theorem integral_count_le [Nonempty X] {T : TreeOfCoverings X} {ℓ : Dissimilarity X}
    {ν₁ ρ ν₂ : ℝ} (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) {ν : NoisyEvaluations X}
    (hf : IsWeaklyLipschitz ν ℓ) (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T) {π : Strategy X}
    (hπ : ∀ t η, π.kernel t η = hoo T ν₁ ρ τ κ t η) {a : Node 2}
    (ha : ν₁ * ρ ^ (a.1 : ℝ) < bestMeanPayoff ν - ⨆ x : T.region a.1 a.2, meanPayoff ν x)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ η, (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) ∂interaction ν π n ≤
      8 * Real.log n / (bestMeanPayoff ν - (⨆ x : T.region a.1 a.2, meanPayoff ν x) -
        ν₁ * ρ ^ (a.1 : ℝ)) ^ 2 + 4 := by
  classical
  set M : Node 2 → ℝ := fun b ↦ ⨆ x : T.region b.1 b.2, meanPayoff ν x with hM
  set fstar := bestMeanPayoff ν
  set r := ν₁ * ρ ^ (a.1 : ℝ)
  set Δ := fstar - M a
  have hbdd : ∀ b : Node 2, BddAbove (Set.range fun x : T.region b.1 b.2 ↦ meanPayoff ν x) :=
    fun b ↦ ⟨1, by rintro _ ⟨x, rfl⟩; exact meanPayoff_le_one ν x⟩
  have hle_M : ∀ b : Node 2, ∀ x ∈ T.region b.1 b.2, meanPayoff ν x ≤ M b :=
    fun b x hx ↦ le_ciSup (hbdd b) (⟨x, hx⟩ : T.region b.1 b.2)
  -- A path of optimal nodes from the root.
  have hchild : ∀ b : Node 2, ∃ k : Fin 2, M b ≤ M (b.child k) := by
    intro b
    have : Nonempty (T.region b.1 b.2) := (hT.region_nonempty _ _).to_subtype
    by_contra hcon
    push Not at hcon
    have hmax : max (M (b.child 0)) (M (b.child 1)) < M b := max_lt (hcon 0) (hcon 1)
    obtain ⟨⟨x, hx⟩, hxlt⟩ := exists_lt_of_lt_ciSup hmax
    rw [← region_child_union T b] at hx
    rcases hx with h0 | h1
    · exact absurd (hle_M _ x h0) (not_le.2 ((le_max_left _ _).trans_lt hxlt))
    · exact absurd (hle_M _ x h1) (not_le.2 ((le_max_right _ _).trans_lt hxlt))
  choose g hg using hchild
  set o : ℕ → Node 2 := fun j ↦ Nat.rec Node.root (fun _ p ↦ p.child (g p)) j
  have ho0 : o 0 = Node.root := rfl
  have hos : ∀ j, ∃ k : Fin 2, o (j + 1) = (o j).child k := fun j ↦ ⟨g (o j), rfl⟩
  have hroot : fstar ≤ M Node.root := by
    have : Nonempty (T.region Node.root.1 Node.root.2) := (hT.region_nonempty _ _).to_subtype
    refine ciSup_le fun x ↦ hle_M _ x ?_
    rw [show T.region Node.root.1 Node.root.2 = Set.univ from T.region_zero _]
    trivial
  have hoM : ∀ j, fstar ≤ M (o j) := by
    intro j
    induction j with
    | zero => exact hroot
    | succ j ih => exact ih.trans (hg (o j))
  have hopt : ∀ j, ∀ x ∈ T.region (o j).1 (o j).2,
      fstar - ν₁ * ρ ^ ((o j).1 : ℝ) ≤ meanPayoff ν x := by
    intro j x hx
    have h := hT.sub_le_meanPayoff_of_suboptimality_le hf (c := 0)
      (by have := hoM j; simp only [M] at this; linarith) hx
    rw [show max (2 * (0 : ℝ)) (0 + 1) = 1 by norm_num, one_mul] at h
    exact h
  have ha' : a ≠ o a.1 := by
    intro e
    have h1 := hoM a.1
    rw [← e] at h1
    have hr : 0 ≤ r := by
      obtain ⟨x, hx⟩ := hT.region_nonempty a.1 a.2
      exact (ℓ.apply_self x).symm.le.trans ((hT a.1).1 a.2 x hx x hx)
    have : Δ ≤ 0 := by simp only [Δ]; linarith
    linarith
  have hreg : ∀ x ∈ T.region a.1 a.2, meanPayoff ν x ≤ fstar - Δ := fun x hx ↦ by
    simp only [Δ]
    linarith [hle_M a x hx]
  -- The number of plays is bounded and measurable.
  have hcount_le : ∀ η : History X n, (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) ≤ n := fun η ↦ by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hmeas : Measurable fun η : History X n ↦ (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) := by
    have hnodes : Measurable fun y : Fin n → ℝ ↦ nodes ν₁ ρ τ y :=
      measurable_pi_iff.2 fun r ↦ (measurable_hooNode ν₁ ρ τ r).comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    exact (measurable_of_countable (fun ns : Fin n → Node 2 ↦ (count ns a : ℝ))).comp
      (hnodes.comp (measurable_rewards n))
  have hint : Integrable (fun η : History X n ↦ (count (nodes ν₁ ρ τ (rewards η)) a : ℝ))
      (interaction ν π n) :=
    (integrable_const (n : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hcount_le η)
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hfrac : 0 ≤ 8 * Real.log n / (Δ - r) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hlog0) (sq_nonneg _)
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- One round: at most one play.
    have hn1 : n = 1 := by omega
    calc ∫ η, (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) ∂interaction ν π n
        ≤ ∫ _, (1 : ℝ) ∂interaction ν π n :=
          integral_mono hint (integrable_const _) fun η ↦
            (hcount_le η).trans (by rw [hn1]; norm_num)
      _ = 1 := by simp
      _ ≤ 8 * Real.log n / (Δ - r) ^ 2 + 4 := by linarith
  -- The threshold `u`, the least integer with `u ≥ 8 log n / (Δ - ν₁ ρ^h)²`.
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hD : 0 < Δ - r := by simp only [Δ]; linarith
  have hpos : 0 < 8 * Real.log n / (Δ - r) ^ 2 := by positivity
  set u : ℕ := ⌈8 * Real.log n / (Δ - r) ^ 2⌉₊
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  have hu : 8 * Real.log n / (Δ - r) ^ 2 ≤ u := Nat.le_ceil _
  have hu_lt : (u : ℝ) < 8 * Real.log n / (Δ - r) ^ 2 + 1 := Nat.ceil_lt_add_one hpos.le
  set L : Fin n → Set (History X n) := fun s ↦
    (fun η : History X n ↦ Fin.take s s.isLt.le η) ⁻¹' laterPlays ν₁ ρ τ a u s
  have hL : ∀ s, MeasurableSet (L s) := fun s ↦
    History.measurable_take _ _ (measurableSet_laterPlays ν₁ ρ τ a u s)
  have hLint : ∀ s ∈ (univ : Finset (Fin n)),
      Integrable ((L s).indicator fun _ ↦ (1 : ℝ)) (interaction ν π n) :=
    fun s _ ↦ (integrable_const (1 : ℝ)).indicator (hL s)
  have hLs : ∀ s : Fin n, (interaction ν π n).real (L s) ≤
      if (s : ℕ) = 0 then 0 else 1 / (n : ℝ) ^ 3 + 1 / (s : ℝ) ^ 2 := by
    intro s
    have e : (interaction ν π n).real (L s) =
        (interaction ν π s).real (laterPlays ν₁ ρ τ a u s) := by
      rw [← map_take_interaction ν π s.isLt.le, map_measureReal_apply
        (History.measurable_take _ _) (measurableSet_laterPlays ν₁ ρ τ a u s)]
    rw [e]
    exact measureReal_laterPlays_le ν₁ ρ τ κ hπ ho0 hos hopt ha' hreg ha hu1 hu s.isLt.le
  calc ∫ η, (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) ∂interaction ν π n
      ≤ ∫ η, ((u : ℝ) + ∑ s : Fin n, (L s).indicator (fun _ ↦ (1 : ℝ)) η)
          ∂interaction ν π n :=
        integral_mono hint ((integrable_const _).add (integrable_finsetSum _ hLint))
          fun η ↦ count_le_add_sum_laterPlays ν₁ ρ τ η a u
    _ = u + ∑ s : Fin n, (interaction ν π n).real (L s) := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ hLint),
          integral_finsetSum _ hLint]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact integral_indicator_one (hL s)
    _ ≤ u + ∑ s : Fin n,
          (if (s : ℕ) = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 3 + 1 / (s : ℝ) ^ 2) := by
        gcongr with s
        exact hLs s
    _ ≤ u + 3 := by
        gcongr
        exact sum_ite_le_three hn2
    _ ≤ 8 * Real.log n / (Δ - r) ^ 2 + 4 := by linarith

end Main

end HOO

end Cslib.MachineLearning.OptimisticOptimization

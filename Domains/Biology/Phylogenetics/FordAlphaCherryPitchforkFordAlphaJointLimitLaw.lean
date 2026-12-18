/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Domains.Biology.Phylogenetics.FordAlphaModel
public import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
public import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaCovSign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Joint limit law of cherries and pitchforks under Ford's alpha model

The strong law and the central limit theorem for the joint pitchfork and cherry counts
`(Aₙ, Cₙ)` of the Ford tree `Tₙ` (`ford_alpha_joint_limit_law`), over the model in
`Domains.Biology.Phylogenetics.FordAlphaModel`.

## Proof outline

* **One growth step.** Attaching a leaf changes `(Aₙ, Cₙ)` by one of `(0, 0)`, `(1, 0)`,
  `(-1, 1)` and `(0, 1)`, and averaging over the uniform noise gives these increments the
  probabilities `(2 - α)(C - A)`, `(1 - α)A`, `(1 - α)(n - 2C - A)` (and the rest), divided by
  `n - α` (`stepLaw`). The proof sums over the edges of a planar tree by structural recursion
  and integrates the cumulative-weight edge selector piece by piece.
* **Eigen-directions.** The statistics `Aₙ - (2 - α)Cₙ` and `Cₙ` have affine drifts with slopes
  `-(3 - 2α)` and `-2(1 - α)`. After centring, each satisfies `Wₖ₊₁ = ρₖ Wₖ + ηₖ` with
  `|ρₖ| ≤ 1` and centred, bounded noise `ηₖ` that depends on the current tree and fresh uniform
  noise.
* **Strong law.** Fourth moments of such weighted sums grow like `n²` (a one-step Markov
  property integrates out the fresh noise), so Borel–Cantelli gives `Wₙ / n → 0`.
* **Central limit theorem.** The characteristic functions of a noise-driven array with small
  increments, whose conditional variances add up to `σ²`, tend to `exp (-σ² / 2)`: divide by
  the product of conditional characteristic functions, then use dominated convergence. The
  conditional variances converge by the strong law, Cesàro limits of products of the `ρₖ`
  (from a contracting linear recursion) and an algebraic identity that yields the covariance
  `S`. Lévy's continuity theorem and the characteristic function of the multivariate Gaussian
  complete the proof.
* **Measurability.** The noise is only almost everywhere measurable; a measurable modification
  has the same tree process almost surely.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, [*Distributions of cherries and pitchforks for the
  Ford model*](https://doi.org/10.1016/j.tpb.2022.12.002), Theoretical Population Biology 149
  (2023), 27–38; numbering as in arXiv:2110.02850: Theorem 3.2.
-/

@[expose] public section

namespace WantedExt.Biology.FordAlphaCherryPitchforkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Phylogenetics.FordAlphaModel
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-! ### Trees: paths, attachment, and the law of one growth step -/

/-- Number of leaves. -/
private noncomputable abbrev nl (T : PlaneTree ℕ) : ℕ := Multiset.card T.leaves

private theorem nl_leaf (a : ℕ) : nl (.leaf a) = 1 := by
  simp [nl, PlaneTree.leaves]

private theorem nl_node (l r : PlaneTree ℕ) : nl (.node l r) = nl l + nl r := by
  simp [nl, PlaneTree.leaves]

private theorem nl_pos (T : PlaneTree ℕ) : 1 ≤ nl T := by
  induction T with
  | leaf a => simp [nl_leaf]
  | node l r hl _ => rw [nl_node]; omega

private theorem nl_eq_one {T : PlaneTree ℕ} (h : nl T = 1) : ∃ a, T = .leaf a := by
  cases T with
  | leaf a => exact ⟨a, rfl⟩
  | node l r => have := nl_pos l; have := nl_pos r; rw [nl_node] at h; omega

private theorem nl_eq_two {T : PlaneTree ℕ} (h : nl T = 2) :
    ∃ a b, T = .node (.leaf a) (.leaf b) := by
  cases T with
  | leaf a => rw [nl_leaf] at h; omega
  | node l r =>
    have := nl_pos l; have := nl_pos r; rw [nl_node] at h
    obtain ⟨a, rfl⟩ := nl_eq_one (T := l) (by omega)
    obtain ⟨b, rfl⟩ := nl_eq_one (T := r) (by omega)
    exact ⟨a, b, rfl⟩

/-- Attaching a new leaf above the subtree at a path (`[]` is the root edge). -/
private def attachAt : PlaneTree ℕ → List Bool → ℕ → PlaneTree ℕ
  | T, [], lab => .node T (.leaf lab)
  | .leaf l, _ :: _, _ => .leaf l
  | .node l r, false :: q, lab => .node (attachAt l q lab) r
  | .node l r, true :: q, lab => .node l (attachAt r q lab)

private theorem attachDown_eq (T : PlaneTree ℕ) (b : Bool) (q : List Bool) (lab : ℕ) :
    attachDown T (b :: q) lab = attachAt T (b :: q) lab := by
  induction T generalizing b q with
  | leaf a => rfl
  | node l r ihl ihr =>
    cases b <;> cases q with
    | nil => simp [attachDown, attachAt]
    | cons x xs =>
      first
      | (simp only [attachDown, attachAt]; rw [ihl])
      | (simp only [attachDown, attachAt]; rw [ihr])

/-- All edge paths of a tree, root edge first. -/
private def pathsList : PlaneTree ℕ → List (List Bool)
  | .leaf _ => [[]]
  | .node l r => [] :: ((pathsList l).map (false :: ·) ++ (pathsList r).map (true :: ·))

private theorem pathsList_eq_cons (T : PlaneTree ℕ) :
    pathsList T = [] :: (pathsList T).tail := by
  cases T <;> rfl

private theorem allEdgesAux_eq (T : PlaneTree ℕ) (p : List Bool) :
    allEdgesAux p T = (pathsList T).tail.map (fun q => EdgePos.down (p ++ q)) := by
  induction T generalizing p with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp only [allEdgesAux, pathsList, List.tail_cons, List.map_append, List.map_map]
    rw [ihl, ihr, pathsList_eq_cons l, pathsList_eq_cons r]
    simp [Function.comp_def, List.append_assoc]

private theorem mem_tail_pathsList (T : PlaneTree ℕ) (q : List Bool)
    (hq : q ∈ (pathsList T).tail) : ∃ b q', q = b :: q' := by
  cases T with
  | leaf a => simp [pathsList] at hq
  | node l r =>
    simp only [pathsList, List.tail_cons, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q', _, rfl⟩ | ⟨q', _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- Whether the edge at a path is pendant. -/
private def isLeafAt (T : PlaneTree ℕ) (q : List Bool) : Bool :=
  match childAt T q with
  | some (.leaf _) => true
  | _ => false

private theorem isPendant_down (T : PlaneTree ℕ) (q : List Bool) :
    isPendant T (.down q) = isLeafAt T q := rfl

/-- The edge sum of the model, rewritten as a sum over paths. -/
private theorem edgeSum_eq_pathSum (l r : PlaneTree ℕ) (α : ℝ) (lab : ℕ)
    (H : PlaneTree ℕ → ℝ) :
    ((allEdges (.node l r)).map (fun e =>
        edgeWeight (isPendant (.node l r) e) α * H (attach (.node l r) e lab))).sum =
      ((pathsList (.node l r)).map (fun q =>
        edgeWeight (isLeafAt (.node l r) q) α * H (attachAt (.node l r) q lab))).sum := by
  rw [allEdges, allEdgesAux_eq, pathsList_eq_cons (.node l r)]
  simp only [List.map_cons, List.sum_cons, List.map_map, List.nil_append, List.tail_cons]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  obtain ⟨b, q', rfl⟩ := mem_tail_pathsList _ q hq
  simp only [Function.comp_apply, isPendant_down, attach, attachDown_eq]

/-- Pitchfork increment of attaching at a path. -/
private noncomputable def dPf (T : PlaneTree ℕ) (q : List Bool) (lab : ℕ) : ℤ :=
  (pitchforkCount (attachAt T q lab) : ℤ) - pitchforkCount T

/-- Cherry increment of attaching at a path. -/
private noncomputable def dCh (T : PlaneTree ℕ) (q : List Bool) (lab : ℕ) : ℤ :=
  (cherryCount (attachAt T q lab) : ℤ) - cherryCount T

/-- The closed form of the weighted law of one growth step. -/
private def lawSum (α : ℝ) (g : ℤ → ℤ → ℝ) (n A C : ℝ) : ℝ :=
  (2 - α) * (C - A) * g 1 0 + (1 - α) * A * g (-1) 1 + (1 - α) * (n - 2 * C - A) * g 0 1 +
    (α * (n - 1 - C + A) + 2 * (1 - α) * A) * g 0 0

private theorem nl_attachAt_ge (T : PlaneTree ℕ) (q : List Bool) (lab : ℕ) :
    nl T ≤ nl (attachAt T q lab) := by
  induction T generalizing q with
  | leaf a =>
    cases q with
    | nil => simp [attachAt, nl_node, nl_leaf]
    | cons b q => simp [attachAt]
  | node l r ihl ihr =>
    cases q with
    | nil => simp only [attachAt, nl_node, nl_leaf]; omega
    | cons b q =>
      cases b
      · simp only [attachAt, nl_node]; have := ihl q; omega
      · simp only [attachAt, nl_node]; have := ihr q; omega

private theorem attachAt_isNode (T : PlaneTree ℕ) (q : List Bool) (lab : ℕ)
    (hq : q ∈ pathsList T) : ∃ a b, attachAt T q lab = .node a b := by
  cases T with
  | leaf x =>
    simp only [pathsList, List.mem_singleton] at hq
    subst hq
    exact ⟨_, _, rfl⟩
  | node l r =>
    cases q with
    | nil => exact ⟨_, _, rfl⟩
    | cons b q => cases b <;> exact ⟨_, _, rfl⟩

private theorem pf_node_of_ne (l r : PlaneTree ℕ) (h : nl l + nl r ≠ 3) :
    pitchforkCount (.node l r) = pitchforkCount l + pitchforkCount r := by
  have : Multiset.card (PlaneTree.node l r).leaves ≠ 3 := by
    simpa [PlaneTree.leaves] using h
  simp [pitchforkCount, this]

private theorem ch_node_node (a b r : PlaneTree ℕ) :
    cherryCount (.node (.node a b) r) = cherryCount (.node a b) + cherryCount r := by
  cases r <;> rfl

private theorem ch_node_node' (l a b : PlaneTree ℕ) :
    cherryCount (.node l (.node a b)) = cherryCount l + cherryCount (.node a b) := by
  cases l <;> rfl

private theorem ch_node_of_big (l r : PlaneTree ℕ) (h : 3 ≤ nl l + nl r) :
    cherryCount (.node l r) = cherryCount l + cherryCount r := by
  cases l with
  | leaf a =>
    cases r with
    | leaf b => simp [nl_leaf] at h
    | node c d => exact ch_node_node' _ _ _
  | node a b => exact ch_node_node _ _ _

/-- For a big tree, the increments along a path into the left subtree are those of the left
subtree. -/
private theorem dPf_left (l r : PlaneTree ℕ) (q : List Bool) (lab : ℕ)
    (h : 4 ≤ nl l + nl r) : dPf (.node l r) (false :: q) lab = dPf l q lab := by
  have h1 := nl_attachAt_ge l q lab
  simp only [dPf, attachAt]
  rw [pf_node_of_ne _ _ (by omega), pf_node_of_ne _ _ (by omega)]
  push_cast
  ring

private theorem dPf_right (l r : PlaneTree ℕ) (q : List Bool) (lab : ℕ)
    (h : 4 ≤ nl l + nl r) : dPf (.node l r) (true :: q) lab = dPf r q lab := by
  have h1 := nl_attachAt_ge r q lab
  simp only [dPf, attachAt]
  rw [pf_node_of_ne _ _ (by omega), pf_node_of_ne _ _ (by omega)]
  push_cast
  ring

private theorem dCh_left (l r : PlaneTree ℕ) (q : List Bool) (lab : ℕ)
    (h : 4 ≤ nl l + nl r) : dCh (.node l r) (false :: q) lab = dCh l q lab := by
  have h1 := nl_attachAt_ge l q lab
  simp only [dCh, attachAt]
  rw [ch_node_of_big _ _ (by omega), ch_node_of_big _ _ (by omega)]
  push_cast
  ring

private theorem dCh_right (l r : PlaneTree ℕ) (q : List Bool) (lab : ℕ)
    (h : 4 ≤ nl l + nl r) : dCh (.node l r) (true :: q) lab = dCh r q lab := by
  have h1 := nl_attachAt_ge r q lab
  simp only [dCh, attachAt]
  rw [ch_node_of_big _ _ (by omega), ch_node_of_big _ _ (by omega)]
  push_cast
  ring

/-- The weighted law of the increments of one growth step. -/
private theorem pathSum_eq (α : ℝ) (lab : ℕ) (g : ℤ → ℤ → ℝ) (T : PlaneTree ℕ) :
    ((pathsList T).map (fun q =>
        edgeWeight (isLeafAt T q) α * g (dPf T q lab) (dCh T q lab))).sum =
      lawSum α g (nl T) (pitchforkCount T) (cherryCount T) := by
  induction T with
  | leaf a =>
    simp [pathsList, isLeafAt, childAt, edgeWeight, dPf, dCh, attachAt, pitchforkCount,
      cherryCount, lawSum, nl_leaf, PlaneTree.leaves]
  | node l r ihl ihr =>
    by_cases h : 4 ≤ nl l + nl r
    · have hroot1 : dPf (.node l r) [] lab = 0 := by
        simp only [dPf, attachAt]
        rw [pf_node_of_ne _ _ (by rw [nl_node, nl_leaf]; omega)]
        simp [pitchforkCount]
      have hroot2 : dCh (.node l r) [] lab = 0 := by
        simp only [dCh, attachAt]
        rw [ch_node_node]
        simp [cherryCount]
      simp only [pathsList, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_map]
      have el : ((pathsList l).map ((fun q => edgeWeight (isLeafAt (.node l r) q) α *
          g (dPf (.node l r) q lab) (dCh (.node l r) q lab)) ∘ (false :: ·))) =
          (pathsList l).map (fun q => edgeWeight (isLeafAt l q) α *
            g (dPf l q lab) (dCh l q lab)) := by
        refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply]
        rw [dPf_left _ _ _ _ h, dCh_left _ _ _ _ h]
        rfl
      have er : ((pathsList r).map ((fun q => edgeWeight (isLeafAt (.node l r) q) α *
          g (dPf (.node l r) q lab) (dCh (.node l r) q lab)) ∘ (true :: ·))) =
          (pathsList r).map (fun q => edgeWeight (isLeafAt r q) α *
            g (dPf r q lab) (dCh r q lab)) := by
        refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply]
        rw [dPf_right _ _ _ _ h, dCh_right _ _ _ _ h]
        rfl
      rw [el, er, ihl, ihr, hroot1, hroot2, pf_node_of_ne _ _ (by omega),
        ch_node_of_big _ _ (by omega), nl_node]
      have hlr : isLeafAt (.node l r) [] = false := rfl
      rw [hlr]
      simp only [lawSum, edgeWeight]
      push_cast
      ring
    · have hl := nl_pos l
      have hr := nl_pos r
      have hcase : (nl l = 1 ∧ nl r = 1) ∨ (nl l = 1 ∧ nl r = 2) ∨ (nl l = 2 ∧ nl r = 1) := by
        omega
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a, rfl⟩ := nl_eq_one h1
        obtain ⟨b, rfl⟩ := nl_eq_one h2
        simp [pathsList, isLeafAt, childAt, edgeWeight, dPf, dCh, attachAt, pitchforkCount,
          cherryCount, lawSum, nl_leaf, nl_node, PlaneTree.leaves]
        ring
      · obtain ⟨a, rfl⟩ := nl_eq_one h1
        obtain ⟨b, c, rfl⟩ := nl_eq_two h2
        simp [pathsList, isLeafAt, childAt, edgeWeight, dPf, dCh, attachAt, pitchforkCount,
          cherryCount, lawSum, nl_leaf, nl_node, PlaneTree.leaves]
        ring
      · obtain ⟨b, c, rfl⟩ := nl_eq_two h1
        obtain ⟨a, rfl⟩ := nl_eq_one h2
        simp [pathsList, isLeafAt, childAt, edgeWeight, dPf, dCh, attachAt, pitchforkCount,
          cherryCount, lawSum, nl_leaf, nl_node, PlaneTree.leaves]
        ring

/-- The four possible increments of the pitchfork and cherry counts. -/
private def goodInc (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = 1)

private theorem goodInc_attachAt (lab : ℕ) (T : PlaneTree ℕ) (q : List Bool) :
    goodInc (dPf T q lab) (dCh T q lab) := by
  induction T generalizing q with
  | leaf a =>
    cases q with
    | nil => simp [dPf, dCh, attachAt, pitchforkCount, cherryCount, goodInc, PlaneTree.leaves]
    | cons b q => simp [dPf, dCh, attachAt, goodInc]
  | node l r ihl ihr =>
    cases q with
    | nil =>
      have hc : cherryCount (attachAt (.node l r) [] lab) = cherryCount (.node l r) := by
        simp only [attachAt]; rw [ch_node_node]; simp [cherryCount]
      simp only [dCh, hc, sub_self]
      simp only [dPf, attachAt, pitchforkCount, PlaneTree.leaves, Multiset.card_add,
        Multiset.card_singleton]
      split_ifs <;> simp [goodInc]
    | cons b q =>
      by_cases h : 4 ≤ nl l + nl r
      · cases b
        · rw [dPf_left _ _ _ _ h, dCh_left _ _ _ _ h]; exact ihl q
        · rw [dPf_right _ _ _ _ h, dCh_right _ _ _ _ h]; exact ihr q
      · have hl := nl_pos l
        have hr := nl_pos r
        have hcase : (nl l = 1 ∧ nl r = 1) ∨ (nl l = 1 ∧ nl r = 2) ∨ (nl l = 2 ∧ nl r = 1) := by
          omega
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨a, rfl⟩ := nl_eq_one h1
          obtain ⟨c, rfl⟩ := nl_eq_one h2
          rcases q with _ | ⟨b', q'⟩ <;> cases b <;>
            simp [dPf, dCh, attachAt, pitchforkCount, cherryCount, PlaneTree.leaves, goodInc]
        · obtain ⟨a, rfl⟩ := nl_eq_one h1
          obtain ⟨c, d, rfl⟩ := nl_eq_two h2
          rcases q with _ | ⟨b', _ | ⟨c', q'⟩⟩ <;> cases b <;> (try cases b') <;>
            simp [dPf, dCh, attachAt, pitchforkCount, cherryCount, PlaneTree.leaves, goodInc]
        · obtain ⟨c, d, rfl⟩ := nl_eq_two h1
          obtain ⟨a, rfl⟩ := nl_eq_one h2
          rcases q with _ | ⟨b', _ | ⟨c', q'⟩⟩ <;> cases b <;> (try cases b') <;>
            simp [dPf, dCh, attachAt, pitchforkCount, cherryCount, PlaneTree.leaves, goodInc]

private theorem goodInc_attach (T : PlaneTree ℕ) (e : EdgePos) (lab : ℕ) :
    goodInc ((pitchforkCount (attach T e lab) : ℤ) - pitchforkCount T)
      ((cherryCount (attach T e lab) : ℤ) - cherryCount T) := by
  cases e with
  | root => simpa [dPf, dCh, attach, attachAt] using goodInc_attachAt lab T []
  | down p =>
    cases p with
    | nil =>
      have : attach T (.down []) lab = T := by cases T <;> rfl
      rw [this]
      simp [goodInc]
    | cons b q =>
      have := goodInc_attachAt lab T (b :: q)
      simp only [dPf, dCh] at this
      simpa only [attach, attachDown_eq] using this

private theorem goodInc_abs {x y : ℤ} (h : goodInc x y) : |(x : ℝ)| ≤ 1 ∧ |(y : ℝ)| ≤ 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

private theorem nl_attachAt_mem (lab : ℕ) (T : PlaneTree ℕ) (q : List Bool)
    (hq : q ∈ pathsList T) : nl (attachAt T q lab) = nl T + 1 := by
  induction T generalizing q with
  | leaf a =>
    simp only [pathsList, List.mem_singleton] at hq
    subst hq
    simp [attachAt, nl_node, nl_leaf]
  | node l r ihl ihr =>
    simp only [pathsList, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · simp [attachAt, nl_node, nl_leaf]
    · simp only [attachAt, nl_node]; rw [ihl q' hq']; omega
    · simp only [attachAt, nl_node]; rw [ihr q' hq']; omega

/-! ### The edge selector -/

private theorem selectFrom_integral (g : EdgePos → ℝ) :
    ∀ (L : List (ℝ × EdgePos)) (c : ℝ), L ≠ [] → (∀ p ∈ L, 0 ≤ p.1) →
      IntervalIntegrable (fun t => g (selectFrom L c t)) volume c (c + (L.map Prod.fst).sum) ∧
      ∫ t in c..(c + (L.map Prod.fst).sum), g (selectFrom L c t) =
        (L.map (fun p => p.1 * g p.2)).sum
  | [], _, h, _ => absurd rfl h
  | [(w, e)], c, _, _ => by
    simp only [selectFrom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const]
    simp
  | (w, e) :: p :: rest, c, _, hw => by
    have hw0 : 0 ≤ w := hw (w, e) (by simp)
    have hrest : ∀ q ∈ p :: rest, 0 ≤ q.1 := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    obtain ⟨ih1, ih2⟩ := selectFrom_integral g (p :: rest) (c + w) (by simp) hrest
    have hsum : c + (((w, e) :: p :: rest).map Prod.fst).sum =
        c + w + ((p :: rest).map Prod.fst).sum := by
      simp only [List.map_cons, List.sum_cons]; ring
    have hS : 0 ≤ ((p :: rest).map Prod.fst).sum :=
      List.sum_nonneg (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact hrest q hq)
    have eq1 : Set.EqOn (fun t => g (selectFrom ((w, e) :: p :: rest) c t)) (fun _ => g e)
        (Set.uIoo c (c + w)) := by
      intro t ht
      rw [Set.uIoo_of_le (by linarith)] at ht
      simp [selectFrom, show c + w > t by linarith [ht.2]]
    have eq2 : Set.EqOn (fun t => g (selectFrom ((w, e) :: p :: rest) c t))
        (fun t => g (selectFrom (p :: rest) (c + w) t))
        (Set.uIoo (c + w) (c + w + ((p :: rest).map Prod.fst).sum)) := by
      intro t ht
      rw [Set.uIoo_of_le (by linarith)] at ht
      simp [selectFrom, show ¬ (c + w > t) by linarith [ht.1]]
    have i1 : IntervalIntegrable (fun t => g (selectFrom ((w, e) :: p :: rest) c t)) volume c
        (c + w) := (intervalIntegrable_const).congr_uIoo eq1.symm
    have i2 : IntervalIntegrable (fun t => g (selectFrom ((w, e) :: p :: rest) c t)) volume
        (c + w) (c + w + ((p :: rest).map Prod.fst).sum) := ih1.congr_uIoo eq2.symm
    rw [hsum]
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_uIoo eq1, intervalIntegral.integral_congr_uIoo eq2, ih2,
      intervalIntegral.integral_const]
    simp

/-- The edge-weight list of a tree. -/
private noncomputable def weighted (T : PlaneTree ℕ) (α : ℝ) : List (ℝ × EdgePos) :=
  (allEdges T).map (fun e => (edgeWeight (isPendant T e) α, e))

private theorem weighted_ne_nil (T : PlaneTree ℕ) (α : ℝ) : weighted T α ≠ [] := by
  simp [weighted, allEdges]

private theorem weighted_nonneg (T : PlaneTree ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ p ∈ weighted T α, 0 ≤ p.1 := by
  intro p hp
  simp only [weighted, List.mem_map] at hp
  obtain ⟨e, _, rfl⟩ := hp
  unfold edgeWeight
  split_ifs <;> linarith [hα.1, hα.2]

/-- Integrals over the selector are weighted edge sums. -/
private theorem integral_selectEdge (T : PlaneTree ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (htot : ((weighted T α).map Prod.fst).sum = nl T - α) (hpos : 0 < (nl T : ℝ) - α)
    (g : EdgePos → ℝ) :
    ∫ u : unitInterval, g (selectEdge T α u) =
      ((nl T : ℝ) - α)⁻¹ *
        ((allEdges T).map (fun e => edgeWeight (isPendant T e) α * g e)).sum := by
  have key := selectFrom_integral g (weighted T α) 0 (weighted_ne_nil T α) (weighted_nonneg T hα)
  rw [zero_add, htot] at key
  have h1 : ∫ u : unitInterval, g (selectEdge T α u) =
      ∫ x in Set.Icc (0 : ℝ) 1, g (selectFrom (weighted T α) 0 (x * (nl T - α))) :=
    unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
      (fun x : ℝ => g (selectFrom (weighted T α) 0 (x * (nl T - α))))
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun t => g (selectFrom (weighted T α) 0 t))
      hpos.ne', zero_mul, one_mul, key.2]
  simp [weighted, Function.comp_def, smul_eq_mul]

private theorem weighted_sum (l r : PlaneTree ℕ) (α : ℝ) :
    ((weighted (.node l r) α).map Prod.fst).sum = nl (.node l r) - α := by
  have h1 := edgeSum_eq_pathSum l r α 0 (fun _ => 1)
  have h2 := pathSum_eq α 0 (fun _ _ => 1) (.node l r)
  simp only [mul_one] at h1 h2
  rw [h2] at h1
  simp only [weighted, List.map_map, Function.comp_def]
  rw [h1]
  simp only [lawSum]
  ring

/-- **The law of one growth step.** Averaging a function of the pitchfork and cherry
increments over the uniform noise gives the closed form `lawSum`. -/
private theorem stepLaw (l r : PlaneTree ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ)
    (g : ℤ → ℤ → ℝ) :
    ∫ u : unitInterval, g
        ((pitchforkCount (attach (.node l r) (selectEdge (.node l r) α u) lab) : ℤ) -
          pitchforkCount (.node l r))
        ((cherryCount (attach (.node l r) (selectEdge (.node l r) α u) lab) : ℤ) -
          cherryCount (.node l r)) =
      lawSum α g (nl (.node l r)) (pitchforkCount (.node l r)) (cherryCount (.node l r)) /
        (nl (.node l r) - α) := by
  have hn : (2 : ℝ) ≤ nl (.node l r) := by
    rw [nl_node]; have := nl_pos l; have := nl_pos r; exact_mod_cast (by omega)
  have hpos : 0 < (nl (.node l r) : ℝ) - α := by linarith [hα.2]
  rw [integral_selectEdge (.node l r) hα (weighted_sum l r α) hpos
    (fun e => g ((pitchforkCount (attach (.node l r) e lab) : ℤ) - pitchforkCount (.node l r))
      ((cherryCount (attach (.node l r) e lab) : ℤ) - cherryCount (.node l r)))]
  rw [edgeSum_eq_pathSum l r α lab
    (fun T' => g ((pitchforkCount T' : ℤ) - pitchforkCount (.node l r))
      ((cherryCount T' : ℤ) - cherryCount (.node l r)))]
  have := pathSum_eq α lab g (.node l r)
  simp only [dPf, dCh] at this
  rw [this, div_eq_inv_mul]

private theorem selectFrom_mem :
    ∀ (L : List (ℝ × EdgePos)) (c t : ℝ), L ≠ [] → selectFrom L c t ∈ L.map Prod.snd
  | [], _, _, h => absurd rfl h
  | [(w, e)], c, t, _ => by simp [selectFrom]
  | (w, e) :: p :: rest, c, t, _ => by
    simp only [selectFrom]
    split_ifs
    · simp
    · exact List.mem_cons_of_mem _ (selectFrom_mem (p :: rest) (c + w) t (by simp))

private theorem nl_attach_node (l r : PlaneTree ℕ) (e : EdgePos) (he : e ∈ allEdges (.node l r))
    (lab : ℕ) : nl (attach (.node l r) e lab) = nl (.node l r) + 1 := by
  rw [allEdges, allEdgesAux_eq] at he
  simp only [List.mem_cons, List.mem_map, List.nil_append] at he
  rcases he with rfl | ⟨q, hq, rfl⟩
  · exact nl_attachAt_mem lab (.node l r) [] (by
      rw [pathsList_eq_cons]; exact List.mem_cons_self ..)
  · obtain ⟨b, q', rfl⟩ := mem_tail_pathsList _ _ hq
    simp only [attach, attachDown_eq]
    refine nl_attachAt_mem lab _ _ ?_
    rw [pathsList_eq_cons]
    exact List.mem_cons_of_mem _ hq

private theorem selectEdge_mem (T : PlaneTree ℕ) (α u : ℝ) : selectEdge T α u ∈ allEdges T := by
  have h := selectFrom_mem (weighted T α) 0 (u * ((nl T : ℝ) - α)) (weighted_ne_nil T α)
  simp only [weighted, List.map_map, Function.comp_def, List.map_id'] at h
  exact h

/-! ### Measurability -/

/-- An injective code of planar trees. -/
private def treeCode : PlaneTree ℕ → ℕ
  | .leaf a => 2 * a
  | .node l r => 2 * Nat.pair (treeCode l) (treeCode r) + 1

private theorem treeCode_injective : Function.Injective treeCode := by
  intro s t h
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf b => simp only [treeCode] at h; congr 1; omega
    | node _ _ => simp only [treeCode] at h; omega
  | node l r ihl ihr =>
    cases t with
    | leaf b => simp only [treeCode] at h; omega
    | node l' r' =>
      simp only [treeCode] at h
      have h2 : Nat.pair (treeCode l) (treeCode r) = Nat.pair (treeCode l') (treeCode r') := by
        omega
      rw [Nat.pair_eq_pair] at h2
      rw [ihl h2.1, ihr h2.2]

private theorem planeTree_countable : Countable (PlaneTree ℕ) := treeCode_injective.countable

@[instance_reducible] private def treeMS : MeasurableSpace (PlaneTree ℕ) := ⊤

private theorem treeDiscrete : @DiscreteMeasurableSpace (PlaneTree ℕ) treeMS :=
  @DiscreteMeasurableSpace.mk _ treeMS fun _ => MeasurableSpace.measurableSet_top

private def edgeCode : EdgePos → Option (List Bool)
  | .root => none
  | .down p => some p

private theorem edgeCode_injective : Function.Injective edgeCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [edgeCode]

private theorem edgePos_countable : Countable EdgePos := edgeCode_injective.countable

@[instance_reducible] private def edgeMS : MeasurableSpace EdgePos := ⊤

private theorem edgeDiscrete : @DiscreteMeasurableSpace EdgePos edgeMS :=
  @DiscreteMeasurableSpace.mk _ edgeMS fun _ => MeasurableSpace.measurableSet_top

attribute [local instance] planeTree_countable treeMS treeDiscrete edgePos_countable edgeMS
  edgeDiscrete

private theorem measurable_selectFrom :
    ∀ (L : List (ℝ × EdgePos)) (c : ℝ), Measurable (selectFrom L c)
  | [], _ => by
    change Measurable (fun _ : ℝ => EdgePos.root)
    exact measurable_const
  | [(w, e)], c => by
    change Measurable (fun _ : ℝ => e)
    exact measurable_const
  | (w, e) :: p :: rest, c => by
    change Measurable (fun t => if c + w > t then e else selectFrom (p :: rest) (c + w) t)
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (measurable_selectFrom (p :: rest) (c + w))

private theorem measurable_selectEdge (T : PlaneTree ℕ) (α : ℝ) :
    Measurable (fun u : ℝ => selectEdge T α u) :=
  (measurable_selectFrom _ 0).comp (measurable_id.mul measurable_const)

/-- The growth step as a function of the current tree and the noise. -/
private noncomputable def growStep (α : ℝ) (k : ℕ) (T : PlaneTree ℕ) (u : unitInterval) :
    PlaneTree ℕ :=
  attach T (selectEdge T α u) (k + 3)

private theorem measurable_growStep (α : ℝ) (k : ℕ) :
    Measurable (fun p : PlaneTree ℕ × unitInterval => growStep α k p.1 p.2) :=
  measurable_from_prod_countable_right fun T =>
    (Measurable.of_discrete (f := fun e => attach T e (k + 3))).comp
      ((measurable_selectEdge T α).comp measurable_subtype_coe)

private theorem fordTreeAux_succ {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ)
    (ω : Ω) : fordTreeAux α U (k + 1) ω = growStep α k (fordTreeAux α U k ω) (U (k + 2) ω) :=
  rfl

/-- The σ-algebra of the noise used up to step `k`. -/
@[instance_reducible] private def filt {Ω : Type*} (U : ℕ → Ω → unitInterval) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ i ∈ Set.Iio (k + 2), MeasurableSpace.comap (U i) inferInstance

private theorem filt_mono {Ω : Type*} (U : ℕ → Ω → unitInterval) {j k : ℕ} (h : j ≤ k) :
    filt U j ≤ filt U k :=
  iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ Set.Iio (k + 2)) =>
    MeasurableSpace.comap (U i) inferInstance) i (by simp only [Set.mem_Iio] at hi ⊢; omega)

private theorem filt_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {U : ℕ → Ω → unitInterval}
    (hUm : ∀ i, Measurable (U i)) (k : ℕ) : filt U k ≤ mΩ :=
  iSup₂_le fun i _ => (hUm i).comap_le

private theorem measurable_U_filt {Ω : Type*} (U : ℕ → Ω → unitInterval) {i k : ℕ}
    (h : i < k + 2) : Measurable[filt U k] (U i) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio (k + 2)) =>
    MeasurableSpace.comap (U i) inferInstance) i h)

private theorem measurable_tree {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ) :
    Measurable[filt U k] (fordTreeAux α U k) := by
  induction k with
  | zero => exact @measurable_const _ _ _ (filt U 0) _
  | succ k ih =>
    have h1 : Measurable[filt U (k + 1)] (fordTreeAux α U k) :=
      ih.mono (filt_mono U (Nat.le_succ k)) le_rfl
    have h2 : Measurable[filt U (k + 1)] (U (k + 2)) := measurable_U_filt U (by omega)
    exact (measurable_growStep α k).comp (h1.prodMk h2)

private theorem indep_filt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i)) (hU : iIndepFun U P) (k : ℕ) :
    Indep (filt U k) (MeasurableSpace.comap (U (k + 2)) inferInstance) P := by
  have h := indep_iSup_of_disjoint (fun i => (hUm i).comap_le)
    ((iIndepFun_iff_iIndep _ U P).1 hU) (S := Set.Iio (k + 2)) (T := {k + 2})
    (by simp)
  exact indep_of_indep_of_le_right h (le_iSup₂ (f := fun i (_ : i ∈ ({k + 2} : Set ℕ)) =>
    MeasurableSpace.comap (U i) inferInstance) (k + 2) rfl)

/-! ### The Markov property -/

/-- **One-step Markov property.** For `G` and `T` measurable for a σ-algebra independent of the
noise `V`, the noise can be integrated out. -/
private theorem markov_integral {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {V : Ω → unitInterval} (hV : Measurable V) (hlaw : P.map V = volume)
    (hind : Indep m (MeasurableSpace.comap V inferInstance) P)
    {G : Ω → 𝕜} (hG : Measurable[m] G) {CG : ℝ} (hGb : ∀ ω, ‖G ω‖ ≤ CG)
    {T : Ω → PlaneTree ℕ} (hT : Measurable[m] T)
    (h : PlaneTree ℕ → unitInterval → 𝕜) (hh : ∀ S, Measurable (h S)) {Ch : ℝ}
    (hhb : ∀ S u, ‖h S u‖ ≤ Ch) :
    ∫ ω, G ω * h (T ω) (V ω) ∂P = ∫ ω, G ω * ∫ u, h (T ω) u ∂volume ∂P := by
  set X : Ω → 𝕜 × PlaneTree ℕ := fun ω => (G ω, T ω) with hXdef
  have hXm : Measurable[m] X := hG.prodMk hT
  have hX : Measurable X := hXm.mono hm le_rfl
  have hind' : IndepFun X V P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind (measurable_iff_comap_le.1 hXm)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind'
  set Φ : (𝕜 × PlaneTree ℕ) × unitInterval → 𝕜 := fun p => p.1.1 * h p.1.2 p.2 with hΦdef
  have hΦ : Measurable Φ := by
    have h2 : Measurable (fun q : PlaneTree ℕ × unitInterval => h q.1 q.2) :=
      measurable_from_prod_countable_right (fun S => hh S)
    exact (measurable_fst.comp measurable_fst).mul
      (h2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hXV : Measurable (fun ω => (X ω, V ω)) := hX.prodMk hV
  have e1 : ∫ ω, G ω * h (T ω) (V ω) ∂P = ∫ p, Φ p ∂(P.map (fun ω => (X ω, V ω))) := by
    rw [integral_map hXV.aemeasurable hΦ.aestronglyMeasurable]
  have hint : Integrable Φ (P.map (fun ω => (X ω, V ω))) := by
    rw [integrable_map_measure hΦ.aestronglyMeasurable hXV.aemeasurable]
    refine Integrable.of_bound (hΦ.comp hXV).aestronglyMeasurable (CG * Ch) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Function.comp_apply, hΦdef, hXdef, norm_mul]
    exact mul_le_mul (hGb ω) (hhb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hGb ω))
  rw [e1, hprod, integral_prod Φ (hprod ▸ hint), hlaw]
  have hin : StronglyMeasurable (fun x => ∫ y, Φ (x, y) ∂(volume : Measure unitInterval)) :=
    hΦ.stronglyMeasurable.integral_prod_right'
  rw [integral_map hX.aemeasurable hin.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [hΦdef, hXdef]
  exact integral_const_mul _ _

/-! ### Complex-analytic estimates -/

private theorem taylor_exp_I (x : ℝ) (hx : |x| ≤ 1) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - ((x ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |x| ^ 3 := by
  have hn : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by simpa using hx
  have h := Complex.exp_bound hn (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      1 + x * Complex.I - ((x ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [e] at h
  refine h.trans ?_
  have : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rw [this]
  have h3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num
  nlinarith

private theorem norm_prod_sub_prod_le (s : Finset ℕ) (a b : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1)
    (hb : ∀ k, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hpb : ‖∏ k ∈ s, b k‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun k _ => hb k))
    have e : a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k =
        a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a j - b j) * ∏ k ∈ s, b k := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖a j‖ * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
      calc ‖a j‖ * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ 1 * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ :=
            mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
        _ ≤ ∑ k ∈ s, ‖a k - b k‖ := by rw [one_mul]; exact ih
    have h2 : ‖a j - b j‖ * ‖∏ k ∈ s, b k‖ ≤ ‖a j - b j‖ := by
      calc ‖a j - b j‖ * ‖∏ k ∈ s, b k‖ ≤ ‖a j - b j‖ * 1 :=
            mul_le_mul_of_nonneg_left hpb (norm_nonneg _)
        _ = ‖a j - b j‖ := mul_one _
    linarith

/-- Products of characteristic-function factors converge to a Gaussian factor. -/
private theorem prod_tendsto_exp (φ : ℕ → ℕ → ℂ) (v : ℕ → ℕ → ℝ) (ε : ℕ → ℝ) (σ2 : ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n) (hv0 : ∀ n k, 0 ≤ v n k)
    (hvε : ∀ n k, v n k ≤ ε n ^ 2) (hφ1 : ∀ n k, ‖φ n k‖ ≤ 1)
    (hφ : ∀ᶠ n in atTop, ∀ k, ‖φ n k - (1 - ((v n k / 2 : ℝ) : ℂ))‖ ≤ ε n * v n k)
    (hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, v n k) atTop (𝓝 σ2)) :
    Tendsto (fun n => ∏ k ∈ Finset.range n, φ n k) atTop
      (𝓝 (Complex.exp ((-(σ2 / 2) : ℝ) : ℂ))) := by
  set b : ℕ → ℕ → ℂ := fun n k => Complex.exp ((-(v n k / 2) : ℝ) : ℂ) with hbdef
  have hb : ∀ n, ∏ k ∈ Finset.range n, b n k =
      Complex.exp ((-((∑ k ∈ Finset.range n, v n k) / 2) : ℝ) : ℂ) := by
    intro n
    rw [hbdef, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  have hlim : Tendsto (fun n => ∏ k ∈ Finset.range n, b n k) atTop
      (𝓝 (Complex.exp ((-(σ2 / 2) : ℝ) : ℂ))) := by
    simp_rw [hb]
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp (hsum.div_const 2).neg)
  have hε1 : ∀ᶠ n in atTop, ε n ≤ 1 := hε.eventually (ge_mem_nhds one_pos)
  have hbound : ∀ᶠ n in atTop, ‖∏ k ∈ Finset.range n, φ n k - ∏ k ∈ Finset.range n, b n k‖ ≤
      (ε n + ε n ^ 2) * ∑ k ∈ Finset.range n, v n k := by
    filter_upwards [hε1, hφ] with n hn hφn
    have hb1 : ∀ k, ‖b n k‖ ≤ 1 := by
      intro k
      rw [hbdef, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.2 (by linarith [hv0 n k])
    refine (norm_prod_sub_prod_le _ _ _ (hφ1 n) hb1).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h2 : ‖((1 - (v n k / 2 : ℝ) : ℝ) : ℂ) - b n k‖ ≤ (v n k / 2) ^ 2 := by
      have hv1 : v n k ≤ 1 := (hvε n k).trans (by nlinarith [hε0 n])
      have hx : |(-(v n k / 2))| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg (by linarith [hv0 n k])]; linarith
      have := Real.abs_exp_sub_one_sub_id_le hx
      change ‖((1 - v n k / 2 : ℝ) : ℂ) - Complex.exp ((-(v n k / 2) : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |1 - v n k / 2 - Real.exp (-(v n k / 2))|
          = |Real.exp (-(v n k / 2)) - 1 - -(v n k / 2)| := by
            rw [abs_sub_comm]; ring_nf
        _ ≤ (-(v n k / 2)) ^ 2 := this
        _ = (v n k / 2) ^ 2 := by ring
    have h1 := hφn k
    have e1 : (1 : ℂ) - ((v n k / 2 : ℝ) : ℂ) = ((1 - v n k / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1] at h1
    calc ‖φ n k - b n k‖ ≤ ‖φ n k - ((1 - v n k / 2 : ℝ) : ℂ)‖ +
          ‖((1 - v n k / 2 : ℝ) : ℂ) - b n k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε n * v n k + (v n k / 2) ^ 2 := add_le_add h1 h2
      _ ≤ (ε n + ε n ^ 2) * v n k := by nlinarith [hvε n k, hv0 n k]
  have hzero : Tendsto (fun n => (ε n + ε n ^ 2) * ∑ k ∈ Finset.range n, v n k) atTop (𝓝 0) := by
    have := (hε.add (hε.pow 2)).mul hsum
    simpa using this
  have hdiff := squeeze_zero_norm' hbound hzero
  have := hlim.add hdiff
  simpa using this

/-! ### A central limit theorem for arrays driven by the noise -/

section MarkovArrays

variable {Ω : Type*} {m : ℕ → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit mΩ in
private theorem measurable_term {β : Type*} [MeasurableSpace β] (hmono : Monotone m)
    {V : ℕ → Ω → unitInterval} (hVm : ∀ k, Measurable[m (k + 1)] (V k))
    {T : ℕ → Ω → PlaneTree ℕ} (hT : ∀ k, Measurable[m k] (T k))
    (F : PlaneTree ℕ → unitInterval → β) (hF : ∀ S, Measurable (F S)) {j k : ℕ} (hjk : j < k) :
    Measurable[m k] (fun ω => F (T j ω) (V j ω)) :=
  (measurable_from_prod_countable_right (f := fun p : PlaneTree ℕ × unitInterval => F p.1 p.2)
    hF).comp (((hT j).mono (hmono hjk.le) le_rfl).prodMk ((hVm j).mono (hmono hjk) le_rfl))

omit mΩ in
private theorem measurable_state {β : Type*} [MeasurableSpace β] (hmono : Monotone m)
    {T : ℕ → Ω → PlaneTree ℕ} (hT : ∀ k, Measurable[m k] (T k))
    (F : PlaneTree ℕ → β) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[m k] (fun ω => F (T j ω)) :=
  Measurable.of_discrete.comp ((hT j).mono (hmono hjk) le_rfl)

private theorem bounded_integrable {f : unitInterval → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ u, |f u| ≤ C) : Integrable f volume :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hC u)

/-- **Central limit theorem for noise-driven arrays.** Centred, uniformly small increments
whose conditional variances sum to `σ2` give Gaussian characteristic functions. -/
private theorem markov_clt (hmono : Monotone m) (hle : ∀ k, m k ≤ mΩ)
    {V : ℕ → Ω → unitInterval} (hV : ∀ k, Measurable (V k))
    (hVm : ∀ k, Measurable[m (k + 1)] (V k)) (hlaw : ∀ k, P.map (V k) = volume)
    (hind : ∀ k, Indep (m k) (MeasurableSpace.comap (V k) inferInstance) P)
    {T : ℕ → Ω → PlaneTree ℕ} (hT : ∀ k, Measurable[m k] (T k))
    (f : ℕ → ℕ → PlaneTree ℕ → unitInterval → ℝ) (hfm : ∀ n k S, Measurable (f n k S))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hfb : ∀ n k S u, |f n k S u| ≤ ε n)
    (K : ℝ) (hK : ∀ n : ℕ, n * ε n ^ 2 ≤ K)
    (hmean : ∀ n k S, ∫ u, f n k S u = 0) (σ2 : ℝ)
    (hvar : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range n, ∫ u, f n k (T k ω) u ^ 2) atTop
      (𝓝 σ2)) :
    Tendsto (fun n => ∫ ω, Complex.exp
        (((∑ k ∈ Finset.range n, f n k (T k ω) (V k ω) : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp ((-(σ2 / 2) : ℝ) : ℂ))) := by
  have hε0 : ∀ n, 0 ≤ ε n := fun n => (abs_nonneg _).trans (hfb n 0 (.leaf 0) 0)
  set φ : ℕ → ℕ → PlaneTree ℕ → ℂ :=
    fun n k S => ∫ u, Complex.exp ((f n k S u : ℂ) * Complex.I) with hφdef
  set v : ℕ → ℕ → PlaneTree ℕ → ℝ := fun n k S => ∫ u, f n k S u ^ 2 with hvdef
  have hme : ∀ n k S, Measurable (fun u => Complex.exp ((f n k S u : ℂ) * Complex.I)) :=
    fun n k S => Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (hfm n k S)).mul_const _)
  have hint_f : ∀ n k S, Integrable (f n k S) volume :=
    fun n k S => bounded_integrable (hfm n k S) (hfb n k S)
  have hfb2 : ∀ n k S u, |f n k S u ^ 2| ≤ ε n ^ 2 := fun n k S u => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb n k S u) 2
  have hint_f2 : ∀ n k S, Integrable (fun u => f n k S u ^ 2) volume :=
    fun n k S => bounded_integrable ((hfm n k S).pow_const 2) (hfb2 n k S)
  have hint_e : ∀ n k S, Integrable (fun u => Complex.exp ((f n k S u : ℂ) * Complex.I))
      volume := fun n k S =>
    Integrable.of_bound (hme n k S).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by rw [Complex.norm_exp_ofReal_mul_I])
  have hv0 : ∀ n k S, 0 ≤ v n k S := fun n k S => integral_nonneg fun u => sq_nonneg _
  have hvε : ∀ n k S, v n k S ≤ ε n ^ 2 := by
    intro n k S
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval))
      (f := fun u => f n k S u ^ 2) (C := ε n ^ 2)
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hfb2 n k S u)
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hφ1 : ∀ n k S, ‖φ n k S‖ ≤ 1 := by
    intro n k S
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval)) (C := 1)
      (f := fun u => Complex.exp ((f n k S u : ℂ) * Complex.I))
      (Filter.Eventually.of_forall fun u => by rw [Complex.norm_exp_ofReal_mul_I])
    simpa using h
  have hφT : ∀ n, ε n ≤ 1 → ∀ k S,
      ‖φ n k S - (1 - ((v n k S / 2 : ℝ) : ℂ))‖ ≤ ε n * v n k S := by
    intro n hn k S
    have hI1 : Integrable (fun u => (f n k S u : ℂ) * Complex.I) volume :=
      (hint_f n k S).ofReal.mul_const _
    have hI2 : Integrable (fun u => ((f n k S u ^ 2 / 2 : ℝ) : ℂ)) volume :=
      ((hint_f2 n k S).div_const 2).ofReal (𝕜 := ℂ)
    have hI3 : Integrable (fun u => (1 : ℂ) + (f n k S u : ℂ) * Complex.I) volume :=
      (integrable_const (1 : ℂ)).add hI1
    have hpoly : ∫ u, ((1 : ℂ) + (f n k S u : ℂ) * Complex.I - ((f n k S u ^ 2 / 2 : ℝ) : ℂ)) =
        1 - ((v n k S / 2 : ℝ) : ℂ) := by
      rw [integral_sub (f := fun u => (1 : ℂ) + (f n k S u : ℂ) * Complex.I)
        (g := fun u => ((f n k S u ^ 2 / 2 : ℝ) : ℂ)) hI3 hI2,
        integral_add (f := fun _ => (1 : ℂ)) (g := fun u => (f n k S u : ℂ) * Complex.I)
          (integrable_const _) hI1,
        integral_const, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
        hmean, integral_div]
      simp [hvdef]
    have e : φ n k S - (1 - ((v n k S / 2 : ℝ) : ℂ)) = ∫ u,
        (Complex.exp ((f n k S u : ℂ) * Complex.I) - (1 + (f n k S u : ℂ) * Complex.I -
          ((f n k S u ^ 2 / 2 : ℝ) : ℂ))) := by
      rw [integral_sub (hint_e n k S) (f := fun u => Complex.exp ((f n k S u : ℂ) * Complex.I))
        (g := fun u => (1 : ℂ) + (f n k S u : ℂ) * Complex.I - ((f n k S u ^ 2 / 2 : ℝ) : ℂ))
        (hI3.sub hI2), hpoly]
    rw [e]
    calc ‖∫ u, (Complex.exp ((f n k S u : ℂ) * Complex.I) - (1 + (f n k S u : ℂ) * Complex.I -
          ((f n k S u ^ 2 / 2 : ℝ) : ℂ)))‖ ≤ ∫ u, ε n * f n k S u ^ 2 := by
          refine norm_integral_le_of_norm_le ((hint_f2 n k S).const_mul _)
            (Filter.Eventually.of_forall fun u => ?_)
          refine (taylor_exp_I _ ((hfb n k S u).trans hn)).trans ?_
          have h1 := hfb n k S u
          have h2 : |f n k S u| ^ 3 = |f n k S u| * f n k S u ^ 2 := by
            rw [pow_succ', sq_abs]
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ε n * v n k S := integral_const_mul _ _
  have hlow : ∀ n, ε n ≤ 1 / 2 → ∀ k S, ‖1 - φ n k S‖ ≤ v n k S := by
    intro n hn k S
    have h := hφT n (by linarith) k S
    have e : (1 : ℂ) - φ n k S =
        ((v n k S / 2 : ℝ) : ℂ) - (φ n k S - (1 - ((v n k S / 2 : ℝ) : ℂ))) := by ring
    rw [e]
    have h2 : ‖((v n k S / 2 : ℝ) : ℂ)‖ = v n k S / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hv0 n k S])]
    calc _ ≤ ‖((v n k S / 2 : ℝ) : ℂ)‖ + ‖φ n k S - (1 - ((v n k S / 2 : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ v n k S / 2 + ε n * v n k S := by rw [h2]; linarith
      _ ≤ v n k S := by nlinarith [hv0 n k S]
  have hvq : ∀ n, ε n ≤ 1 / 2 → ∀ k S, v n k S ≤ 1 / 4 := fun n hn k S =>
    (hvε n k S).trans (by nlinarith [hε0 n])
  have hφlow : ∀ n, ε n ≤ 1 / 2 → ∀ k S, 1 - v n k S ≤ ‖φ n k S‖ := by
    intro n hn k S
    have h := hlow n hn k S
    have : ‖(1 : ℂ)‖ ≤ ‖1 - φ n k S‖ + ‖φ n k S‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 - φ n k S) + φ n k S‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at this
    linarith
  have hφne : ∀ n, ε n ≤ 1 / 2 → ∀ k S, φ n k S ≠ 0 := by
    intro n hn k S h0
    have := hφlow n hn k S
    rw [h0, norm_zero] at this
    linarith [hvq n hn k S]
  have hinv : ∀ n, ε n ≤ 1 / 2 → ∀ k S, ‖(φ n k S)⁻¹‖ ≤ Real.exp (2 * v n k S) := by
    intro n hn k S
    have h1 := hφlow n hn k S
    have h2 := hvq n hn k S
    have h0 := hv0 n k S
    rw [norm_inv]
    have hpos : 0 < 1 - v n k S := by linarith
    calc ‖φ n k S‖⁻¹ ≤ (1 - v n k S)⁻¹ := inv_anti₀ hpos h1
      _ ≤ 1 + 2 * v n k S := by
        rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
      _ ≤ Real.exp (2 * v n k S) := by linarith [Real.add_one_le_exp (2 * v n k S)]
  have hinv2 : ∀ n, ε n ≤ 1 / 2 → ∀ k S, ‖(φ n k S)⁻¹‖ ≤ 2 := by
    intro n hn k S
    have h1 := hφlow n hn k S
    have h2 := hvq n hn k S
    rw [norm_inv]
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    calc ‖φ n k S‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ hpos (by linarith)
      _ = 2 := by norm_num
  set S : ℕ → ℕ → Ω → ℝ := fun n j ω => ∑ k ∈ Finset.range j, f n k (T k ω) (V k ω) with hSdef
  set Q : ℕ → ℕ → Ω → ℂ := fun n j ω => Complex.exp ((S n j ω : ℂ) * Complex.I) *
    ∏ k ∈ Finset.range j, (φ n k (T k ω))⁻¹ with hQdef
  have hSm : ∀ n j, Measurable[m j] (S n j) := by
    intro n j
    exact Finset.measurable_sum _ fun k hk =>
      measurable_term hmono hVm hT (f n k) (hfm n k) (Finset.mem_range.1 hk)
  have hQm : ∀ n j, Measurable[m j] (Q n j) := by
    intro n j
    refine (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (hSm n j)).mul_const _)).mul ?_
    exact Finset.measurable_prod _ fun k hk =>
      measurable_state hmono hT (fun S => (φ n k S)⁻¹) (Finset.mem_range.1 hk).le
  have hQb : ∀ n, ε n ≤ 1 / 2 → ∀ j ω, ‖Q n j ω‖ ≤ 2 ^ j := by
    intro n hn j ω
    rw [hQdef]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ k ∈ Finset.range j, ‖(φ n k (T k ω))⁻¹‖ ≤ ∏ _k ∈ Finset.range j, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hinv2 n hn k _)
      _ = 2 ^ j := by simp
  have hid : ∀ n, ε n ≤ 1 / 2 → ∀ j, ∫ ω, Q n j ω ∂P = 1 := by
    intro n hn j
    induction j with
    | zero => simp [hQdef, hSdef]
    | succ j ih =>
      have e : ∀ ω, Q n (j + 1) ω = Q n j ω * (Complex.exp ((f n j (T j ω) (V j ω) : ℂ) *
          Complex.I) * (φ n j (T j ω))⁻¹) := by
        intro ω
        simp only [hQdef, hSdef, Finset.sum_range_succ, Finset.prod_range_succ]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      simp_rw [e]
      have hhm : ∀ S', Measurable (fun u => Complex.exp ((f n j S' u : ℂ) * Complex.I) *
          (φ n j S')⁻¹) := fun S' => (hme n j S').mul_const _
      have hhb : ∀ S' u, ‖Complex.exp ((f n j S' u : ℂ) * Complex.I) * (φ n j S')⁻¹‖ ≤ 2 := by
        intro S' u
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hinv2 n hn j S'
      rw [markov_integral (hle j) (hV j) (hlaw j) (hind j) (hQm n j) (hQb n hn j) (hT j)
        (fun S' u => Complex.exp ((f n j S' u : ℂ) * Complex.I) * (φ n j S')⁻¹) hhm hhb]
      have h1 : ∀ S', ∫ u, Complex.exp ((f n j S' u : ℂ) * Complex.I) * (φ n j S')⁻¹ = 1 := by
        intro S'
        rw [integral_mul_const]
        exact mul_inv_cancel₀ (hφne n hn j S')
      simp_rw [h1, mul_one]
      exact ih
  set L : ℂ := Complex.exp ((-(σ2 / 2) : ℝ) : ℂ) with hLdef
  have hL0 : L ≠ 0 := Complex.exp_ne_zero _
  set F : ℕ → Ω → ℝ := fun n ω => ‖1 - L * ∏ k ∈ Finset.range n, (φ n k (T k ω))⁻¹‖ with hFdef
  have hest : ∀ n, ε n ≤ 1 / 2 → ‖(∫ ω, Complex.exp ((S n n ω : ℂ) * Complex.I) ∂P) - L‖ ≤
      ∫ ω, F n ω ∂P := by
    intro n hn
    have hQi : Integrable (Q n n) P :=
      Integrable.of_bound ((hQm n n).mono (hle n) le_rfl).aestronglyMeasurable (2 ^ n)
        (Filter.Eventually.of_forall (hQb n hn n))
    have hEm : Measurable (fun ω => Complex.exp ((S n n ω : ℂ) * Complex.I)) :=
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        ((hSm n n).mono (hle n) le_rfl)).mul_const _))
    have hEi : Integrable (fun ω => Complex.exp ((S n n ω : ℂ) * Complex.I)) P :=
      Integrable.of_bound hEm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
    have e : (∫ ω, Complex.exp ((S n n ω : ℂ) * Complex.I) ∂P) - L =
        ∫ ω, (Complex.exp ((S n n ω : ℂ) * Complex.I) - L * Q n n ω) ∂P := by
      rw [integral_sub hEi (hQi.const_mul L), integral_const_mul, hid n hn n, mul_one]
    rw [e]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun ω => ?_)))
    have e2 : Complex.exp ((S n n ω : ℂ) * Complex.I) - L * Q n n ω =
        Complex.exp ((S n n ω : ℂ) * Complex.I) *
          (1 - L * ∏ k ∈ Finset.range n, (φ n k (T k ω))⁻¹) := by
      simp only [hQdef]; ring
    change ‖Complex.exp ((S n n ω : ℂ) * Complex.I) - L * Q n n ω‖ = F n ω
    rw [e2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hev : ∀ᶠ n in atTop, ε n ≤ 1 / 2 := hε.eventually (ge_mem_nhds (by norm_num))
  have hdct : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + ‖L‖ * Real.exp (2 * K))
      (Filter.Eventually.of_forall fun n => ?_) ?_ (integrable_const _) ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.norm (measurable_const.sub (measurable_const.mul ?_))
      exact Finset.measurable_prod _ fun k _ =>
        (Measurable.of_discrete (f := fun S => (φ n k S)⁻¹)).comp ((hT k).mono (hle k) le_rfl)
    · filter_upwards [hev] with n hn
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [hFdef, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hprod : ‖∏ k ∈ Finset.range n, (φ n k (T k ω))⁻¹‖ ≤ Real.exp (2 * K) := by
        refine (Finset.norm_prod_le _ _).trans ?_
        calc ∏ k ∈ Finset.range n, ‖(φ n k (T k ω))⁻¹‖
            ≤ ∏ k ∈ Finset.range n, Real.exp (2 * v n k (T k ω)) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hinv n hn k _)
          _ = Real.exp (2 * ∑ k ∈ Finset.range n, v n k (T k ω)) := by
              rw [← Real.exp_sum, Finset.mul_sum]
          _ ≤ Real.exp (2 * K) := by
              refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              calc ∑ k ∈ Finset.range n, v n k (T k ω) ≤ ∑ _k ∈ Finset.range n, ε n ^ 2 :=
                    Finset.sum_le_sum fun k _ => hvε n k _
                _ = n * ε n ^ 2 := by simp
                _ ≤ K := hK n
      calc ‖1 - L * ∏ k ∈ Finset.range n, (φ n k (T k ω))⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖L * ∏ k ∈ Finset.range n, (φ n k (T k ω))⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 + ‖L‖ * Real.exp (2 * K) := by
          rw [norm_one, norm_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    · filter_upwards [hvar] with ω hω
      have hp := prod_tendsto_exp (fun n k => φ n k (T k ω)) (fun n k => v n k (T k ω)) ε σ2
        hε hε0 (fun n k => hv0 n k _) (fun n k => hvε n k _) (fun n k => hφ1 n k _)
        (by filter_upwards [hev] with n hn; exact fun k => hφT n (by linarith) k _) hω
      have hp2 : Tendsto (fun n => ∏ k ∈ Finset.range n, (φ n k (T k ω))⁻¹) atTop
          (𝓝 L⁻¹) := by
        simp_rw [Finset.prod_inv_distrib]
        exact hp.inv₀ hL0
      have hp3 := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hp2.const_mul L)).norm
      rw [mul_inv_cancel₀ hL0, sub_self, norm_zero] at hp3
      exact hp3
  have hmain : ∀ᶠ n in atTop, ‖(∫ ω, Complex.exp ((S n n ω : ℂ) * Complex.I) ∂P) - L‖ ≤
      ∫ ω, F n ω ∂P := by
    filter_upwards [hev] with n hn
    exact hest n hn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hmain hdct

private theorem bounded_integrable_P {g : Ω → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ ω, |g ω| ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-- **Moments of noise-driven sums.** Second and fourth moments of a sum of centred increments
bounded by `K` grow at most like `j` and `j ^ 2`. -/
private theorem markov_moments (hmono : Monotone m) (hle : ∀ k, m k ≤ mΩ)
    {V : ℕ → Ω → unitInterval} (hV : ∀ k, Measurable (V k))
    (hVm : ∀ k, Measurable[m (k + 1)] (V k)) (hlaw : ∀ k, P.map (V k) = volume)
    (hind : ∀ k, Indep (m k) (MeasurableSpace.comap (V k) inferInstance) P)
    {T : ℕ → Ω → PlaneTree ℕ} (hT : ∀ k, Measurable[m k] (T k))
    (f : ℕ → PlaneTree ℕ → unitInterval → ℝ) (hfm : ∀ k S, Measurable (f k S))
    (K : ℝ) (hfb : ∀ k S u, |f k S u| ≤ K) (hmean : ∀ k S, ∫ u, f k S u = 0) (j : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range j, f k (T k ω) (V k ω)) ^ 2 ∂P ≤ K ^ 2 * j ∧
      ∫ ω, (∑ k ∈ Finset.range j, f k (T k ω) (V k ω)) ^ 4 ∂P ≤ 7 * K ^ 4 * j ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hfb 0 (.leaf 0) 0)
  set S : ℕ → Ω → ℝ := fun j ω => ∑ k ∈ Finset.range j, f k (T k ω) (V k ω) with hSdef
  have hSm : ∀ j, Measurable[m j] (S j) := fun j =>
    Finset.measurable_sum _ fun k hk =>
      measurable_term hmono hVm hT (f k) (hfm k) (Finset.mem_range.1 hk)
  have hSm' : ∀ j, Measurable (S j) := fun j => (hSm j).mono (hle j) le_rfl
  have hSb : ∀ j ω, |S j ω| ≤ K * j := by
    intro j ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range j, |f k (T k ω) (V k ω)| ≤ ∑ _k ∈ Finset.range j, K :=
          Finset.sum_le_sum fun k _ => hfb _ _ _
      _ = K * j := by simp [mul_comm]
  have hxm : ∀ j, Measurable (fun ω => f j (T j ω) (V j ω)) := fun j =>
    (measurable_term hmono hVm hT (f j) (hfm j) (Nat.lt_succ_self j)).mono (hle (j + 1)) le_rfl
  have hzero : ∀ j (G : Ω → ℝ), Measurable[m j] G → ∀ C, (∀ ω, |G ω| ≤ C) →
      ∫ ω, G ω * f j (T j ω) (V j ω) ∂P = 0 := by
    intro j G hG C hC
    rw [markov_integral (hle j) (hV j) (hlaw j) (hind j) hG (CG := C)
      (fun ω => by rw [Real.norm_eq_abs]; exact hC ω) (hT j) (f j) (hfm j) (Ch := K)
      (fun S' u => by rw [Real.norm_eq_abs]; exact hfb j S' u)]
    simp [hmean]
  induction j with
  | zero => simp
  | succ j ih =>
    have hS1 : ∀ ω, S (j + 1) ω = S j ω + f j (T j ω) (V j ω) := fun ω => by
      simp only [hSdef, Finset.sum_range_succ]
    have hb2 : ∀ ω, |S j ω ^ 2| ≤ (K * j) ^ 2 := fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb j ω) 2
    have hb3 : ∀ ω, |S j ω ^ 3| ≤ (K * j) ^ 3 := fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb j ω) 3
    have hb4 : ∀ ω, |S j ω ^ 4| ≤ (K * j) ^ 4 := fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb j ω) 4
    have i2 : Integrable (fun ω => S j ω ^ 2) P := bounded_integrable_P ((hSm' j).pow_const 2) hb2
    have i4 : Integrable (fun ω => S j ω ^ 4) P := bounded_integrable_P ((hSm' j).pow_const 4) hb4
    have iSx : Integrable (fun ω => S j ω * f j (T j ω) (V j ω)) P :=
      bounded_integrable_P ((hSm' j).mul (hxm j)) (C := K * j * K) (fun ω => by
        rw [abs_mul]; exact mul_le_mul (hSb j ω) (hfb _ _ _) (abs_nonneg _)
          (by have := hSb j ω; positivity))
    have iS3x : Integrable (fun ω => S j ω ^ 3 * f j (T j ω) (V j ω)) P :=
      bounded_integrable_P (((hSm' j).pow_const 3).mul (hxm j)) (C := (K * j) ^ 3 * K)
        (fun ω => by
          rw [abs_mul]; exact mul_le_mul (hb3 ω) (hfb _ _ _) (abs_nonneg _) (by positivity))
    have z1 := hzero j (S j) (hSm j) (K * j) (hSb j)
    have z3 := hzero j (fun ω => S j ω ^ 3) ((hSm j).pow_const 3) ((K * j) ^ 3) hb3
    obtain ⟨ih2, ih4⟩ := ih
    constructor
    · have hpt : ∀ ω, S (j + 1) ω ^ 2 ≤ S j ω ^ 2 + 2 * (S j ω * f j (T j ω) (V j ω)) + K ^ 2 := by
        intro ω
        rw [hS1]
        have := hfb j (T j ω) (V j ω)
        have hx2 : f j (T j ω) (V j ω) ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        nlinarith
      calc ∫ ω, S (j + 1) ω ^ 2 ∂P
          ≤ ∫ ω, (S j ω ^ 2 + 2 * (S j ω * f j (T j ω) (V j ω)) + K ^ 2) ∂P := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
              ((i2.add (iSx.const_mul 2)).add (integrable_const _))
              (Filter.Eventually.of_forall hpt)
        _ = ∫ ω, S j ω ^ 2 ∂P + 2 * ∫ ω, S j ω * f j (T j ω) (V j ω) ∂P + K ^ 2 := by
            rw [integral_add (f := fun ω => S j ω ^ 2 + 2 * (S j ω * f j (T j ω) (V j ω)))
                (g := fun _ => K ^ 2) (i2.add (iSx.const_mul 2)) (integrable_const _),
              integral_add (f := fun ω => S j ω ^ 2)
                (g := fun ω => 2 * (S j ω * f j (T j ω) (V j ω))) i2 (iSx.const_mul 2),
              integral_const_mul]
            simp
        _ ≤ K ^ 2 * ((j + 1 : ℕ) : ℝ) := by rw [z1]; push_cast; nlinarith
    · have hpt : ∀ ω, S (j + 1) ω ^ 4 ≤ S j ω ^ 4 + 4 * (S j ω ^ 3 * f j (T j ω) (V j ω)) +
          8 * K ^ 2 * S j ω ^ 2 + 3 * K ^ 4 := by
        intro ω
        rw [hS1]
        set x := f j (T j ω) (V j ω)
        set y := S j ω
        have hx := hfb j (T j ω) (V j ω)
        have hx2 : x ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        have e : (y + x) ^ 4 = y ^ 4 + 4 * (y ^ 3 * x) + 6 * y ^ 2 * x ^ 2 + 4 * (y * x) * x ^ 2 +
          x ^ 2 * x ^ 2 := by ring
        rw [e]
        have h1 : 6 * y ^ 2 * x ^ 2 ≤ 6 * y ^ 2 * K ^ 2 :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
        have h2 : 4 * (y * x) * x ^ 2 ≤ 2 * (y ^ 2 + x ^ 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y - x)]) (sq_nonneg _)
        have h3 : 2 * (y ^ 2 + x ^ 2) * x ^ 2 ≤ 2 * (y ^ 2 + K ^ 2) * K ^ 2 :=
          mul_le_mul (by linarith) hx2 (sq_nonneg _) (by positivity)
        have h4 : x ^ 2 * x ^ 2 ≤ K ^ 2 * K ^ 2 :=
          mul_le_mul hx2 hx2 (sq_nonneg _) (sq_nonneg _)
        nlinarith
      calc ∫ ω, S (j + 1) ω ^ 4 ∂P
          ≤ ∫ ω, (S j ω ^ 4 + 4 * (S j ω ^ 3 * f j (T j ω) (V j ω)) + 8 * K ^ 2 * S j ω ^ 2 +
              3 * K ^ 4) ∂P := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
              (((i4.add (iS3x.const_mul 4)).add (i2.const_mul _)).add (integrable_const _))
              (Filter.Eventually.of_forall hpt)
        _ = ∫ ω, S j ω ^ 4 ∂P + 4 * ∫ ω, S j ω ^ 3 * f j (T j ω) (V j ω) ∂P +
              8 * K ^ 2 * ∫ ω, S j ω ^ 2 ∂P + 3 * K ^ 4 := by
            rw [integral_add (f := fun ω => S j ω ^ 4 + 4 * (S j ω ^ 3 * f j (T j ω) (V j ω)) +
                  8 * K ^ 2 * S j ω ^ 2) (g := fun _ => 3 * K ^ 4)
                ((i4.add (iS3x.const_mul 4)).add (i2.const_mul _)) (integrable_const _),
              integral_add (f := fun ω => S j ω ^ 4 + 4 * (S j ω ^ 3 * f j (T j ω) (V j ω)))
                (g := fun ω => 8 * K ^ 2 * S j ω ^ 2)
                (i4.add (iS3x.const_mul 4)) (i2.const_mul _),
              integral_add (f := fun ω => S j ω ^ 4)
                (g := fun ω => 4 * (S j ω ^ 3 * f j (T j ω) (V j ω))) i4 (iS3x.const_mul 4),
              integral_const_mul, integral_const_mul]
            simp
        _ ≤ 7 * K ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
            rw [z3]
            push_cast
            have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
            have h8 : 8 * K ^ 2 * ∫ ω, S j ω ^ 2 ∂P ≤ 8 * K ^ 2 * (K ^ 2 * j) :=
              mul_le_mul_of_nonneg_left ih2 (by positivity)
            have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            have hK4 : 0 ≤ K ^ 4 := by positivity
            nlinarith

/-- **Strong law for noise-driven arrays.** Weighted sums of centred bounded increments with
weights in `[-1, 1]` are `o(n)` almost surely. -/
private theorem markov_slln (hmono : Monotone m) (hle : ∀ k, m k ≤ mΩ)
    {V : ℕ → Ω → unitInterval} (hV : ∀ k, Measurable (V k))
    (hVm : ∀ k, Measurable[m (k + 1)] (V k)) (hlaw : ∀ k, P.map (V k) = volume)
    (hind : ∀ k, Indep (m k) (MeasurableSpace.comap (V k) inferInstance) P)
    {T : ℕ → Ω → PlaneTree ℕ} (hT : ∀ k, Measurable[m k] (T k))
    (a : ℕ → ℕ → ℝ) (ha : ∀ n k, |a n k| ≤ 1)
    (f : ℕ → PlaneTree ℕ → unitInterval → ℝ) (hfm : ∀ k S, Measurable (f k S))
    (K : ℝ) (hfb : ∀ k S u, |f k S u| ≤ K) (hmean : ∀ k S, ∫ u, f k S u = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, a n k * f k (T k ω) (V k ω)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hfb 0 (.leaf 0) 0)
  set Y : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range n, a n k * f k (T k ω) (V k ω) with hYdef
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((measurable_term hmono hVm hT (f k) (hfm k) (Nat.lt_succ_self k)).mono (hle (k + 1)) le_rfl)
  have hab : ∀ n k S u, |a n k * f k S u| ≤ K := fun n k S u => by
    rw [abs_mul]
    calc |a n k| * |f k S u| ≤ 1 * K := mul_le_mul (ha n k) (hfb k S u) (abs_nonneg _) zero_le_one
      _ = K := one_mul K
  have hmom : ∀ n, ∫ ω, Y n ω ^ 4 ∂P ≤ 7 * K ^ 4 * n ^ 2 := fun n =>
    (markov_moments hmono hle hV hVm hlaw hind hT (fun k S u => a n k * f k S u)
      (fun k S => (hfm k S).const_mul _) K (hab n)
      (fun k S => by rw [integral_const_mul, hmean, mul_zero]) n).2
  have hYb : ∀ n ω, |Y n ω ^ 4| ≤ (K * n) ^ 4 := by
    intro n ω
    have : |Y n ω| ≤ K * n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range n, |a n k * f k (T k ω) (V k ω)| ≤ ∑ _k ∈ Finset.range n, K :=
            Finset.sum_le_sum fun k _ => hab _ _ _ _
        _ = K * n := by simp [mul_comm]
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) this 4
  have hδ : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | δ * n ≤ |Y n ω|} := by
    intro δ hδ
    set D : ℝ := max (4 * (7 * K ^ 4) / δ ^ 4) 1 with hD
    have hD1 : 1 ≤ D := le_max_right _ _
    have hbound : ∀ n : ℕ, P {ω | δ * n ≤ |Y n ω|} ≤ ENNReal.ofReal (D / ((n : ℝ) + 1) ^ 2) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        refine prob_le_one.trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by simpa using hD1)
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hsub : {ω | δ * n ≤ |Y n ω|} ⊆ {ω | (δ * n) ^ 4 ≤ Y n ω ^ 4} := by
          intro ω hω
          have hω' : δ * n ≤ |Y n ω| := hω
          change (δ * n) ^ 4 ≤ Y n ω ^ 4
          calc (δ * n) ^ 4 ≤ |Y n ω| ^ 4 := pow_le_pow_left₀ (by positivity) hω' 4
            _ = Y n ω ^ 4 := by
              rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Y n ω ^ 4)]
        refine (measure_mono hsub).trans ?_
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcheb := mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun ω => by positivity)
          (bounded_integrable_P (P := P) ((hYm n).pow_const 4) (hYb n)) ((δ * n) ^ 4)
        have hpos : 0 < (δ * n) ^ 4 := by positivity
        have h1 : P.real {ω | (δ * n) ^ 4 ≤ Y n ω ^ 4} ≤ 7 * K ^ 4 * n ^ 2 / (δ * n) ^ 4 := by
          rw [le_div_iff₀ hpos, mul_comm]
          exact hcheb.trans (hmom n)
        refine h1.trans ?_
        have h2 : 7 * K ^ 4 * (n : ℝ) ^ 2 / (δ * n) ^ 4 = 7 * K ^ 4 / δ ^ 4 / (n : ℝ) ^ 2 := by
          field_simp
        rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 7 * K ^ 4 / δ ^ 4 * 4 ≤ D := by
          refine le_trans (le_of_eq ?_) (le_max_left _ _)
          ring
        have h4 : ((n : ℝ) + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
        have h5 : 0 ≤ 7 * K ^ 4 / δ ^ 4 := by positivity
        nlinarith
    have hsumm : Summable (fun n : ℕ => D / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      convert this.mul_left D using 1
      funext n
      push_cast
      ring
    have hsum : (∑' n, P {ω | δ * n ≤ |Y n ω|}) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    exact ae_eventually_notMem hsum
  have hall : ∀ᵐ ω ∂P, ∀ q : ℕ, ∀ᶠ n in atTop,
      ω ∉ {ω | (1 / ((q : ℝ) + 1)) * n ≤ |Y n ω|} :=
    ae_all_iff.2 fun q => hδ _ (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hω q)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  simp only [not_le] at h1
  have hn0 : (0 : ℝ) < n := by
    have : 1 ≤ n := le_of_max_le_right hn
    exact_mod_cast this
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hn0, inv_mul_lt_iff₀ hn0]
  have : 1 / ((q : ℝ) + 1) * n < ε * n := mul_lt_mul_of_pos_right hq hn0
  change |Y n ω| < n * ε
  linarith

end MarkovArrays

/-! ### The Ford process -/

/-- A functional of the increments of one growth step. -/
private noncomputable def incG (α : ℝ) (g : ℤ → ℤ → ℝ) (k : ℕ) (S : PlaneTree ℕ)
    (u : unitInterval) : ℝ :=
  g ((pitchforkCount (growStep α k S u) : ℤ) - pitchforkCount S)
    ((cherryCount (growStep α k S u) : ℤ) - cherryCount S)

/-- The centred increment functional. -/
private noncomputable def etaG (α : ℝ) (g : ℤ → ℤ → ℝ) (k : ℕ) (S : PlaneTree ℕ)
    (u : unitInterval) : ℝ :=
  incG α g k S u - ∫ u', incG α g k S u'

private theorem measurable_incG (α : ℝ) (g : ℤ → ℤ → ℝ) (k : ℕ) (S : PlaneTree ℕ) :
    Measurable (incG α g k S) :=
  (Measurable.of_discrete (f := fun T' : PlaneTree ℕ =>
    g ((pitchforkCount T' : ℤ) - pitchforkCount S) ((cherryCount T' : ℤ) - cherryCount S))).comp
    ((measurable_growStep α k).comp (measurable_const.prodMk measurable_id))

private theorem measurable_etaG (α : ℝ) (g : ℤ → ℤ → ℝ) (k : ℕ) (S : PlaneTree ℕ) :
    Measurable (etaG α g k S) :=
  (measurable_incG α g k S).sub measurable_const

private theorem incG_bound (α : ℝ) {g : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : ∀ x y, goodInc x y → |g x y| ≤ B) (k : ℕ) (S : PlaneTree ℕ) (u : unitInterval) :
    |incG α g k S u| ≤ B :=
  hB _ _ (goodInc_attach S _ _)

private theorem integral_incG_bound (α : ℝ) {g : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : ∀ x y, goodInc x y → |g x y| ≤ B) (k : ℕ) (S : PlaneTree ℕ) :
    |∫ u, incG α g k S u| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval))
    (f := incG α g k S) (C := B) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact incG_bound α hB k S u)
  simpa using h

private theorem etaG_bound (α : ℝ) {g : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : ∀ x y, goodInc x y → |g x y| ≤ B) (k : ℕ) (S : PlaneTree ℕ) (u : unitInterval) :
    |etaG α g k S u| ≤ 2 * B := by
  unfold etaG
  have h1 := incG_bound α hB k S u
  have h2 := integral_incG_bound α hB k S
  calc |incG α g k S u - ∫ u', incG α g k S u'| ≤ |incG α g k S u| + |∫ u', incG α g k S u'| :=
        abs_sub _ _
    _ ≤ 2 * B := by linarith

private theorem integrable_incG (α : ℝ) {g : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : ∀ x y, goodInc x y → |g x y| ≤ B) (k : ℕ) (S : PlaneTree ℕ) :
    Integrable (incG α g k S) volume :=
  bounded_integrable (measurable_incG α g k S) (incG_bound α hB k S)

private theorem integral_etaG (α : ℝ) {g : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : ∀ x y, goodInc x y → |g x y| ≤ B) (k : ℕ) (S : PlaneTree ℕ) :
    ∫ u, etaG α g k S u = 0 := by
  unfold etaG
  rw [integral_sub (integrable_incG α hB k S) (integrable_const _), integral_const]
  simp

private theorem integral_incG_node (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (g : ℤ → ℤ → ℝ)
    (k : ℕ) (l r : PlaneTree ℕ) :
    ∫ u, incG α g k (.node l r) u =
      lawSum α g (nl (.node l r)) (pitchforkCount (.node l r)) (cherryCount (.node l r)) /
        (nl (.node l r) - α) :=
  stepLaw l r hα (k + 3) g

private theorem growStep_node (α : ℝ) (k : ℕ) (l r : PlaneTree ℕ) (u : unitInterval) :
    ∃ l' r', growStep α k (.node l r) u = .node l' r' := by
  unfold growStep
  rcases selectEdge (.node l r) α u with _ | _ | ⟨b, _ | ⟨c, q⟩⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · cases b <;> exact ⟨_, _, rfl⟩
  · cases b <;> exact ⟨_, _, rfl⟩

/-- The tree after `k` steps is a node with `k + 2` leaves. -/
private theorem tree_shape {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ) (ω : Ω) :
    (∃ l r, fordTreeAux α U k ω = .node l r) ∧ nl (fordTreeAux α U k ω) = k + 2 := by
  induction k with
  | zero => exact ⟨⟨_, _, rfl⟩, by simp [fordTreeAux, initTree, nl_node, nl_leaf]⟩
  | succ k ih =>
    obtain ⟨⟨l, r, hlr⟩, hn⟩ := ih
    rw [fordTreeAux_succ, hlr]
    refine ⟨growStep_node α k l r _, ?_⟩
    unfold growStep
    rw [nl_attach_node l r _ (selectEdge_mem _ _ _), ← hlr, hn]

/-- A linear functional of the increments. -/
private def linG (vA vC : ℝ) (x y : ℤ) : ℝ := vA * x + vC * y

private theorem linG_bound (vA vC : ℝ) :
    ∀ x y, goodInc x y → |linG vA vC x y| ≤ |vA| + |vC| := by
  intro x y h
  obtain ⟨hx, hy⟩ := goodInc_abs h
  unfold linG
  calc |vA * x + vC * y| ≤ |vA * x| + |vC * y| := abs_add_le _ _
    _ = |vA| * |(x : ℝ)| + |vC| * |(y : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ |vA| * 1 + |vC| * 1 := by gcongr
    _ = |vA| + |vC| := by ring

/-- The linear statistic `vA * Aₙ + vC * Cₙ` of the tree after `k` steps. -/
private noncomputable def Zp {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) (vA vC : ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  vA * pitchforkCount (fordTreeAux α U k ω) + vC * cherryCount (fordTreeAux α U k ω)

/-- The one-step multiplier `1 + λ / (i + 2 - α)`. -/
private noncomputable def rho (α lam : ℝ) (i : ℕ) : ℝ := 1 + lam / ((i : ℝ) + 2 - α)

/-- The product of multipliers over `[j, n)`. -/
private noncomputable def Gw (α lam : ℝ) (n j : ℕ) : ℝ := ∏ i ∈ Finset.Ico j n, rho α lam i

private theorem abs_rho_le {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hl0 : lam ≤ 0)
    (hl1 : -2 * (2 - α) ≤ lam) (i : ℕ) : |rho α lam i| ≤ 1 := by
  unfold rho
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hD : 0 < (i : ℝ) + 2 - α := by linarith [hα.2]
  rw [abs_le]
  constructor
  · have : -2 ≤ lam / ((i : ℝ) + 2 - α) := by
      rw [le_div_iff₀ hD]; nlinarith [hα.1]
    linarith
  · have : lam / ((i : ℝ) + 2 - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hl0 hD.le
    linarith

private theorem abs_Gw_le {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hl0 : lam ≤ 0)
    (hl1 : -2 * (2 - α) ≤ lam) (n j : ℕ) : |Gw α lam n j| ≤ 1 := by
  unfold Gw
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_rho_le hα hl0 hl1 i)

/-- Solution of a linear recursion. -/
private theorem linrec_solution (W η ρ : ℕ → ℝ) (h : ∀ k, W (k + 1) = ρ k * W k + η k) (n : ℕ) :
    W n = (∏ i ∈ Finset.range n, ρ i) * W 0 +
      ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n, ρ i) * η j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) (n + 1), ρ i) * η j =
        ρ n * ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n, ρ i) * η j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Ico_succ_top (by simp at hj; omega)]
      ring
    rw [h n, ih, Finset.prod_range_succ, Finset.sum_range_succ, hs, Finset.Ico_self,
      Finset.prod_empty]
    ring

/-- **The centred linear statistic satisfies a linear recursion.** -/
private theorem W_rec {Ω : Type*} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (U : ℕ → Ω → unitInterval) {vA vC lam β a b : ℝ}
    (heig : ∀ n A C, lawSum α (linG vA vC) n A C = lam * (vA * A + vC * C) + n * β)
    (ha : a * (1 - lam) = β) (hb : lam * b + a * α = 0) (k : ℕ) (ω : Ω) :
    Zp α U vA vC (k + 1) ω - a * (((k + 1 : ℕ) : ℝ) + 2) - b =
      rho α lam k * (Zp α U vA vC k ω - a * ((k : ℝ) + 2) - b) +
        etaG α (linG vA vC) k (fordTreeAux α U k ω) (U (k + 2) ω) := by
  obtain ⟨⟨l, r, hlr⟩, hn⟩ := tree_shape α U k ω
  have hstep : Zp α U vA vC (k + 1) ω =
      Zp α U vA vC k ω + incG α (linG vA vC) k (fordTreeAux α U k ω) (U (k + 2) ω) := by
    simp only [Zp, incG, linG, fordTreeAux_succ]
    push_cast
    ring
  have hD : 0 < (k : ℝ) + 2 - α := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [hα.2]
  have hmean : ∫ u, incG α (linG vA vC) k (fordTreeAux α U k ω) u =
      (lam * Zp α U vA vC k ω + ((k : ℝ) + 2) * β) / ((k : ℝ) + 2 - α) := by
    rw [hlr, integral_incG_node α hα, heig, ← hlr, hn]
    simp only [Zp]
    push_cast
    ring
  unfold etaG rho
  rw [hstep, hmean]
  push_cast
  field_simp
  linear_combination (-(k : ℝ) - 2) * ha + hb

private theorem W_sol {Ω : Type*} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (U : ℕ → Ω → unitInterval) {vA vC lam β a b : ℝ}
    (heig : ∀ n A C, lawSum α (linG vA vC) n A C = lam * (vA * A + vC * C) + n * β)
    (ha : a * (1 - lam) = β) (hb : lam * b + a * α = 0) (n : ℕ) (ω : Ω) :
    Zp α U vA vC n ω - a * ((n : ℝ) + 2) - b =
      Gw α lam n 0 * (vA * pitchforkCount initTree + vC * cherryCount initTree - a * 2 - b) +
        ∑ j ∈ Finset.range n,
          Gw α lam n (j + 1) * etaG α (linG vA vC) j (fordTreeAux α U j ω) (U (j + 2) ω) := by
  have h := linrec_solution (fun k => Zp α U vA vC k ω - a * ((k : ℝ) + 2) - b)
    (fun k => etaG α (linG vA vC) k (fordTreeAux α U k ω) (U (k + 2) ω)) (rho α lam)
    (fun k => by have := W_rec hα U heig ha hb k ω; push_cast at this ⊢; exact this) n
  rw [h, Gw, ← Finset.range_eq_Ico]
  congr 1
  simp [Zp, fordTreeAux]

private theorem tendsto_inv_add_two : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- **Strong law along an eigen-direction.** -/
private theorem dir_slln {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i))
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {vA vC lam β a b : ℝ}
    (heig : ∀ n A C, lawSum α (linG vA vC) n A C = lam * (vA * A + vC * C) + n * β)
    (ha : a * (1 - lam) = β) (hb : lam * b + a * α = 0) (hl0 : lam ≤ 0)
    (hl1 : -2 * (2 - α) ≤ lam) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * Zp α U vA vC k ω) atTop (𝓝 a) := by
  have hs := markov_slln (m := filt U) (P := P) (fun j k h => filt_mono U h) (filt_le hUm)
    (fun k => hUm (k + 2)) (fun k => measurable_U_filt U (by omega))
    (fun k => (hunif (k + 2)).map_eq) (fun k => indep_filt hUm hU k) (measurable_tree α U)
    (fun n j => Gw α lam n (j + 1)) (fun n j => abs_Gw_le hα hl0 hl1 n (j + 1))
    (fun j => etaG α (linG vA vC) j) (fun j S => measurable_etaG α _ j S)
    (2 * (|vA| + |vC|)) (fun j S u => etaG_bound α (linG_bound vA vC) j S u)
    (fun j S => integral_etaG α (linG_bound vA vC) j S)
  filter_upwards [hs] with ω hω
  set w0 : ℝ := vA * pitchforkCount initTree + vC * cherryCount initTree - a * 2 - b
  set sS : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k,
    Gw α lam k (j + 1) * etaG α (linG vA vC) j (fordTreeAux α U j ω) (U (j + 2) ω) with hsS
  have e : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ * Zp α U vA vC k ω =
      ((k : ℝ) + 2)⁻¹ * (Gw α lam k 0 * w0) + (k : ℝ) / ((k : ℝ) + 2) * ((k : ℝ)⁻¹ * sS k) + a +
        b * ((k : ℝ) + 2)⁻¹ := by
    intro k
    have hW := W_sol hα U heig ha hb k ω
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [hsS, Finset.range_zero, Finset.sum_empty] at hW ⊢
      field_simp
      linear_combination hW
    · have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
      linear_combination hW
  simp_rw [e]
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * (Gw α lam k 0 * w0)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * |w0|) atTop (𝓝 0) := by
      simpa using tendsto_inv_add_two.mul_const |w0|
    refine squeeze_zero_norm (fun k => ?_) ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (abs_Gw_le hα hl0 hl1 k 0) (abs_nonneg _)).trans
        (by rw [one_mul])) (by positivity)
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 2) * ((k : ℝ)⁻¹ * sS k)) atTop (𝓝 0) := by
    have := (tendsto_natCast_div_add_atTop (2 : ℝ)).mul hω
    simpa using this
  have h3 : Tendsto (fun k : ℕ => b * ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_add_two.const_mul b
  have := ((h1.add h2).add_const a).add h3
  simpa using this

/-! ### The two eigen-directions -/

private theorem heig1 (α : ℝ) (n A C : ℝ) :
    lawSum α (linG 1 (-(2 - α))) n A C =
      -(3 - 2 * α) * (1 * A + -(2 - α) * C) + n * (-(2 - α) * (1 - α)) := by
  simp only [lawSum, linG]
  push_cast
  ring

private theorem heig2 (α : ℝ) (n A C : ℝ) :
    lawSum α (linG 0 1) n A C = -(2 * (1 - α)) * (0 * A + 1 * C) + n * (1 - α) := by
  simp only [lawSum, linG]
  push_cast
  ring

private theorem ha1 (α : ℝ) : -(1 - α) / 2 * (1 - -(3 - 2 * α)) = -(2 - α) * (1 - α) := by ring

private theorem hb1 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    -(3 - 2 * α) * (-(1 - α) * α / (2 * (3 - 2 * α))) + -(1 - α) / 2 * α = 0 := by
  have : (3 - 2 * α) ≠ 0 := by linarith [hα.2]
  field_simp
  ring

private theorem ha2 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (1 - α) / (3 - 2 * α) * (1 - -(2 * (1 - α))) = 1 - α := by
  have : (3 - 2 * α) ≠ 0 := by linarith [hα.2]
  rw [div_mul_eq_mul_div, div_eq_iff this]
  ring

private theorem hb2 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    -(2 * (1 - α)) * (α / (2 * (3 - 2 * α))) + (1 - α) / (3 - 2 * α) * α = 0 := by
  have : (3 - 2 * α) ≠ 0 := by linarith [hα.2]
  field_simp
  ring

private theorem tendsto_pairVec {f g : ℕ → ℝ} {x y : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun k => pairVec (f k) (g k)) atTop (𝓝 (pairVec x y)) := by
  have h : Tendsto (fun k => ![f k, g k]) atTop (𝓝 ![x, y]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

private theorem smul_pairVec (c a b : ℝ) : c • pairVec a b = pairVec (c * a) (c * b) := by
  ext i
  fin_cases i <;> simp [pairVec]

/-- **Strong law for the joint counts** (measurable noise). -/
private theorem slln_counts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i))
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * pitchforkCount (fordTreeAux α U k ω))
        atTop (𝓝 (fordNu α)) ∧
      Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * cherryCount (fordTreeAux α U k ω)) atTop
        (𝓝 (fordMu α)) := by
  have h1 := dir_slln hUm hU hunif hα (heig1 α) (ha1 α) (hb1 hα) (by linarith [hα.2])
    (by linarith [hα.2])
  have h2 := dir_slln hUm hU hunif hα (heig2 α) (ha2 hα) (hb2 hα) (by linarith [hα.2])
    (by linarith [hα.1])
  filter_upwards [h1, h2] with ω hω1 hω2
  have hc : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ * cherryCount (fordTreeAux α U k ω) =
      ((k : ℝ) + 2)⁻¹ * Zp α U 0 1 k ω := fun k => by simp [Zp]
  have hp : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ * pitchforkCount (fordTreeAux α U k ω) =
      ((k : ℝ) + 2)⁻¹ * Zp α U 1 (-(2 - α)) k ω + (2 - α) * (((k : ℝ) + 2)⁻¹ * Zp α U 0 1 k ω) :=
    fun k => by simp only [Zp]; ring
  have hν : fordNu α = -(1 - α) / 2 + (2 - α) * ((1 - α) / (3 - 2 * α)) := by
    have : (3 - 2 * α) ≠ 0 := by linarith [hα.2]
    have h2D : 2 * (3 - 2 * α) ≠ 0 := mul_ne_zero two_ne_zero this
    have hx : (1 - α) / (3 - 2 * α) * (3 - 2 * α) = 1 - α := div_mul_cancel₀ _ this
    have hy : fordNu α * (2 * (3 - 2 * α)) = 1 - α := div_mul_cancel₀ _ h2D
    apply mul_right_cancel₀ h2D
    linear_combination hy - (2 - α) * 2 * hx
  refine ⟨?_, ?_⟩
  · simp_rw [hp]
    rw [hν]
    exact hω1.add (hω2.const_mul _)
  · simp_rw [hc]
    exact hω2

private theorem slln_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i))
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ • jointCounts α U n ω) atTop
      (𝓝 (fordMean α)) := by
  filter_upwards [slln_counts hUm hU hunif hα] with ω ⟨hp, hc⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have e : ∀ k : ℕ, (((k + 2 : ℕ) : ℝ))⁻¹ • jointCounts α U (k + 2) ω =
      pairVec (((k : ℝ) + 2)⁻¹ * pitchforkCount (fordTreeAux α U k ω))
        (((k : ℝ) + 2)⁻¹ * cherryCount (fordTreeAux α U k ω)) := by
    intro k
    rw [jointCounts, smul_pairVec]
    push_cast
    rfl
  simp_rw [e]
  exact tendsto_pairVec hp hc

/-! ### Deterministic asymptotics -/

private theorem sum_inv_sq_le (N1 : ℕ) (hN1 : 1 ≤ N1) (n : ℕ) (hn : N1 ≤ n) :
    ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (N1 : ℝ) - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN1.trans hn
    have h : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    linarith

/-- **A contracting linear recursion with summable forcing tends to zero.** -/
private theorem dl_tendsto (e δ m : ℕ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (N0 : ℕ)
    (hrec : ∀ n, N0 ≤ n → e (n + 1) = m n * e n + δ n)
    (hm0 : ∀ n, N0 ≤ n → 0 ≤ m n) (hm1 : ∀ n, N0 ≤ n → m n ≤ 1 - c / ((n : ℝ) + 1))
    (hδ : ∀ n, N0 ≤ n → |δ n| ≤ C / ((n : ℝ) + 1) ^ 2) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  set N1 := max (max N0 1) K with hN1def
  have hN10 : N0 ≤ N1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN11 : 1 ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN1K : (K : ℝ) ≤ N1 := by exact_mod_cast le_max_right _ _
  have hN1pos : (0 : ℝ) < N1 := by exact_mod_cast hN11
  have hCN : C / N1 < ε / 2 := by
    rw [div_lt_iff₀ hN1pos]
    rw [div_lt_iff₀ hε] at hK
    nlinarith
  have claim : ∀ n, N1 ≤ n → |e n| ≤
      Real.exp (-(c * ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1))) * |e N1| +
        C * (1 / (N1 : ℝ) - 1 / (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hN0n : N0 ≤ n := hN10.trans hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN11.trans hn
      have hn0 : (0 : ℝ) < n := by linarith
      rw [hrec n hN0n, Finset.sum_Ico_succ_top hn]
      have hm := hm1 n hN0n
      have hm' := hm0 n hN0n
      have hcn : 0 < c / ((n : ℝ) + 1) := by positivity
      have hexp : m n ≤ Real.exp (-(c / ((n : ℝ) + 1))) := by
        have := Real.add_one_le_exp (-(c / ((n : ℝ) + 1)))
        linarith
      set X := Real.exp (-(c * ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1))) * |e N1| with hX
      have hX0 : 0 ≤ X := by positivity
      have hY0 : 0 ≤ C * (1 / (N1 : ℝ) - 1 / (n : ℝ)) := by
        refine mul_nonneg hC ?_
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hN1pos (by exact_mod_cast hn)
      have hd : C / ((n : ℝ) + 1) ^ 2 ≤ C * (1 / n - 1 / ((n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      calc |m n * e n + δ n| ≤ m n * |e n| + |δ n| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hm']
        _ ≤ m n * (X + C * (1 / (N1 : ℝ) - 1 / (n : ℝ))) + C / ((n : ℝ) + 1) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hm') (hδ n hN0n)
        _ ≤ Real.exp (-(c / ((n : ℝ) + 1))) * X + C * (1 / (N1 : ℝ) - 1 / (n : ℝ)) +
              C * (1 / n - 1 / ((n : ℝ) + 1)) := by
            have h1 : m n * X ≤ Real.exp (-(c / ((n : ℝ) + 1))) * X :=
              mul_le_mul_of_nonneg_right hexp hX0
            have h2 : m n * (C * (1 / (N1 : ℝ) - 1 / (n : ℝ))) ≤
                C * (1 / (N1 : ℝ) - 1 / (n : ℝ)) := by
              have : m n ≤ 1 := by linarith
              nlinarith
            nlinarith
        _ = Real.exp (-(c * (∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1) +
              1 / ((n : ℝ) + 1)))) * |e N1| + C * (1 / N1 - 1 / ((n + 1 : ℕ) : ℝ)) := by
            have he : -(c / ((n : ℝ) + 1)) + -(c * ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1)) =
                -(c * (∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) + 1))) := by ring
            rw [hX, ← mul_assoc, ← Real.exp_add, he]
            push_cast
            ring
  have hdiv : Tendsto (fun n => c * ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1)) atTop atTop := by
    refine Tendsto.const_mul_atTop hc ?_
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have e2 : ∀ n, ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) =
        ∑ k ∈ Finset.range N1, 1 / ((k : ℝ) + 1) + ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1) ∨
          n < N1 := by
      intro n
      by_cases hn : N1 ≤ n
      · exact Or.inl (Finset.sum_range_add_sum_Ico _ hn).symm
      · exact Or.inr (by omega)
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 h (b + ∑ k ∈ Finset.range N1, 1 / ((k : ℝ) + 1)),
      Filter.eventually_ge_atTop N1] with n hn hN
    rcases e2 n with h2 | h2
    · linarith
    · omega
  have hexp0 : Tendsto (fun n => Real.exp (-(c * ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1))) *
      |e N1|) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).mul_const |e N1|
    simpa using this
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hexp0) (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := claim n (le_of_max_le_left hn)
  have h2 := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have hn0 : (0 : ℝ) ≤ 1 / n := by positivity
  have h3 : C * (1 / (N1 : ℝ) - 1 / (n : ℝ)) ≤ C / N1 := by
    rw [div_eq_mul_one_div C (N1 : ℝ)]
    nlinarith
  have h4 := le_abs_self (Real.exp (-(c * ∑ k ∈ Finset.Ico N1 n, 1 / ((k : ℝ) + 1))) * |e N1|)
  linarith

private theorem Gw_succ_left (α lam : ℝ) {n j : ℕ} (h : j ≤ n) :
    Gw α lam (n + 1) j = Gw α lam n j * rho α lam n :=
  Finset.prod_Ico_succ_top h _

private theorem Gw_self (α lam : ℝ) (n : ℕ) : Gw α lam n n = 1 := by simp [Gw]

private theorem H_rec (α la lb : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Gw α la (n + 1) (j + 1) * Gw α lb (n + 1) (j + 1) =
      rho α la n * rho α lb n *
        ∑ j ∈ Finset.range n, Gw α la n (j + 1) * Gw α lb n (j + 1) + 1 := by
  rw [Finset.sum_range_succ, Gw_self, Gw_self, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ n := by simp at hj; omega
  rw [Gw_succ_left α la hj', Gw_succ_left α lb hj']
  ring

private theorem rho_mul_eq (α la lb : ℝ) (n : ℕ) (hD : (n : ℝ) + 2 - α ≠ 0) :
    rho α la n * rho α lb n =
      1 + (la + lb) / ((n : ℝ) + 2 - α) + la * lb / ((n : ℝ) + 2 - α) ^ 2 := by
  unfold rho
  field_simp
  ring

/-- **Cesàro limit of products of multipliers.** -/
private theorem H_tendsto {α la lb : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hla0 : la ≤ 0)
    (hla1 : -2 * (2 - α) ≤ la) (hlb0 : lb ≤ 0) (hlb1 : -2 * (2 - α) ≤ lb) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹ *
      ∑ j ∈ Finset.range n, Gw α la n (j + 1) * Gw α lb n (j + 1)) atTop
      (𝓝 (1 / (1 - la - lb))) := by
  set L := 1 / (1 - la - lb) with hLdef
  have hL1 : 1 ≤ 1 - la - lb := by linarith
  have hL0 : 0 < L := by positivity
  have hLs : L * (1 - la - lb) = 1 := by rw [hLdef]; field_simp
  clear_value L
  set H : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, Gw α la n (j + 1) * Gw α lb n (j + 1)
    with hH
  set e : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹ * H n - L with he
  suffices h : Tendsto e atTop (𝓝 0) by
    have := h.add_const L
    simpa [he] using this
  have hla4 : -4 ≤ la := by linarith [hα.1]
  have hlb4 : -4 ≤ lb := by linarith [hα.1]
  set m : ℕ → ℝ := fun n => ((n : ℝ) + 2) * (rho α la n * rho α lb n) / ((n : ℝ) + 3) with hm
  set δ : ℕ → ℝ := fun n =>
    (((n : ℝ) + 2) * (rho α la n * rho α lb n) * L + 1) / ((n : ℝ) + 3) - L with hδ
  refine dl_tendsto e δ m (c := 1 / 6) (C := 24 * L) (by norm_num) (by positivity) 40 ?_ ?_ ?_ ?_
  · intro n _
    simp only [he, hH, hm, hδ]
    rw [H_rec]
    generalize rho α la n * rho α lb n = x
    generalize ∑ j ∈ Finset.range n, Gw α la n (j + 1) * Gw α lb n (j + 1) = S
    push_cast
    field_simp
    ring
  · intro n hn
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : 0 < (n : ℝ) + 2 - α := by linarith [hα.2]
    have hra : 0 ≤ rho α la n := by
      unfold rho
      have : -1 ≤ la / ((n : ℝ) + 2 - α) := by rw [le_div_iff₀ hD]; linarith [hα.2]
      linarith
    have hrb : 0 ≤ rho α lb n := by
      unfold rho
      have : -1 ≤ lb / ((n : ℝ) + 2 - α) := by rw [le_div_iff₀ hD]; linarith [hα.2]
      linarith
    simp only [hm]
    positivity
  · intro n hn
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    set D : ℝ := (n : ℝ) + 2 - α with hDdef
    have hD : (n : ℝ) + 1 ≤ D := by linarith [hα.2]
    have hD0 : 0 < D := by linarith
    have hx : rho α la n * rho α lb n ≤ 1 + 16 / ((n : ℝ) + 1) ^ 2 := by
      rw [rho_mul_eq α la lb n hD0.ne']
      have h1 : (la + lb) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
      have h2 : la * lb ≤ 16 := by nlinarith
      have h3 : 0 ≤ la * lb := by nlinarith
      have h4 : la * lb / D ^ 2 ≤ 16 / ((n : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((n : ℝ) + 1) ^ 2 ≤ D ^ 2 := by nlinarith
        nlinarith
      linarith
    have hxp : 0 ≤ rho α la n * rho α lb n := by
      have hra : 0 ≤ rho α la n := by
        unfold rho
        have : -1 ≤ la / D := by rw [le_div_iff₀ hD0]; linarith
        linarith
      have hrb : 0 ≤ rho α lb n := by
        unfold rho
        have : -1 ≤ lb / D := by rw [le_div_iff₀ hD0]; linarith
        linarith
      positivity
    simp only [hm]
    rw [div_le_iff₀ (by positivity)]
    calc ((n : ℝ) + 2) * (rho α la n * rho α lb n)
        ≤ ((n : ℝ) + 2) * (1 + 16 / ((n : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ (1 - 1 / 6 / ((n : ℝ) + 1)) * ((n : ℝ) + 3) := by
          have e1 : ((n : ℝ) + 2) * (1 + 16 / ((n : ℝ) + 1) ^ 2) =
              ((n : ℝ) + 2) * (((n : ℝ) + 1) ^ 2 + 16) / ((n : ℝ) + 1) ^ 2 := by
            field_simp
          have e2 : (1 - 1 / 6 / ((n : ℝ) + 1)) * ((n : ℝ) + 3) =
              (6 * ((n : ℝ) + 1) - 1) * ((n : ℝ) + 3) / (6 * ((n : ℝ) + 1)) := by
            field_simp
          rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  · intro n hn
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    set D : ℝ := (n : ℝ) + 2 - α with hDdef
    have hD : (n : ℝ) + 1 ≤ D := by linarith [hα.2]
    have hD0 : 0 < D := by linarith
    have hδe : δ n = L * ((la + lb) * α / D + ((n : ℝ) + 2) * (la * lb) / D ^ 2) /
        ((n : ℝ) + 3) := by
      have h1 : δ n = (((n : ℝ) + 2) * (rho α la n * rho α lb n) * L + L * (1 - la - lb)) /
          ((n : ℝ) + 3) - L := by simp only [hδ, hLs]
      rw [h1, rho_mul_eq α la lb n hD0.ne', ← hDdef]
      have hα' : α = (n : ℝ) + 2 - D := by rw [hDdef]; ring
      rw [hα']
      field_simp
      ring
    rw [hδe]
    have h1 : |(la + lb) * α / D| ≤ 8 / ((n : ℝ) + 1) := by
      rw [abs_div, abs_of_pos hD0, div_le_div_iff₀ hD0 (by positivity), abs_mul]
      have ha8 : |la + lb| ≤ 8 := by rw [abs_le]; constructor <;> linarith
      have ha1 : |α| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
      have hm8 : |la + lb| * |α| ≤ 8 * 1 :=
        mul_le_mul ha8 ha1 (abs_nonneg _) (by norm_num)
      nlinarith [abs_nonneg (la + lb), abs_nonneg α]
    have h2 : |((n : ℝ) + 2) * (la * lb) / D ^ 2| ≤ 16 * ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
      have h3 : 0 ≤ la * lb := by nlinarith
      have h4 : la * lb ≤ 16 := by nlinarith
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((n : ℝ) + 1) ^ 2 ≤ D ^ 2 := by nlinarith
      have h5 : 0 ≤ (n : ℝ) + 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 h5]
    rw [abs_div, abs_mul, abs_of_pos hL0, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
    have h6 : |(la + lb) * α / D + ((n : ℝ) + 2) * (la * lb) / D ^ 2| ≤
        8 / ((n : ℝ) + 1) + 16 * ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    have h7 : 8 / ((n : ℝ) + 1) + 16 * ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 ≤
        24 * ((n : ℝ) + 3) / ((n : ℝ) + 1) ^ 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left (h6.trans h7) hL0.le
    rw [mul_div_assoc'] at h8
    rw [le_div_iff₀ (by positivity)] at h8
    nlinarith

/-- **Weighted Cesàro limits.** -/
private theorem kl_tendsto (h : ℕ → ℕ → ℝ) (hh : ∀ n j, |h n j| ≤ 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹ * ∑ j ∈ Finset.range n, h n j) atTop (𝓝 L))
    (c : ℕ → ℝ) {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹ * ∑ j ∈ Finset.range n, h n j * c j) atTop
      (𝓝 (L * c0)) := by
  have e : ∀ n : ℕ, ((n : ℝ) + 2)⁻¹ * ∑ j ∈ Finset.range n, h n j * c j =
      ((n : ℝ) + 2)⁻¹ * (∑ j ∈ Finset.range n, h n j) * c0 +
        ((n : ℝ) + 2)⁻¹ * ∑ j ∈ Finset.range n, h n j * (c j - c0) := by
    intro n
    have h1 : ∑ j ∈ Finset.range n, h n j * c j = (∑ j ∈ Finset.range n, h n j) * c0 +
        ∑ j ∈ Finset.range n, h n j * (c j - c0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    ring
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹ * ∑ j ∈ Finset.range n, h n j * (c j - c0))
      atTop (𝓝 0) := by
    have hces : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, |c j - c0|) atTop
        (𝓝 0) := by
      have := Filter.Tendsto.cesaro (Filter.Tendsto.abs (tendsto_sub_nhds_zero_iff.2 hc))
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) hces
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hs : |∑ j ∈ Finset.range n, h n j * (c j - c0)| ≤ ∑ j ∈ Finset.range n, |c j - c0| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      calc |h n j| * |c j - c0| ≤ 1 * |c j - c0| :=
            mul_le_mul_of_nonneg_right (hh n j) (abs_nonneg _)
        _ = |c j - c0| := one_mul _
    have hs0 : 0 ≤ ∑ j ∈ Finset.range n, |c j - c0| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      calc ((n : ℝ) + 2)⁻¹ * |∑ j ∈ Finset.range n, h n j * (c j - c0)|
          ≤ ((n : ℝ) + 2)⁻¹ * ∑ j ∈ Finset.range n, |c j - c0| :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ ((n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, |c j - c0| :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hn' (by linarith)) hs0
  simp_rw [e]
  have := (hL.mul_const c0).add hr
  simpa using this

/-- Limit of a normalised step law. -/
private noncomputable def limLaw (α : ℝ) (g : ℤ → ℤ → ℝ) : ℝ :=
  lawSum α g 1 (fordNu α) (fordMu α) + α * g 0 0

private theorem lawSum_tendsto {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (g : ℤ → ℤ → ℝ)
    {A C : ℕ → ℝ} (hA : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * A k) atTop (𝓝 (fordNu α)))
    (hC : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * C k) atTop (𝓝 (fordMu α))) :
    Tendsto (fun k : ℕ => lawSum α g ((k : ℝ) + 2) (A k) (C k) / ((k : ℝ) + 2 - α)) atTop
      (𝓝 (limLaw α g)) := by
  have e : ∀ k : ℕ, lawSum α g ((k : ℝ) + 2) (A k) (C k) / ((k : ℝ) + 2 - α) =
      ((k : ℝ) + 2) / ((k : ℝ) + 2 - α) *
          (lawSum α g 1 (((k : ℝ) + 2)⁻¹ * A k) (((k : ℝ) + 2)⁻¹ * C k) + α * g 0 0) -
        α * g 0 0 / ((k : ℝ) + 2 - α) := by
    intro k
    have h1 : (k : ℝ) + 2 - α ≠ 0 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith [hα.2]
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    simp only [lawSum]
    field_simp
    ring
  simp_rw [e]
  have hcont : Continuous (fun p : ℝ × ℝ => lawSum α g 1 p.1 p.2 + α * g 0 0) := by
    unfold lawSum
    fun_prop
  have h1 : Tendsto (fun k : ℕ => lawSum α g 1 (((k : ℝ) + 2)⁻¹ * A k)
      (((k : ℝ) + 2)⁻¹ * C k) + α * g 0 0) atTop (𝓝 (limLaw α g)) :=
    (hcont.tendsto _).comp (hA.prodMk_nhds hC)
  have hD : Tendsto (fun k : ℕ => (k : ℝ) + 2 - α) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ 2
      tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / ((k : ℝ) + 2 - α)) atTop (𝓝 1) := by
    have e2 : ∀ k : ℕ, ((k : ℝ) + 2) / ((k : ℝ) + 2 - α) = 1 + α / ((k : ℝ) + 2 - α) := by
      intro k
      have : (k : ℝ) + 2 - α ≠ 0 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith [hα.2]
      field_simp
      ring
    simp_rw [e2]
    have := (hD.const_div_atTop α).const_add 1
    simpa using this
  have h4 : Tendsto (fun k : ℕ => α * g 0 0 / ((k : ℝ) + 2 - α)) atTop (𝓝 0) :=
    hD.const_div_atTop _
  have := (h2.mul h1).sub h4
  simpa using this

/-- Limiting conditional covariance of two increment functionals. -/
private noncomputable def cinf (α : ℝ) (ga gb : ℤ → ℤ → ℝ) : ℝ :=
  limLaw α (fun x y => ga x y * gb x y) - limLaw α ga * limLaw α gb

private theorem sigma_eq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (t0 t1 : ℝ) :
    t0 ^ 2 * (1 / (1 - -(3 - 2 * α) - -(3 - 2 * α)) *
        cinf α (linG 1 (-(2 - α))) (linG 1 (-(2 - α)))) +
      2 * (t0 * (t0 * (2 - α) + t1)) * (1 / (1 - -(3 - 2 * α) - -(2 * (1 - α))) *
        cinf α (linG 1 (-(2 - α))) (linG 0 1)) +
      (t0 * (2 - α) + t1) ^ 2 * (1 / (1 - -(2 * (1 - α)) - -(2 * (1 - α))) *
        cinf α (linG 0 1) (linG 0 1)) =
    t0 * (fordTauSq α * t0 + fordRho α * t1) + t1 * (fordRho α * t0 + fordSigSq α * t1) := by
  have h1 : (3 - 2 * α) ≠ 0 := by linarith [hα.2]
  have h1' : (3 - α * 2) ≠ 0 := by linarith [hα.2]
  have h2 : (7 - 4 * α) ≠ 0 := by linarith [hα.2]
  have h2' : (7 - α * 4) ≠ 0 := by linarith [hα.2]
  have h3 : (5 - 4 * α) ≠ 0 := by linarith [hα.2]
  have h3' : (5 - α * 4) ≠ 0 := by linarith [hα.2]
  have h4 : (6 - 4 * α) ≠ 0 := by linarith [hα.2]
  have h4' : (6 - α * 4) ≠ 0 := by linarith [hα.2]
  have h5 : (1 - -(3 - 2 * α) - -(3 - 2 * α)) = 7 - 4 * α := by ring
  have h6 : (1 - -(3 - 2 * α) - -(2 * (1 - α))) = 6 - 4 * α := by ring
  have h7 : (1 - -(2 * (1 - α)) - -(2 * (1 - α))) = 5 - 4 * α := by ring
  rw [h5, h6, h7]
  simp only [cinf, limLaw, lawSum, linG, fordNu, fordMu, fordTauSq, fordRho, fordSigSq]
  push_cast
  field_simp
  ring

private theorem fordCov_posSemidef {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fordCov α).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [fordCov, Matrix.conjTranspose_apply]
  · have hK : 0 ≤ (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) := by
      have : 0 < 5 - 4 * α := by linarith [hα.2]
      have : 0 ≤ 1 - α := by linarith [hα.2]
      positivity
    set K := (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) with hKdef
    have h74 : 0 < 7 - 4 * α := by linarith [hα.2]
    set p := (-24 * α ^ 3 + 96 * α ^ 2 - 135 * α + 69) / (4 * (7 - 4 * α)) with hp
    set q := -(2 - α) * (1 - 2 * α) / 2 with hq
    have hσ : 0 ≤ 2 - α := by linarith [hα.2]
    have hdet : q ^ 2 ≤ p * (2 - α) := by
      rw [hp, hq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have ha0 := hα.1
      have ha1 := hα.2
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha1), mul_nonneg (mul_nonneg ha0 ha0)
        (sub_nonneg.2 ha1), mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 ha1)) (sub_nonneg.2 ha1)]
    have hp0 : 0 ≤ p := by
      rw [hp]
      refine div_nonneg ?_ (by positivity)
      nlinarith [hα.1, hα.2, mul_nonneg hα.1 hα.1]
    have e : dotProduct (star x) (Matrix.mulVec (fordCov α) x) =
        K * (p * x 0 ^ 2 + 2 * q * x 0 * x 1 + (2 - α) * x 1 ^ 2) := by
      simp [fordCov, fordTauSq, fordRho, fordSigSq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        ← hKdef]
      ring
    rw [e]
    refine mul_nonneg hK ?_
    nlinarith [sq_nonneg (p * x 0 + q * x 1), sq_nonneg (x 1), mul_nonneg hp0 (sq_nonneg (x 0)),
      mul_nonneg hσ (sq_nonneg (x 1)), sq_nonneg (q * x 0 + (2 - α) * x 1)]

private theorem goodInc_zero : goodInc 0 0 := Or.inl ⟨rfl, rfl⟩

private theorem prod_bound {ga gb : ℤ → ℤ → ℝ} {Ba Bb : ℝ}
    (hBa : ∀ x y, goodInc x y → |ga x y| ≤ Ba) (hBb : ∀ x y, goodInc x y → |gb x y| ≤ Bb) :
    ∀ x y, goodInc x y → |ga x y * gb x y| ≤ Ba * Bb := by
  intro x y h
  rw [abs_mul]
  exact mul_le_mul (hBa x y h) (hBb x y h) (abs_nonneg _)
    ((abs_nonneg _).trans (hBa 0 0 goodInc_zero))

/-- **Conditional covariance of two increment functionals at a node.** -/
private theorem integral_etaG_mul {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ga gb : ℤ → ℤ → ℝ}
    {Ba Bb : ℝ} (hBa : ∀ x y, goodInc x y → |ga x y| ≤ Ba)
    (hBb : ∀ x y, goodInc x y → |gb x y| ≤ Bb) (k : ℕ) (l r : PlaneTree ℕ) :
    ∫ u, etaG α ga k (.node l r) u * etaG α gb k (.node l r) u =
      lawSum α (fun x y => ga x y * gb x y) (nl (.node l r)) (pitchforkCount (.node l r))
          (cherryCount (.node l r)) / (nl (.node l r) - α) -
        lawSum α ga (nl (.node l r)) (pitchforkCount (.node l r)) (cherryCount (.node l r)) /
            (nl (.node l r) - α) *
          (lawSum α gb (nl (.node l r)) (pitchforkCount (.node l r))
            (cherryCount (.node l r)) / (nl (.node l r) - α)) := by
  set S : PlaneTree ℕ := .node l r with hS
  set ma := ∫ u, incG α ga k S u with hma
  set mb := ∫ u, incG α gb k S u with hmb
  have e : ∀ u, etaG α ga k S u * etaG α gb k S u =
      incG α (fun x y => ga x y * gb x y) k S u - ma * incG α gb k S u -
        mb * incG α ga k S u + ma * mb := fun u => by
    simp only [etaG, incG, hma, hmb]
    ring
  simp_rw [e]
  have i1 := integrable_incG α (prod_bound hBa hBb) k S
  have i2 := integrable_incG α hBb k S
  have i3 := integrable_incG α hBa k S
  rw [integral_add (f := fun u => incG α (fun x y => ga x y * gb x y) k S u -
      ma * incG α gb k S u - mb * incG α ga k S u) (g := fun _ => ma * mb)
      ((i1.sub (i2.const_mul ma)).sub (i3.const_mul mb)) (integrable_const _),
    integral_sub (f := fun u => incG α (fun x y => ga x y * gb x y) k S u -
      ma * incG α gb k S u) (g := fun u => mb * incG α ga k S u)
      (i1.sub (i2.const_mul ma)) (i3.const_mul mb),
    integral_sub (f := fun u => incG α (fun x y => ga x y * gb x y) k S u)
      (g := fun u => ma * incG α gb k S u) i1 (i2.const_mul ma),
    integral_const_mul, integral_const_mul, integral_const]
  rw [hma, hmb, hS, integral_incG_node α hα, integral_incG_node α hα, integral_incG_node α hα]
  simp
  ring

/-- Conditional covariance of the centred increments along the tree process. -/
private noncomputable def covProc {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval)
    (ga gb : ℤ → ℤ → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∫ u, etaG α ga j (fordTreeAux α U j ω) u * etaG α gb j (fordTreeAux α U j ω) u

private theorem covProc_tendsto {Ω : Type*} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {U : ℕ → Ω → unitInterval} {ga gb : ℤ → ℤ → ℝ} {Ba Bb : ℝ}
    (hBa : ∀ x y, goodInc x y → |ga x y| ≤ Ba) (hBb : ∀ x y, goodInc x y → |gb x y| ≤ Bb)
    {ω : Ω}
    (hA : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * pitchforkCount (fordTreeAux α U k ω)) atTop
      (𝓝 (fordNu α)))
    (hC : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹ * cherryCount (fordTreeAux α U k ω)) atTop
      (𝓝 (fordMu α))) :
    Tendsto (fun j => covProc α U ga gb j ω) atTop (𝓝 (cinf α ga gb)) := by
  have e : ∀ j, covProc α U ga gb j ω =
      lawSum α (fun x y => ga x y * gb x y) ((j : ℝ) + 2) (pitchforkCount (fordTreeAux α U j ω))
          (cherryCount (fordTreeAux α U j ω)) / ((j : ℝ) + 2 - α) -
        lawSum α ga ((j : ℝ) + 2) (pitchforkCount (fordTreeAux α U j ω))
            (cherryCount (fordTreeAux α U j ω)) / ((j : ℝ) + 2 - α) *
          (lawSum α gb ((j : ℝ) + 2) (pitchforkCount (fordTreeAux α U j ω))
            (cherryCount (fordTreeAux α U j ω)) / ((j : ℝ) + 2 - α)) := by
    intro j
    obtain ⟨⟨l, r, hlr⟩, hn⟩ := tree_shape α U j ω
    unfold covProc
    rw [hlr, integral_etaG_mul hα hBa hBb, ← hlr, hn]
    push_cast
    ring
  simp_rw [e]
  exact (lawSum_tendsto hα _ hA hC).sub
    ((lawSum_tendsto hα _ hA hC).mul (lawSum_tendsto hα _ hA hC))

private theorem integrable_etaG_mul (α : ℝ) {ga gb : ℤ → ℤ → ℝ} {Ba Bb : ℝ}
    (hBa : ∀ x y, goodInc x y → |ga x y| ≤ Ba) (hBb : ∀ x y, goodInc x y → |gb x y| ≤ Bb)
    (j : ℕ) (S : PlaneTree ℕ) :
    Integrable (fun u => etaG α ga j S u * etaG α gb j S u) volume :=
  bounded_integrable ((measurable_etaG α ga j S).mul (measurable_etaG α gb j S))
    (C := 2 * Ba * (2 * Bb)) (fun u => by
      rw [abs_mul, mul_assoc]
      have h1 := etaG_bound α hBa j S u
      have h2 := etaG_bound α hBb j S u
      have hb : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0 0 goodInc_zero)
      nlinarith [abs_nonneg (etaG α ga j S u), abs_nonneg (etaG α gb j S u)])

private theorem tendsto_inv_sqrt_add_two :
    Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))

private theorem inv_sqrt_sq (n : ℕ) : (Real.sqrt ((n : ℝ) + 2))⁻¹ ^ 2 = ((n : ℝ) + 2)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem integrable_etaG (α : ℝ) {g : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : ∀ x y, goodInc x y → |g x y| ≤ B) (k : ℕ) (S : PlaneTree ℕ) :
    Integrable (etaG α g k S) volume :=
  bounded_integrable (measurable_etaG α g k S) (etaG_bound α hB k S)

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Characteristic functions of the normalised joint counts** (measurable noise). -/
private theorem clt_charFun {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i))
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (t0 t1 : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((((Real.sqrt ((n : ℝ) + 2))⁻¹ *
        (t0 * ((pitchforkCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordNu α) +
          t1 * ((cherryCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordMu α)) : ℝ) : ℂ) *
        Complex.I) ∂P) atTop
      (𝓝 (Complex.exp ((-((t0 * (fordTauSq α * t0 + fordRho α * t1) +
        t1 * (fordRho α * t0 + fordSigSq α * t1)) / 2) : ℝ) : ℂ))) := by
  set l1 : ℝ := -(3 - 2 * α) with hl1
  set l2 : ℝ := -(2 * (1 - α)) with hl2
  have hl10 : l1 ≤ 0 := by rw [hl1]; linarith [hα.2]
  have hl11 : -2 * (2 - α) ≤ l1 := by rw [hl1]; linarith [hα.2]
  have hl20 : l2 ≤ 0 := by rw [hl2]; linarith [hα.2]
  have hl21 : -2 * (2 - α) ≤ l2 := by rw [hl2]; linarith [hα.1]
  set g1 := linG 1 (-(2 - α)) with hg1
  set g2 := linG 0 1 with hg2
  set B1 : ℝ := |1| + |-(2 - α)| with hB1
  set B2 : ℝ := |0| + |1| with hB2
  have hbd1 : ∀ x y, goodInc x y → |g1 x y| ≤ B1 := linG_bound _ _
  have hbd2 : ∀ x y, goodInc x y → |g2 x y| ≤ B2 := linG_bound _ _
  have hB10 : 0 ≤ B1 := by positivity
  have hB20 : 0 ≤ B2 := by positivity
  set s2 : ℝ := t0 * (2 - α) + t1 with hs2
  set f : ℕ → ℕ → PlaneTree ℕ → unitInterval → ℝ := fun n j S u =>
    (Real.sqrt ((n : ℝ) + 2))⁻¹ * (t0 * Gw α l1 n (j + 1) * etaG α g1 j S u +
      s2 * Gw α l2 n (j + 1) * etaG α g2 j S u) with hf
  set M : ℝ := |t0| * (2 * B1) + |s2| * (2 * B2) with hM
  set ε : ℕ → ℝ := fun n => (Real.sqrt ((n : ℝ) + 2))⁻¹ * M with hε
  have hfm : ∀ n k S, Measurable (f n k S) := fun n k S =>
    measurable_const.mul (((measurable_etaG α g1 k S).const_mul _).add
      ((measurable_etaG α g2 k S).const_mul _))
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_add_two.mul_const M
  have hfb : ∀ n k S u, |f n k S u| ≤ ε n := by
    intro n k S u
    simp only [hf, hε]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt ((n : ℝ) + 2))⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      have := abs_Gw_le hα hl10 hl11 n (k + 1)
      have := etaG_bound α hbd1 k S u
      have : |t0| * |Gw α l1 n (k + 1)| ≤ |t0| * 1 :=
        mul_le_mul_of_nonneg_left (abs_Gw_le hα hl10 hl11 n (k + 1)) (abs_nonneg _)
      nlinarith [abs_nonneg t0, abs_nonneg (Gw α l1 n (k + 1)), abs_nonneg (etaG α g1 k S u)]
    · rw [abs_mul, abs_mul]
      have := etaG_bound α hbd2 k S u
      have : |s2| * |Gw α l2 n (k + 1)| ≤ |s2| * 1 :=
        mul_le_mul_of_nonneg_left (abs_Gw_le hα hl20 hl21 n (k + 1)) (abs_nonneg _)
      nlinarith [abs_nonneg s2, abs_nonneg (Gw α l2 n (k + 1)), abs_nonneg (etaG α g2 k S u)]
  have hK : ∀ n : ℕ, n * ε n ^ 2 ≤ M ^ 2 := by
    intro n
    simp only [hε]
    rw [mul_pow, inv_sqrt_sq]
    have h1 : (n : ℝ) * ((n : ℝ) + 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    calc (n : ℝ) * (((n : ℝ) + 2)⁻¹ * M ^ 2) = ((n : ℝ) * ((n : ℝ) + 2)⁻¹) * M ^ 2 := by ring
      _ ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = M ^ 2 := one_mul _
  have hmean : ∀ n k S, ∫ u, f n k S u = 0 := by
    intro n k S
    simp only [hf]
    rw [integral_const_mul, integral_add (f := fun u => t0 * Gw α l1 n (k + 1) * etaG α g1 k S u)
      (g := fun u => s2 * Gw α l2 n (k + 1) * etaG α g2 k S u)
      ((integrable_etaG α hbd1 k S).const_mul _) ((integrable_etaG α hbd2 k S).const_mul _)]
    rw [integral_const_mul, integral_const_mul, integral_etaG α hbd1, integral_etaG α hbd2]
    simp
  set σ2 : ℝ := t0 ^ 2 * (1 / (1 - l1 - l1) * cinf α g1 g1) +
      2 * (t0 * (t0 * (2 - α) + t1)) * (1 / (1 - l1 - l2) * cinf α g1 g2) +
      (t0 * (2 - α) + t1) ^ 2 * (1 / (1 - l2 - l2) * cinf α g2 g2) with hσ2
  have hvar : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range n,
      ∫ u, f n k (fordTreeAux α U k ω) u ^ 2) atTop (𝓝 σ2) := by
    filter_upwards [slln_counts hUm hU hunif hα] with ω ⟨hA, hC⟩
    have e : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u, f n k (fordTreeAux α U k ω) u ^ 2 =
        t0 ^ 2 * (((n : ℝ) + 2)⁻¹ * ∑ k ∈ Finset.range n,
          Gw α l1 n (k + 1) * Gw α l1 n (k + 1) * covProc α U g1 g1 k ω) +
        2 * (t0 * (t0 * (2 - α) + t1)) * (((n : ℝ) + 2)⁻¹ * ∑ k ∈ Finset.range n,
          Gw α l1 n (k + 1) * Gw α l2 n (k + 1) * covProc α U g1 g2 k ω) +
        (t0 * (2 - α) + t1) ^ 2 * (((n : ℝ) + 2)⁻¹ * ∑ k ∈ Finset.range n,
          Gw α l2 n (k + 1) * Gw α l2 n (k + 1) * covProc α U g2 g2 k ω) := by
      intro n
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      set S := fordTreeAux α U k ω
      have e2 : ∀ u, f n k S u ^ 2 = ((n : ℝ) + 2)⁻¹ *
          ((t0 * Gw α l1 n (k + 1)) ^ 2 * (etaG α g1 k S u * etaG α g1 k S u) +
            2 * (t0 * Gw α l1 n (k + 1)) * (s2 * Gw α l2 n (k + 1)) *
              (etaG α g1 k S u * etaG α g2 k S u) +
            (s2 * Gw α l2 n (k + 1)) ^ 2 * (etaG α g2 k S u * etaG α g2 k S u)) := by
        intro u
        simp only [hf]
        rw [mul_pow, inv_sqrt_sq]
        ring
      simp_rw [e2]
      have i11 := integrable_etaG_mul α hbd1 hbd1 k S
      have i12 := integrable_etaG_mul α hbd1 hbd2 k S
      have i22 := integrable_etaG_mul α hbd2 hbd2 k S
      rw [integral_const_mul, integral_add
        (f := fun u => (t0 * Gw α l1 n (k + 1)) ^ 2 * (etaG α g1 k S u * etaG α g1 k S u) +
          2 * (t0 * Gw α l1 n (k + 1)) * (s2 * Gw α l2 n (k + 1)) *
            (etaG α g1 k S u * etaG α g2 k S u))
        (g := fun u => (s2 * Gw α l2 n (k + 1)) ^ 2 * (etaG α g2 k S u * etaG α g2 k S u))
        ((i11.const_mul _).add (i12.const_mul _)) (i22.const_mul _),
        integral_add (f := fun u => (t0 * Gw α l1 n (k + 1)) ^ 2 *
          (etaG α g1 k S u * etaG α g1 k S u))
        (g := fun u => 2 * (t0 * Gw α l1 n (k + 1)) * (s2 * Gw α l2 n (k + 1)) *
            (etaG α g1 k S u * etaG α g2 k S u)) (i11.const_mul _) (i12.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [covProc, S, hs2]
      ring
    simp_rw [e]
    have k11 := kl_tendsto (fun n k => Gw α l1 n (k + 1) * Gw α l1 n (k + 1))
      (fun n k => by
        exact abs_mul_le_one (abs_Gw_le hα hl10 hl11 _ _) (abs_Gw_le hα hl10 hl11 _ _))
      (H_tendsto hα hl10 hl11 hl10 hl11) _ (covProc_tendsto hα hbd1 hbd1 hA hC)
    have k12 := kl_tendsto (fun n k => Gw α l1 n (k + 1) * Gw α l2 n (k + 1))
      (fun n k => by
        exact abs_mul_le_one (abs_Gw_le hα hl10 hl11 _ _) (abs_Gw_le hα hl20 hl21 _ _))
      (H_tendsto hα hl10 hl11 hl20 hl21) _ (covProc_tendsto hα hbd1 hbd2 hA hC)
    have k22 := kl_tendsto (fun n k => Gw α l2 n (k + 1) * Gw α l2 n (k + 1))
      (fun n k => by
        exact abs_mul_le_one (abs_Gw_le hα hl20 hl21 _ _) (abs_Gw_le hα hl20 hl21 _ _))
      (H_tendsto hα hl20 hl21 hl20 hl21) _ (covProc_tendsto hα hbd2 hbd2 hA hC)
    exact ((k11.const_mul _).add (k12.const_mul _)).add (k22.const_mul _)
  have hclt := markov_clt (m := filt U) (P := P) (fun j k h => filt_mono U h) (filt_le hUm)
    (fun k => hUm (k + 2)) (fun k => measurable_U_filt U (by omega))
    (fun k => (hunif (k + 2)).map_eq) (fun k => indep_filt hUm hU k) (measurable_tree α U)
    f hfm ε hεt hfb (M ^ 2) hK hmean σ2 hvar
  -- the deterministic remainder
  set w1 : ℝ := 1 * pitchforkCount initTree + -(2 - α) * cherryCount initTree -
    -(1 - α) / 2 * 2 - -(1 - α) * α / (2 * (3 - 2 * α)) with hw1
  set w2 : ℝ := 0 * pitchforkCount initTree + 1 * cherryCount initTree -
    (1 - α) / (3 - 2 * α) * 2 - α / (2 * (3 - 2 * α)) with hw2
  set r : ℕ → ℝ := fun n => (Real.sqrt ((n : ℝ) + 2))⁻¹ *
    (t0 * (Gw α l1 n 0 * w1 + -(1 - α) * α / (2 * (3 - 2 * α))) +
      s2 * (Gw α l2 n 0 * w2 + α / (2 * (3 - 2 * α)))) with hr
  have hrt : Tendsto r atTop (𝓝 0) := by
    set R : ℝ := |t0| * (|w1| + |-(1 - α) * α / (2 * (3 - 2 * α))|) +
      |s2| * (|w2| + |α / (2 * (3 - 2 * α))|)
    have hR : Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 2))⁻¹ * R) atTop (𝓝 0) := by
      simpa using tendsto_inv_sqrt_add_two.mul_const R
    refine squeeze_zero_norm (fun n => ?_) hR
    simp only [hr]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
      (0 : ℝ) < (Real.sqrt ((n : ℝ) + 2))⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have g1b := abs_Gw_le hα hl10 hl11 n 0
    have g2b := abs_Gw_le hα hl20 hl21 n 0
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
        (abs_nonneg _)
      rw [abs_mul]
      nlinarith [abs_nonneg w1, abs_nonneg (Gw α l1 n 0)]
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
        (abs_nonneg _)
      rw [abs_mul]
      nlinarith [abs_nonneg w2, abs_nonneg (Gw α l2 n 0)]
  have hid : ∀ n : ℕ, ∀ ω, (Real.sqrt ((n : ℝ) + 2))⁻¹ *
      (t0 * ((pitchforkCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordNu α) +
        t1 * ((cherryCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordMu α)) =
      ∑ k ∈ Finset.range n, f n k (fordTreeAux α U k ω) (U (k + 2) ω) + r n := by
    intro n ω
    have h1 := W_sol hα U (heig1 α) (ha1 α) (hb1 hα) n ω
    have h2 := W_sol hα U (heig2 α) (ha2 hα) (hb2 hα) n ω
    have hν : fordNu α = -(1 - α) / 2 + (2 - α) * ((1 - α) / (3 - 2 * α)) := by
      have : (3 - 2 * α) ≠ 0 := by linarith [hα.2]
      have h2D : 2 * (3 - 2 * α) ≠ 0 := mul_ne_zero two_ne_zero this
      have hx : (1 - α) / (3 - 2 * α) * (3 - 2 * α) = 1 - α := div_mul_cancel₀ _ this
      have hy : fordNu α * (2 * (3 - 2 * α)) = 1 - α := div_mul_cancel₀ _ h2D
      apply mul_right_cancel₀ h2D
      linear_combination hy - (2 - α) * 2 * hx
    have hμ : fordMu α = (1 - α) / (3 - 2 * α) := rfl
    simp only [hf, hr, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Zp] at h1 h2
    rw [hν, hμ]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← hl1, ← hl2] at *
    linear_combination (Real.sqrt ((n : ℝ) + 2))⁻¹ * t0 * h1 +
      (Real.sqrt ((n : ℝ) + 2))⁻¹ * s2 * h2
  have e3 : ∀ n : ℕ, ∫ ω, Complex.exp ((((Real.sqrt ((n : ℝ) + 2))⁻¹ *
      (t0 * ((pitchforkCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordNu α) +
        t1 * ((cherryCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordMu α)) : ℝ) : ℂ) *
      Complex.I) ∂P = Complex.exp (((r n : ℝ) : ℂ) * Complex.I) * ∫ ω, Complex.exp
        (((∑ k ∈ Finset.range n, f n k (fordTreeAux α U k ω) (U (k + 2) ω) : ℝ) : ℂ) *
          Complex.I) ∂P := by
    intro n
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hid n ω, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e3]
  have hlim : Tendsto (fun n : ℕ => Complex.exp (((r n : ℝ) : ℂ) * Complex.I)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (((r n : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp hrt).mul_const Complex.I
      simpa using this
    have h := (Complex.continuous_exp.tendsto 0).comp this
    rw [Complex.exp_zero] at h
    exact h
  have hfin := hlim.mul hclt
  rw [one_mul] at hfin
  have hσ : σ2 = t0 * (fordTauSq α * t0 + fordRho α * t1) +
      t1 * (fordRho α * t0 + fordSigSq α * t1) := sigma_eq hα t0 t1
  rw [← hσ]
  exact hfin

/-! ### Assembly -/

private theorem measurable_fordTree {Ω : Type*} [mΩ : MeasurableSpace Ω] (α : ℝ)
    {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i)) (n : ℕ) :
    Measurable (fordTree α U n) := by
  rcases n with _ | _ | n
  · exact measurable_const
  · exact measurable_const
  · exact (measurable_tree α U n).mono (filt_le hUm n) le_rfl

private theorem measurable_jointCounts {Ω : Type*} [mΩ : MeasurableSpace Ω] (α : ℝ)
    {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i)) (n : ℕ) :
    Measurable (jointCounts α U n) :=
  (Measurable.of_discrete (f := fun T : PlaneTree ℕ =>
    pairVec (pitchforkCount T : ℝ) (cherryCount T : ℝ))).comp (measurable_fordTree α hUm n)

private theorem inner_pairVec (a c : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pairVec a c) t = a * t 0 + c * t 1 := by
  simp only [pairVec, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem clt_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → unitInterval} (hUm : ∀ i, Measurable (U i))
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
        (jointCounts α U n ω - ((n : ℝ) • fordMean α)))
      atTop id (fun _ => P) (multivariateGaussian 0 (fordCov α)) := by
  have hXm : ∀ n : ℕ, Measurable (fun ω => (Real.sqrt (n : ℝ))⁻¹ •
      (jointCounts α U n ω - ((n : ℝ) • fordMean α))) := fun n => by
    have h := measurable_jointCounts α hUm n
    fun_prop
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hXm n).aemeasurable)
    measurable_id.aemeasurable fun t => ?_
  rw [Measure.map_id, charFun_multivariateGaussian (fordCov_posSemidef hα)]
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have e : ∀ n : ℕ, charFun (P.map (fun ω => (Real.sqrt ((n + 2 : ℕ) : ℝ))⁻¹ •
      (jointCounts α U (n + 2) ω - (((n + 2 : ℕ) : ℝ) • fordMean α)))) t =
      ∫ ω, Complex.exp ((((Real.sqrt ((n : ℝ) + 2))⁻¹ *
        (t 0 * ((pitchforkCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordNu α) +
          t 1 * ((cherryCount (fordTreeAux α U n ω) : ℝ) - ((n : ℝ) + 2) * fordMu α)) : ℝ) :
            ℂ) * Complex.I) ∂P := by
    intro n
    rw [charFun_apply, integral_map (hXm (n + 2)).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    congr 3
    rw [inner_smul_left, jointCounts,
      show fordTree α U (n + 2) ω = fordTreeAux α U n ω from rfl, fordMean, smul_pairVec, show
      ∀ a b c d : ℝ, pairVec a b - pairVec c d = pairVec (a - c) (b - d) from fun a b c d => by
        ext i; fin_cases i <;> simp [pairVec], inner_pairVec]
    simp only [RCLike.conj_to_real]
    push_cast
    ring
  simp_rw [e]
  have h := clt_charFun hUm hU hunif hα (t 0) (t 1)
  convert h using 2
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, fordCov]

private theorem fordTreeAux_congr {Ω : Type*} (α : ℝ) {U U' : ℕ → Ω → unitInterval} {ω : Ω}
    (h : ∀ i, U i ω = U' i ω) (k : ℕ) : fordTreeAux α U k ω = fordTreeAux α U' k ω := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fordTreeAux_succ, fordTreeAux_succ, ih, h]

private theorem jointCounts_congr {Ω : Type*} (α : ℝ) {U U' : ℕ → Ω → unitInterval} {ω : Ω}
    (h : ∀ i, U i ω = U' i ω) (n : ℕ) : jointCounts α U n ω = jointCounts α U' n ω := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · simp only [jointCounts, fordTree, fordTreeAux_congr α h n]

/-- **Joint limit law of cherries and pitchforks under Ford's alpha model.**
For every `α ∈ [0, 1]`, with `(Aₙ, Cₙ)` the pitchfork and cherry counts of the
Ford tree `Tₙ` built from i.i.d. uniform noise: `(Aₙ, Cₙ) / n → (ν, μ)` almost
surely, and `((Aₙ, Cₙ) - n * (ν, μ)) / √n` converges in distribution to the
centred bivariate normal with covariance `S`. The cases `α = 0`, `α = 1 / 2` and
`α = 1` are the Yule, uniform (PDA) and comb models.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2. -/
public theorem ford_alpha_joint_limit_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ • jointCounts α U n ω) atTop
      (𝓝 (fordMean α))) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
        (jointCounts α U n ω - ((n : ℝ) • fordMean α)))
      atTop id (fun _ => P) (multivariateGaussian 0 (fordCov α))
    := by
  set U' : ℕ → Ω → unitInterval := fun i => (hunif i).aemeasurable.mk (U i) with hU'
  have hU'm : ∀ i, Measurable (U' i) := fun i => (hunif i).aemeasurable.measurable_mk
  have hae : ∀ i, U i =ᵐ[P] U' i := fun i => (hunif i).aemeasurable.ae_eq_mk
  have hU'i : iIndepFun U' P := (iIndepFun_congr hae).1 hU
  have hunif' : ∀ n, HasLaw (U' n) volume P := fun n => (hunif n).congr (hae n).symm
  have hall : ∀ᵐ ω ∂P, ∀ i, U i ω = U' i ω := ae_all_iff.2 hae
  refine ⟨?_, ?_⟩
  · filter_upwards [slln_joint hU'm hU'i hunif' hα, hall] with ω hω hωU
    simp_rw [jointCounts_congr α hωU]
    exact hω
  · refine (clt_joint hU'm hU'i hunif' hα).congr (fun n => ?_) (Filter.EventuallyEq.refl _ _)
    filter_upwards [hall] with ω hω
    simp only [jointCounts_congr α hω]

end WantedExt.Biology.FordAlphaCherryPitchforkWanted

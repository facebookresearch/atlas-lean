/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import Domains.Biology.Phylogenetics.ReconciliationRegraftSites
import Lean.Elab.Tactic.Omega

/-!
# Regrafting, rerooting, and reconciliation scores

A fixed cut leaves two nonempty components. Regraft positions, including the edge above the
remaining root, are indexed by the remaining tree itself. Its parent–child links are NNI moves;
they are not *all* the NNI links. `fourLeaf_triangle` separates these notions using four distinct
gene leaves. The scoring walk needs only the parent–child links.

Gene identifiers need not be species identifiers. A species node can be represented by the set
of species edges on its root path: intersection gives the LCA and cardinality gives depth.
The algorithms take this meet and depth as queries, so they also work with a preprocessed LCA
index. Operation counts are vertex visits, not costs of an arbitrary implementation of a query.

Sources: R. Chaudhary, J. G. Burleigh and O. Eulenstein, *Efficient error correction algorithms
for gene tree reconciliation based on duplication, duplication and loss, and deep coalescence*,
BMC Bioinformatics 13 (Suppl 10), S11 (2012), doi:10.1186/1471-2105-13-S10-S11.
-/

@[expose] public section

namespace Phylogenetics.ReconciliationSearch

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (leaf node)

/-- The three objectives: duplications, duplications plus losses, or deep coalescences.
Hypotheses: comparison with one fixed species tree.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 3–5. -/
inductive Model where
  /-- Count duplication events.
  Hypotheses: the child and parent LCA images determine an event.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 3. -/
  | duplication
  /-- Count duplications plus losses.
  Hypotheses: distances count species-tree edges.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 4. -/
  | duplicationLoss
  /-- Count extra lineages.
  Hypotheses: covered species leaves; subtract the species edge count from the lineage total.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 5. -/
  | deepCoalescence
  deriving DecidableEq

/-- Local reconciliation cost for children with images `a,b` and parent `p = a ⊓ b`.
Duplication tests equality with either child. Loss is zero if both equal the parent and
otherwise sums the absolute deviations of the two edge distances from one. The local
deep-coalescence contribution is the sum of the distances, before the global offset.
Hypotheses: for species-tree use, meet is LCA (ancestry ordered by root-path inclusion) and
`depth` counts root-path edges. The formula itself is defined on any decidable meet semilattice.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1 and 3–5. -/
def localCost {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (a b : σ) : ℤ :=
  let p := a ⊓ b
  let d : ℤ := if p = a ∨ p = b then 1 else 0
  let da : ℤ := (depth a : ℤ) - depth p
  let db : ℤ := (depth b : ℤ) - depth p
  match k with
  | .duplication => d
  | .duplicationLoss => d + if p = a ∧ p = b then 0 else |da - 1| + |db - 1|
  | .deepCoalescence => da + db

/-- Join two cached components: take the LCA of their images and add their internal costs
and the local cost of their new parent.
Hypotheses: an objective, species depth query and child (image, score) pairs.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1 and 3–5. -/
def join {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (a b : σ × ℤ) : σ × ℤ :=
  (a.1 ⊓ b.1, a.2 + b.2 + localCost k depth a.1 b.1)

/-- Bottom-up LCA image and unnormalized score: leaves have their mapped species and zero
cost, and every internal vertex joins the summaries of its children.
Hypotheses: any full binary gene tree and leaf map `lab`; in a reconciliation, `lab` maps to
species leaves, meet is species LCA, and `depth` counts species-tree edges from the root.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1–5 and Algorithm 2. -/
def summary {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (lab : α → σ) : PlaneTree α → σ × ℤ
  | leaf a => (lab a, 0)
  | node l r => join k depth (summary k depth lab l) (summary k depth lab r)

/-- Total reconciliation score. Subtract the number of species-tree *edges* for DC only.
Hypotheses: for biological interpretation the leaf map covers the species leaves, `e` is
the species edge count, and meet/depth are the species LCA/root depth queries.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1–5, in particular Definition 5. -/
def score {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (lab : α → σ) (e : ℕ) (t : PlaneTree α) : ℤ :=
  (summary k depth lab t).2 - (if k = .deepCoalescence then (e : ℤ) else 0)

/-- Cache the image and internal score of every subtree in one bottom-up pass.
Hypotheses: an objective, a species depth query, and a leaf map into a decidable meet semilattice.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, initialization. -/
def cache {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (lab : α → σ) : PlaneTree α → Survey (σ × ℤ)
  | leaf a => .tip (lab a, 0)
  | node l r =>
    let a := cache k depth lab l
    let b := cache k depth lab r
    .fork (join k depth a.value b.value) a b

private theorem cache_value {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (t : PlaneTree α) :
    (cache k d f t).value = summary k d f t := by
  induction t with
  | leaf a => rfl
  | node l r il ir => exact congrArg₂ (join k d) il ir

private theorem plug_diff {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (c : List (Bool × PlaneTree α))
    (t u : PlaneTree α) (h : (summary k d f t).1 = (summary k d f u).1) :
    (summary k d f (plug c t)).2 - (summary k d f (plug c u)).2 =
      (summary k d f t).2 - (summary k d f u).2 := by
  induction c generalizing t u with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨b, s⟩ := a
    cases b
    · simp only [plug, Bool.false_eq_true, ↓reduceIte]
      rw [ih (node t s) (node u s) (by simp only [summary, join, h])]
      simp only [summary, join, h]
      omega
    · simp only [plug, ↓reduceIte]
      rw [ih (node s t) (node s u) (by simp only [summary, join, h])]
      simp only [summary, join, h]
      omega

/-- The signed two-vertex update for moving a graft down to child `b` (`false`: left).
With moved image `m` and child images `l,r`, subtract the old two local costs and add
the new two; every term uses only cached images, LCA and depth queries.
Hypotheses: one of the three models, a species depth query and three cached LCA images.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemmas 2–5 and Theorem 2. -/
def edgeDelta {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (b : Bool) (m l r : σ) : ℤ :=
  (if b then localCost k d m r + localCost k d l (m ⊓ r)
   else localCost k d m l + localCost k d (m ⊓ l) r) -
    (localCost k d l r + localCost k d m (l ⊓ r))

/-- For either child, the total score difference in any surrounding context equals the
signed two-vertex update; normalization (including the DC offset) cancels.
Hypotheses: same species index, objective, leaf map, edge count and context before and after
moving `v` one position down the fork `l,r`.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Theorem 2 and Figure 2(b). -/
theorem score_down {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (c : List (Bool × PlaneTree α))
    (b : Bool) (v l r : PlaneTree α) :
    score k d f e (plug c (if b then node l (node v r) else node (node v l) r)) -
        score k d f e (plug c (node v (node l r))) =
      edgeDelta k d b (summary k d f v).1 (summary k d f l).1 (summary k d f r).1 := by
  unfold score
  rw [show ∀ a b z : ℤ, a - z - (b - z) = a - b by omega]
  rw [plug_diff k d f c _ _ (by cases b <;> simp [summary, join, inf_assoc, inf_left_comm])]
  cases b <;> simp only [edgeDelta, summary, join, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Preorder scoring from cached images: retain the starting score `z` at this position
and add the appropriate signed edge update before each recursive descent.
Hypotheses: cached residual tree, moved image `m`, objective and species depth; exactness
requires a consistent cache and a correct initial score, as in `regraftScores_correct`.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1 and Theorems 2–3. -/
def regraftScores {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (m : σ) (z : ℤ) : Survey (σ × ℤ) → Survey ℤ
  | .tip _ => .tip z
  | .fork _ l r => .fork z
      (regraftScores k d m (z + edgeDelta k d false m l.value.1 r.value.1) l)
      (regraftScores k d m (z + edgeDelta k d true m l.value.1 r.value.1) r)

/-- Every entry computed by incremental regrafting equals the score from rescoring the
corresponding complete candidate. The root candidate regrafts above the residual root.
Hypotheses: same model, species index, gene leaf map and edge count throughout, any two
nonempty components `v,t` and any surrounding sibling context `c`.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, Theorems 2–3 and Lemma 6. -/
theorem regraftScores_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α)
    (c : List (Bool × PlaneTree α)) :
    regraftScores k d (summary k d f v).1 (score k d f e (plug c (node v t))) (cache k d f t) =
      (grafts v c t).map (score k d f e) := by
  induction t generalizing c with
  | leaf a => rfl
  | node l r il ir =>
    simp only [cache, regraftScores, cache_value, grafts, Survey.map]
    congr 1
    · rw [← il ((false, r) :: c)]
      congr 1
      have h := score_down k d f e c false v l r
      simp only [plug, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega
    · rw [← ir ((true, l) :: c)]
      congr 1
      have h := score_down k d f e c true v l r
      simp only [plug, ↓reduceIte] at h ⊢
      omega

/-- Enumerate all rootings on the side `t` of a root edge. Its opposite side is `out`.
Moving the root down to `l` makes `(r,out)` the opposite side, and conversely for `r`.
Hypotheses: both sides are nonempty rooted binary trees on the same label type.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def orient {α : Type*} (out : PlaneTree α) : PlaneTree α → Survey (PlaneTree α)
  | leaf a => .tip (node (leaf a) out)
  | node l r => .fork (node (node l r) out) (orient (node r out) l) (orient (node l out) r)

/-- All permitted rerootings of a pruned tree: the original root, then every incident
edge in either original root branch. Both original child edges reproduce the original
unordered topology, so repetitions are retained; a singleton has just one rooting.
Hypotheses: any nonempty rooted full binary pruned tree.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12. -/
def rootings {α : Type*} : PlaneTree α → Survey (PlaneTree α)
  | leaf a => .tip (leaf a)
  | node l r => .fork (node l r) (orient r l) (orient l r)

/-- Top-down rerooting with a cached opposite component: both child calls build their
new opposite summary by a single join.
Hypotheses: fixed cost model and depth query, summaries for the focus and opposite side.
Sources: derived from Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def orientCache {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (out : σ × ℤ) : Survey (σ × ℤ) → Survey (σ × ℤ)
  | .tip v => .tip (join k d v out)
  | .fork v l r => .fork (join k d v out)
      (orientCache k d (join k d r.value out) l) (orientCache k d (join k d l.value out) r)

/-- Summaries for all rerootings from a bottom-up cache. A top-down pass carries the
opposite-side summary, performing a bounded number of joins per visited vertex.
Hypotheses: one objective, a depth query and a consistent cache for the pruned component.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def rootingScores {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) : Survey (σ × ℤ) → Survey (σ × ℤ)
  | .tip a => .tip a
  | .fork v l r => .fork v (orientCache k d r.value l) (orientCache k d l.value r)

private theorem orient_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (out t : PlaneTree α) :
    orientCache k d (summary k d f out) (cache k d f t) = (orient out t).map (summary k d f) := by
  induction t generalizing out with
  | leaf a => rfl
  | node l r il ir =>
    simp only [cache, orientCache, cache_value, orient, Survey.map, summary]
    exact congrArg₂ (Survey.fork _) (il (node r out)) (ir (node l out))

/-- The cached rerooting pass returns exactly the image and internal score obtained by
rescoring every rooting from scratch, including the singleton and repeated original rootings.
Hypotheses: the same objective, depth query, leaf map and pruned tree in both evaluations.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and the analysis after Lemma 8. -/
theorem rootingScores_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v : PlaneTree α) :
    rootingScores k d (cache k d f v) = (rootings v).map (summary k d f) := by
  cases v with
  | leaf a => rfl
  | node l r => simp only [cache, rootingScores, cache_value, rootings, Survey.map, summary,
      orient_correct]

private theorem orient_image {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (out t : PlaneTree α) :
    ∀ w ∈ (orient out t).preorder,
      (summary k d f w).1 = (summary k d f t).1 ⊓ (summary k d f out).1 := by
  induction t generalizing out with
  | leaf a => simp [orient, Survey.preorder, summary, join]
  | node l r il ir =>
    simp only [orient, Survey.preorder, List.mem_cons, List.mem_append]
    rintro w (rfl | hl | hr)
    · rfl
    · rw [il (node r out) w hl]
      simp [summary, join, inf_assoc]
    · rw [ir (node l out) w hr]
      simp [summary, join, inf_assoc, inf_left_comm]

private theorem rooting_image {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v : PlaneTree α) :
    ∀ w ∈ (rootings v).preorder, (summary k d f w).1 = (summary k d f v).1 := by
  cases v with
  | leaf a => simp [rootings, Survey.preorder]
  | node l r =>
    simp only [rootings, Survey.preorder, List.mem_cons, List.mem_append]
    rintro w (rfl | hl | hr)
    · rfl
    · exact orient_image k d f r l _ hl
    · exact (orient_image k d f l r _ hr).trans (inf_comm _ _)

private theorem regraft_shift {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ)
    (c : List (Bool × PlaneTree α)) (v w t : PlaneTree α)
    (h : (summary k d f w).1 = (summary k d f v).1) :
    ((grafts w c t).map (score k d f e)).best =
      ((grafts v c t).map (score k d f e)).best + ((summary k d f w).2 - (summary k d f v).2) := by
  have root (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
      score k d f e (plug c (node w t)) = score k d f e (plug c (node v t)) +
        ((summary k d f w).2 - (summary k d f v).2) := by
    have hh := plug_diff k d f c (node w t) (node v t) (by simp only [summary, join, h])
    simp only [summary, join, h] at hh
    unfold score
    omega
  induction t generalizing c with
  | leaf a => exact root c (leaf a)
  | node l r il ir =>
    simp only [grafts, Survey.map, Survey.best, root, il, ir]
    omega

private theorem best_pointwise {α : Type*} (s : Survey α) (f g : α → ℤ) (z : ℤ)
    (h : ∀ x ∈ s.preorder, f x = g x + z) : (s.map f).best = (s.map g).best + z := by
  induction s with
  | tip x => exact h x (by simp [Survey.preorder])
  | fork x l r il ir =>
    have hx := h x (by simp [Survey.preorder])
    have hl := il (fun a ha => h a (by simp [Survey.preorder, ha]))
    have hr := ir (fun a ha => h a (by simp [Survey.preorder, ha]))
    simp only [Survey.map, Survey.best]
    omega

private theorem map_map {α β γ : Type*} (s : Survey α) (f : α → β) (g : β → γ) :
    (s.map f).map g = s.map (fun x => g (f x)) := by
  induction s <;> simp_all [Survey.map]

/-- The best TBR score for a fixed cut: initialize both component caches once. Add the
best unnormalized internal rooting score to the best regraft score and subtract the original
internal score, which was already included in that regraft score.
Hypotheses: two nonempty cut components, a common leaf map, objective, LCA/depth queries and
species edge count; repeated root positions do not affect the minimum.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 8 and Theorem 4. -/
def bestTBR {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) : ℤ :=
  let a := cache k d f v
  let b := cache k d f t
  let z := (join k d a.value b.value).2 - (if k = .deepCoalescence then (e : ℤ) else 0)
  ((rootingScores k d a).map Prod.snd).best + (regraftScores k d a.value.1 z b).best - a.value.2

/-- Two separate linear surveys attain the minimum of the entire product of legal rerootings
and regraft positions. No minimum is assumed: the right side rescores the actual TBR candidates.
Hypotheses: any full binary pruned and residual components; one leaf map, model, species
LCA/depth index and edge count used on every tree.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 8 and Theorem 4. -/
theorem bestTBR_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    bestTBR k d f e v t =
      ((rootings v).map fun w => ((grafts w [] t).map (score k d f e)).best).best := by
  unfold bestTBR
  simp only [cache_value, rootingScores_correct, map_map]
  rw [show regraftScores k d (summary k d f v).1
      ((join k d (summary k d f v) (summary k d f t)).2 -
        (if k = .deepCoalescence then (e : ℤ) else 0)) (cache k d f t) = _ from
    regraftScores_correct k d f e v t []]
  have hh := best_pointwise (rootings v) (fun w => ((grafts w [] t).map (score k d f e)).best)
    (fun w => (summary k d f w).2)
    (((grafts v [] t).map (score k d f e)).best - (summary k d f v).2) (by
      intro w hw
      rw [regraft_shift k d f e [] v w t (rooting_image k d f v w hw)]
      omega)
  omega

/-- The exhaustive fixed-cut SPR minimum is attained and is returned by the incremental scan.
Hypotheses: nonempty cut components, a common reconciliation model, leaf map, species index
and species edge count. The unchanged tree is allowed, as in Definition 7.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Problem 2 and Theorem 3. -/
theorem regraftScores_minimum {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    let s := regraftScores k d (summary k d f v).1 (score k d f e (node v t)) (cache k d f t)
    let costs := ((grafts v [] t).map (score k d f e)).preorder
    s.best ∈ costs ∧ ∀ z ∈ costs, s.best ≤ z := by
  dsimp only
  have he := regraftScores_correct k d f e v t []
  simp only [plug] at he
  rw [he]
  exact Survey.best_spec _

private theorem best_entry {α : Type*} (s : Survey α) (f : α → ℤ) :
    (∃ x ∈ s.preorder, f x = (s.map f).best) ∧ ∀ x ∈ s.preorder, (s.map f).best ≤ f x := by
  have h := Survey.best_spec (s.map f)
  rw [Survey.preorder_map] at h
  exact ⟨List.mem_map.mp h.1, fun _ hx => h.2 _ (List.mem_map.mpr ⟨_, hx, rfl⟩)⟩

/-- A legal rooting and a legal regraft realize the computed TBR score, and that tree is
no more costly than any other tree obtainable at the same cut.
Hypotheses: any two nonempty cut components, common objective, species index, leaf map and
species edge count. Rootings and regrafts range over the concrete rearranged trees.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 8 and the restricted TEC problem. -/
theorem bestTBR_attained {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    ∃ w ∈ (rootings v).preorder, ∃ g ∈ (grafts w [] t).preorder,
      score k d f e g = bestTBR k d f e v t ∧
        ∀ u ∈ (rootings v).preorder, ∀ h ∈ (grafts u [] t).preorder,
          score k d f e g ≤ score k d f e h := by
  let c := score k d f e
  let m := fun u => ((grafts u [] t).map c).best
  obtain ⟨⟨w, hw, hm⟩, hmin⟩ := best_entry (rootings v) m
  obtain ⟨g, hg, he⟩ := (best_entry (grafts w [] t) c).1
  refine ⟨w, hw, g, hg, (he.trans hm).trans (bestTBR_correct k d f e v t).symm, ?_⟩
  intro u hu h hh
  exact (he.trans hm).le.trans ((hmin u hu).trans ((best_entry (grafts u [] t) c).2 h hh))

private theorem leaf_pos {α : Type*} (t : PlaneTree α) : 0 < t.leaves.card :=
  Nat.pos_of_ne_zero (fun h => t.leaves_ne_zero (Multiset.card_eq_zero.mp h))

private theorem survey_size {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (t : PlaneTree α) :
    (cache k d f t).visits + 1 = 2 * t.leaves.card := by
  induction t with
  | leaf a => simp [cache, Survey.visits, PlaneTree.leaves]
  | node l r il ir => simp only [cache, Survey.visits, PlaneTree.leaves, Multiset.card_add]; omega

private theorem regraft_visits {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (m : σ) (z : ℤ) (s : Survey (σ × ℤ)) :
    (regraftScores k d m z s).visits = s.visits := by
  induction s generalizing z <;> simp_all [regraftScores, Survey.visits]

private theorem orient_visits {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (out : σ × ℤ) (s : Survey (σ × ℤ)) :
    (orientCache k d out s).visits = s.visits := by
  induction s generalizing out <;> simp_all [orientCache, Survey.visits]

private theorem rooting_visits {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (s : Survey (σ × ℤ)) :
    (rootingScores k d s).visits = s.visits := by
  cases s <;> simp [rootingScores, Survey.visits, orient_visits]

/-- With `p` pruned leaves and `q` residual leaves, the regraft scan visits exactly `2q−1`
positions and the rooting scan exactly `2p−1` positions, including the duplicate original
rootings. Each descent uses a bounded number of queries to the preprocessed species index.
Hypotheses: both components nonempty, any of the three objectives, depth query, leaf map and
initial score; counts concern vertex evaluations, not the representation cost of one query.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 7 and Theorem 4; exact counts derived here. -/
theorem fixedCut_visits {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v t : PlaneTree α) (z : ℤ) :
    (regraftScores k d (summary k d f v).1 z (cache k d f t)).visits = 2 * t.leaves.card - 1 ∧
      (rootingScores k d (cache k d f v)).visits = 2 * v.leaves.card - 1 := by
  rw [regraft_visits, rooting_visits]
  have := survey_size k d f t
  have := survey_size k d f v
  omega

/-- Enumerate all oriented cuts by their non-root lower endpoint. Cutting either child off a
fork leaves its sibling plugged into the surrounding context. The empty context is the whole tree.
Hypotheses: any full binary gene tree and an enclosing context; a singleton has no cuts.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Observation 1. -/
def cuts {α : Type*}
    (c : List (Bool × PlaneTree α)) : PlaneTree α → List (PlaneTree α × PlaneTree α)
  | leaf _ => []
  | node l r => (l, plug c r) :: (r, plug c l) ::
      (cuts ((false, r) :: c) l ++ cuts ((true, l) :: c) r)

private def outsideLeaves {α : Type*} : List (Bool × PlaneTree α) → ℕ
  | [] => 0
  | (_, s) :: c => s.leaves.card + outsideLeaves c

private theorem plug_leaves {α : Type*} (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
    (plug c t).leaves.card = t.leaves.card + outsideLeaves c := by
  induction c generalizing t with
  | nil => simp [plug, outsideLeaves]
  | cons a c ih =>
    obtain ⟨b, s⟩ := a
    cases b <;> simp [plug, outsideLeaves, ih, PlaneTree.leaves, Nat.add_comm,
      Nat.add_left_comm]

private theorem cuts_length {α : Type*} (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
    (cuts c t).length + 2 = 2 * t.leaves.card := by
  induction t generalizing c with
  | leaf a => simp [cuts, PlaneTree.leaves]
  | node l r il ir =>
    simp only [cuts, List.length_cons, List.length_append, PlaneTree.leaves, Multiset.card_add]
    have := il ((false, r) :: c)
    have := ir ((true, l) :: c)
    omega

private theorem cuts_partition {α : Type*} (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
    ∀ p ∈ cuts c t, p.1.leaves.card + p.2.leaves.card = t.leaves.card + outsideLeaves c := by
  induction t generalizing c with
  | leaf a => simp [cuts]
  | node l r il ir =>
    simp only [cuts, List.mem_cons, List.mem_append, PlaneTree.leaves, Multiset.card_add]
    rintro p (rfl | rfl | hl | hr)
    · change l.leaves.card + (plug c r).leaves.card = _
      rw [plug_leaves]; omega
    · change r.leaves.card + (plug c l).leaves.card = _
      rw [plug_leaves]; omega
    · have := il ((false, r) :: c) p hl
      simp only [outsideLeaves] at this
      omega
    · have := ir ((true, l) :: c) p hr
      simp only [outsideLeaves] at this
      omega

private def sprCount {α : Type*} (p : PlaneTree α × PlaneTree α) : ℕ := 2 * p.2.leaves.card - 1

private theorem spr_bounds {α : Type*} (n : ℕ) (c : List (Bool × PlaneTree α)) (t : PlaneTree α)
    (h : t.leaves.card + outsideLeaves c = n) :
    (t.leaves.card - 1) * (2 * n - 2) ≤ ((cuts c t).map sprCount).sum ∧
      ((cuts c t).map sprCount).sum ≤ (t.leaves.card - 1) * (4 * n - 6) := by
  induction t generalizing c with
  | leaf a => simp [cuts, PlaneTree.leaves]
  | node l r il ir =>
    simp only [PlaneTree.leaves, Multiset.card_add] at h ⊢
    have hl := leaf_pos l
    have hr := leaf_pos r
    have hL := il ((false, r) :: c) (by simp only [outsideLeaves]; omega)
    have hR := ir ((true, l) :: c) (by simp only [outsideLeaves]; omega)
    rw [show l.leaves.card + r.leaves.card - 1 = 1 + (l.leaves.card - 1) + (r.leaves.card - 1)
      by omega]
    simp only [Nat.add_mul, Nat.one_mul, cuts, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    change _ ≤ (2 * (plug c r).leaves.card - 1) + ((2 * (plug c l).leaves.card - 1) + _) ∧
      (2 * (plug c r).leaves.card - 1) + ((2 * (plug c l).leaves.card - 1) + _) ≤ _
    rw [plug_leaves, plug_leaves]
    omega

/-- Full-neighborhood evaluation counts for `n` gene leaves. There are `2n−2` cuts. The
number of SPR position scores is between `(n−1)(2n−2)` and `(n−1)(4n−6)`. Separate TBR
rooting and placement scans use exactly `(2n−2)²` entries over all cuts. Counts include
repeated candidates, not distinct topologies; all counts are zero when `n=1`.
Hypotheses: any full binary gene tree, one reconciliation objective and fixed species index.
The unit is one position evaluation with cached LCA/depth queries, not a Lean reduction step.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemmas 7–8 and Theorem 4. Counts derived here. -/
theorem neighborhood_visits {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (t : PlaneTree α) :
    let n := t.leaves.card
    let ps := cuts [] t
    let s := fun p : PlaneTree α × PlaneTree α =>
      (regraftScores k d (summary k d f p.1).1 0 (cache k d f p.2)).visits
    let u := fun p : PlaneTree α × PlaneTree α => (rootingScores k d (cache k d f p.1)).visits
    ps.length = 2 * n - 2 ∧ (n - 1) * (2 * n - 2) ≤ (ps.map s).sum ∧
      (ps.map s).sum ≤ (n - 1) * (4 * n - 6) ∧
      (ps.map (fun p => s p + u p)).sum = (2 * n - 2) ^ 2 := by
  dsimp only
  have hc : (cuts [] t).length = 2 * t.leaves.card - 2 := by
    have := cuts_length [] t
    omega
  have hs := spr_bounds t.leaves.card [] t (by simp [outsideLeaves])
  have eqS (p : PlaneTree α × PlaneTree α) := (fixedCut_visits k d f p.1 p.2 0).1
  simp_rw [eqS]
  refine ⟨hc, hs.1, hs.2, ?_⟩
  have he := List.map_congr_left (l := cuts [] t) (f := fun p => 2 * p.2.leaves.card - 1 +
      (rootingScores k d (cache k d f p.1)).visits) (g := fun _ => 2 * t.leaves.card - 2) (by
    intro p hp
    rw [(fixedCut_visits k d f p.1 p.2 0).2]
    have h := cuts_partition [] t p hp
    have := leaf_pos p.1
    have := leaf_pos p.2
    simp only [outsideLeaves, Nat.add_zero] at h
    omega)
  rw [he]
  simp [hc, pow_two]

namespace Survey

/-- Read a survey at a root-first address (`false` is left); stop on reaching a tip.
Hypotheses: an arbitrary nonempty survey. An empty address selects its root.
Sources: position representation for Algorithm 1 of Chaudhary–Burleigh–Eulenstein (2012). -/
def readAt {α : Type*} : Survey α → List Bool → α
  | .tip a, _ | .fork a _ _, [] => a
  | .fork _ l _, false :: p => l.readAt p
  | .fork _ _ r, true :: p => r.readAt p

/-- A minimum score, a root-first position attaining it, and the count of evaluated positions.
Hypotheses: scores are integers, so signed incremental updates are allowed.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, lines 13–15. -/
structure PositionMin where
  /-- Absolute score (or internal score when scanning rerootings).
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
  cost : ℤ
  /-- Root-first child choices.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
  site : List Bool
  /-- Number of positions examined, including the root.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
  visits : ℕ
  deriving DecidableEq

/-- Select a minimum in a single pass, retaining its position and the number of visits. Ties
favor the root, then the left child. No tree or complete address is copied at each comparison.
Hypotheses: a full, nonempty survey of integer scores.
Sources: position-retaining form of Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
def minSite : Survey ℤ → PositionMin
  | .tip z => ⟨z, [], 1⟩
  | .fork z l r =>
    let a := minSite l
    let b := minSite r
    let n := 1 + a.visits + b.visits
    if z ≤ a.cost ∧ z ≤ b.cost then ⟨z, [], n⟩
    else if a.cost ≤ b.cost then ⟨a.cost, false :: a.site, n⟩
    else ⟨b.cost, true :: b.site, n⟩

private theorem minSite_spec (s : Survey ℤ) : s.readAt s.minSite.site = s.minSite.cost ∧
    s.minSite.cost = s.best ∧ s.minSite.visits = s.visits := by
  induction s with
  | tip a => exact ⟨rfl, rfl, rfl⟩
  | fork z l r il ir =>
    let n := 1 + l.minSite.visits + r.minSite.visits
    have hn : n = (fork z l r).visits := by simp only [n, il.2.2, ir.2.2, visits]
    by_cases hz : z ≤ l.minSite.cost ∧ z ≤ r.minSite.cost
    · have eqn : (fork z l r).minSite = ⟨z, [], n⟩ := ite_eq_left hz
      rw [eqn]
      exact ⟨rfl, (min_eq_left (le_min (hz.1.trans il.2.1.le) (hz.2.trans ir.2.1.le))).symm, hn⟩
    · by_cases hl : l.minSite.cost ≤ r.minSite.cost
      · have eqn : (fork z l r).minSite = ⟨l.minSite.cost, false :: l.minSite.site, n⟩ := by
          simp only [minSite, ite_eq_right hz, ite_eq_left hl, n]
        rw [eqn]
        refine ⟨il.1, ?_, hn⟩
        change l.minSite.cost = min z (min l.best r.best)
        omega
      · have eqn : (fork z l r).minSite = ⟨r.minSite.cost, true :: r.minSite.site, n⟩ := by
          simp only [minSite, ite_eq_right hz, ite_eq_right hl, n]
        rw [eqn]
        refine ⟨ir.1, ?_, hn⟩
        change r.minSite.cost = min z (min l.best r.best)
        omega

private theorem readAt_map {α β : Type*} (s : Survey α) (f : α → β) (p : List Bool) :
    (s.map f).readAt p = f (s.readAt p) := by
  induction s generalizing p with
  | tip a => rfl
  | fork a l r il ir => cases p with
    | nil => rfl
    | cons b p => cases b <;> first | exact il p | exact ir p

private theorem readAt_mem {α : Type*} (s : Survey α) (p : List Bool) :
    s.readAt p ∈ s.preorder := by
  induction s generalizing p with
  | tip a => simp [readAt, preorder]
  | fork a l r il ir => cases p with
    | nil => simp [readAt, preorder]
    | cons b p => cases b <;> simp [readAt, preorder, il, ir]

private theorem visits_map {α β : Type*} (s : Survey α) (f : α → β) :
    (s.map f).visits = s.visits := by induction s <;> simp_all [map, visits]

end Survey

/-- Reconstruct only the chosen regraft: descend along the address and plug the new fork
into the saved siblings. An empty address, or arrival at a leaf, selects the current position.
Hypotheses: nonempty pruned and residual components, sibling context and root-first address.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 7. -/
def graftAt {α : Type*} (v : PlaneTree α) (c : List (Bool × PlaneTree α)) :
    PlaneTree α → List Bool → PlaneTree α
  | node l r, false :: ps => graftAt v ((false, r) :: c) l ps
  | node l r, true :: ps => graftAt v ((true, l) :: c) r ps
  | t, _ => plug c (node v t)

private theorem graftAt_eq {α : Type*} (v t : PlaneTree α) (c : List (Bool × PlaneTree α))
    (p : List Bool) : graftAt v c t p = (grafts v c t).readAt p := by
  induction t generalizing c p with
  | leaf a => cases p <;> rfl
  | node l r il ir => cases p with
    | nil => rfl
    | cons b p => cases b <;> first | exact il _ _ | exact ir _ _

/-- Reconstruct one orientation by following the chosen address inside a root branch while
carrying its opposite component. With no more steps (or at a leaf), join the two sides.
Hypotheses: two nonempty sides of a root edge and a root-first address.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12. -/
def orientAt {α : Type*} (out : PlaneTree α) : PlaneTree α → List Bool → PlaneTree α
  | node l r, false :: ps => orientAt (node r out) l ps
  | node l r, true :: ps => orientAt (node l out) r ps
  | t, _ => node t out

private theorem orientAt_eq {α : Type*} (out t : PlaneTree α) (p : List Bool) :
    orientAt out t p = (orient out t).readAt p := by
  induction t generalizing out p with
  | leaf a => cases p <;> rfl
  | node l r il ir => cases p with
    | nil => rfl
    | cons b p => cases b <;> first | exact il _ _ | exact ir _ _

/-- Reroot a component at one selected position. An empty address or a singleton component
preserves the given root; a nonempty address selects a side before following its remaining steps.
Hypotheses: a nonempty pruned tree and a root-first address.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12. -/
def rootAt {α : Type*} : PlaneTree α → List Bool → PlaneTree α
  | node l r, false :: ps => orientAt r l ps
  | node l r, true :: ps => orientAt l r ps
  | t, _ => t

private theorem rootAt_eq {α : Type*} (v : PlaneTree α) (p : List Bool) :
    rootAt v p = (rootings v).readAt p := by
  cases v with
  | leaf a => cases p <;> rfl
  | node l r => cases p with
    | nil => rfl
    | cons b p => cases b <;> exact orientAt_eq _ _ _

/-- Select a regraft position by comparing *absolute* reconciliation scores. Initialize the
root entry from both component summaries, subtracting the fixed species edge count for DC.
Hypotheses: two nonempty components, common objective, species LCA/depth index and leaf map.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1 and Observation 1. -/
def sprPosition {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) : Survey.PositionMin :=
  let m := summary k d f v
  let r := cache k d f t
  let z := (join k d m r.value).2 - (if k = .deepCoalescence then (e : ℤ) else 0)
  (regraftScores k d m.1 z r).minSite

private theorem sprPosition_spec {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    let p := sprPosition k d f e v t
    let g := graftAt v [] t p.site
    g ∈ (grafts v [] t).preorder ∧ score k d f e g = p.cost ∧
      p.cost = ((grafts v [] t).map (score k d f e)).best ∧ p.visits = 2 * t.leaves.card - 1 := by
  let s := regraftScores k d (summary k d f v).1 (score k d f e (node v t)) (cache k d f t)
  have hp : sprPosition k d f e v t = s.minSite := by simp only [sprPosition, cache_value]; rfl
  have hs : s = (grafts v [] t).map (score k d f e) := regraftScores_correct k d f e v t []
  dsimp only
  rw [hp, graftAt_eq]
  have hh := Survey.minSite_spec s
  refine ⟨Survey.readAt_mem _ _, ?_, hh.2.1.trans (congrArg Survey.best hs), ?_⟩
  · simpa only [hs, Survey.readAt_map] using hh.1
  · exact hh.2.2.trans (fixedCut_visits k d f v t _).1

/-- Select an internal root for the pruned component, scoring its linear rerooting survey.
Hypotheses: one objective, a species LCA/depth index and leaf map, and a nonempty component.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def rootPosition {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v : PlaneTree α) : Survey.PositionMin :=
  ((rootingScores k d (cache k d f v)).map Prod.snd).minSite

private theorem rootPosition_spec {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v : PlaneTree α) :
    let p := rootPosition k d f v
    let w := rootAt v p.site
    w ∈ (rootings v).preorder ∧
      (∀ u ∈ (rootings v).preorder, (summary k d f w).2 ≤ (summary k d f u).2) ∧
      p.visits = 2 * v.leaves.card - 1 := by
  let s := (rootingScores k d (cache k d f v)).map Prod.snd
  have hs : s = (rootings v).map (fun u => (summary k d f u).2) := by
    simp only [s, rootingScores_correct, map_map]
  dsimp only
  rw [rootAt_eq]
  have hh := Survey.minSite_spec s
  refine ⟨Survey.readAt_mem _ _, ?_, ?_⟩
  · intro u hu
    have he := hh.1.trans hh.2.1
    rw [hs, Survey.readAt_map] at he
    change (summary k d f ((rootings v).readAt s.minSite.site)).2 ≤ _
    rw [hs]
    exact he.le.trans ((best_entry (rootings v) (fun a => (summary k d f a).2)).2 u hu)
  · exact hh.2.2.trans ((Survey.visits_map _ _).trans (fixedCut_visits k d f v v 0).2)

/-- Which neighborhood to search: SPR preserves the pruned root; TBR also optimizes its rooting.
Hypotheses: a rooted binary gene tree and a cut below its root.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7. -/
inductive Neighborhood where
  /-- Keep the pruned subtree’s root.
  Hypotheses: an oriented cut of a rooted binary gene tree.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 7. -/
  | spr
  /-- Allow rerooting before regrafting.
  Hypotheses: an oriented cut of a rooted binary gene tree.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 6. -/
  | tbr
  deriving DecidableEq

/-- A tree reachable at one cut, by arbitrary regrafting (SPR), optionally preceded by
rerooting (TBR). Planar representatives include the original tree up to cost-preserving child swaps.
Hypotheses: nonempty pruned and residual components; no restriction on species multiplicity.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and 12. -/
def AtCut {α : Type*} (m : Neighborhood) (v t g : PlaneTree α) : Prop :=
  match m with
  | .spr => g ∈ (grafts v [] t).preorder
  | .tbr => ∃ w ∈ (rootings v).preorder, g ∈ (grafts w [] t).preorder

/-- A scored move retains its two cut components, optional root position, regraft position
and absolute score. Only the winning move needs to be materialized after comparing cuts.
Hypotheses: a common gene-identifier type for both components.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Observation 1 and Lemma 8. -/
structure ScoredMove (α : Type*) where
  /-- Component cut off its old parent.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Algorithm 1. -/
  pruned : PlaneTree α
  /-- Remaining component with the old parent suppressed.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Algorithm 1. -/
  rest : PlaneTree α
  /-- Rooting address for TBR, absent for SPR.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Algorithm 1. -/
  rooting : Option (List Bool)
  /-- Attachment address in the remaining component.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Algorithm 1. -/
  site : List Bool
  /-- Absolute reconciliation score, in the same normalization for every cut.
  Hypotheses: as for the enclosing record.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Algorithm 1. -/
  cost : ℤ

/-- Rebuild the selected tree using its saved root and regraft positions.
Hypotheses: a scored move with nonempty cut components.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and 12. -/
def ScoredMove.tree {α : Type*} (s : ScoredMove α) : PlaneTree α :=
  graftAt (s.rooting.elim s.pruned (rootAt s.pruned)) [] s.rest s.site

/-- One winning move per cut and its position-evaluation count. For TBR, first retain a
minimum-score rooting, then score placements for that rooting; never enumerate their product.
Hypotheses: either neighborhood, one of the three models, common species index, gene leaf map,
species edge count and the two nonempty components of the cut.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Observation 1, Lemma 8 and Theorem 4. -/
def searchCut {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ] (m : Neighborhood)
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) : ScoredMove α × ℕ :=
  match m with
  | .spr =>
    let a := sprPosition k d f e v t
    (⟨v, t, none, a.site, a.cost⟩, a.visits)
  | .tbr =>
    let b := rootPosition k d f v
    let a := sprPosition k d f e (rootAt v b.site) t
    (⟨v, t, some b.site, a.site, a.cost⟩, a.visits + b.visits)

private theorem searchCut_spec {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ] (m : Neighborhood)
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    let s := (searchCut m k d f e v t).1
    AtCut m v t s.tree ∧ score k d f e s.tree = s.cost ∧
      ∀ g, AtCut m v t g → s.cost ≤ score k d f e g := by
  cases m with
  | spr =>
    obtain ⟨hm, hs, hb, _⟩ := sprPosition_spec k d f e v t
    exact ⟨hm, hs, fun g hg => hb.le.trans ((best_entry _ _).2 g hg)⟩
  | tbr =>
    let w := rootAt v (rootPosition k d f v).site
    obtain ⟨hw, hmin, _⟩ := rootPosition_spec k d f v
    obtain ⟨hm, hs, hb, _⟩ := sprPosition_spec k d f e w t
    refine ⟨⟨w, hw, hm⟩, hs, ?_⟩
    rintro g ⟨u, hu, hg⟩
    have hi : (summary k d f w).1 = (summary k d f u).1 :=
      (rooting_image k d f v w hw).trans (rooting_image k d f v u hu).symm
    have hshift := regraft_shift k d f e [] u w t hi
    have hlow := (best_entry (grafts u [] t) (score k d f e)).2 g hg
    have hroot : (summary k d f w).2 ≤ (summary k d f u).2 := hmin u hu
    change (sprPosition k d f e w t).cost ≤ _
    omega

/-- Global SPR or TBR search: evaluate each cut once, retain its scored positions, compare
absolute scores, then reconstruct the winning tree. Return `none` on a singleton (no cut),
and count all position evaluations, not distinct species or distinct output topologies.
Hypotheses: full binary input gene tree, fixed reconciliation model, species LCA/depth queries,
leaf-to-species map and species edge count shared across all cuts.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Problems 1–2, Observation 1 and Theorem 4. -/
def searchNeighborhood {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ] (m : Neighborhood)
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (g : PlaneTree α) :
    Option (PlaneTree α × ℤ) × ℕ :=
  let rows := (cuts [] g).map (fun p => searchCut m k d f e p.1 p.2)
  let best := (rows.map Prod.fst).minOn? ScoredMove.cost
  (best.map (fun s => (s.tree, s.cost)), (rows.map Prod.snd).sum)

/-- The actual global search returns a legal SPR or TBR tree with its absolute reconciliation
score, no larger than the score of any candidate from any cut (including ties).
Hypotheses: at least two *gene leaves*, one common species tree/index, objective, leaf map and
edge count; distinct gene copies may map to the same species leaf.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Problem 1, Observation 1 and Theorem 4. -/
theorem searchNeighborhood_optimal {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (m : Neighborhood) (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (g : PlaneTree α)
    (hn : 2 ≤ g.leaves.card) : ∃ t, (searchNeighborhood m k d f e g).1 = some (t, score k d f e t) ∧
      (∃ p ∈ cuts [] g, AtCut m p.1 p.2 t) ∧
      ∀ p ∈ cuts [] g, ∀ u, AtCut m p.1 p.2 u → score k d f e t ≤ score k d f e u := by
  let run := fun p : PlaneTree α × PlaneTree α => searchCut m k d f e p.1 p.2
  let rows := (cuts [] g).map run
  let hits := rows.map Prod.fst
  have hc : cuts [] g ≠ [] := by
    intro h
    have hh := cuts_length [] g
    rw [h, List.length_nil] at hh
    omega
  have hne : hits ≠ [] := by simpa [hits, rows] using hc
  let b := hits.minOn ScoredMove.cost hne
  have hmem : b ∈ hits := List.minOn_mem
  change b ∈ ((cuts [] g).map run).map Prod.fst at hmem
  obtain ⟨a, ha, hab⟩ := List.mem_map.mp hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hleg, hcost, _⟩ := searchCut_spec m k d f e p.1 p.2
  have he : score k d f e b.tree = b.cost := hab ▸ hcost
  refine ⟨b.tree, ?_, ⟨p, hp, hab ▸ hleg⟩, ?_⟩
  · change (hits.minOn? ScoredMove.cost).map _ = _
    rw [List.minOn?_eq_some_minOn hne, he]
    rfl
  · intro q hq u hu
    have hq' : (run q).1 ∈ hits := List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩
    rw [he]
    exact (List.apply_minOn_le_of_mem (f := ScoredMove.cost) hq').trans
      ((searchCut_spec m k d f e q.1 q.2).2.2 u hu)

/-- Counts reported by the same search that reconstructs the optimal tree. For `n` gene
leaves, SPR inspects between `(n−1)(2n−2)` and `(n−1)(4n−6)` regraft scores, and TBR inspects
exactly `(2n−2)²` rooting and regraft scores. A singleton incurs zero visits.
Hypotheses: arbitrary full binary input, all three fixed species-tree objectives; one unit per
cached position evaluation. `n` counts gene copies, not the number of distinct species.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 7 and Theorem 4; exact visit counts derived. -/
theorem searchNeighborhood_visits {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (g : PlaneTree α) :
    let n := g.leaves.card
    let s := (searchNeighborhood .spr k d f e g).2
    (n - 1) * (2 * n - 2) ≤ s ∧ s ≤ (n - 1) * (4 * n - 6) ∧
      (searchNeighborhood .tbr k d f e g).2 = (2 * n - 2) ^ 2 := by
  have h := (neighborhood_visits k d f g).2
  dsimp only [searchNeighborhood, searchCut] at ⊢
  simp only [List.map_map]
  have hs (v r : PlaneTree α) := (sprPosition_spec k d f e v r).2.2.2
  have hr (v : PlaneTree α) := (rootPosition_spec k d f v).2.2
  have he (p : PlaneTree α × PlaneTree α) := fixedCut_visits k d f p.1 p.2 0
  simp_rw [(fun p => (he p).1), (fun p => (he p).2)] at h
  simpa only [Function.comp_def, hs, hr] using h

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted in
/-- In a rooted binary species tree, represent a vertex by the edges on its path from the
root, each edge named by its lower endpoint. The path of the LCA is the intersection of the
child paths. Thus finite-set meet really is the species LCA query, and path cardinality counts
its depth in edges, for the scoring algorithm above.
Hypotheses: a finite species vertex type, a rooted binary tree `T`, and `m` a common ancestor
of `a,b` below every common ancestor (including itself).
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 1 and basic notation. -/
theorem rootPath_lca {V : Type*} [Fintype V] [DecidableEq V] (T : RootedBinTree V) (a b m : V)
    (ha : T.Le a m) (hb : T.Le b m) (least : ∀ u, T.Le a u → T.Le b u → T.Le m u) :
    T.pathEdges T.root m = T.pathEdges T.root a ∩ T.pathEdges T.root b := by
  classical
  ext u
  simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · rintro ⟨h, rest⟩
    exact ⟨⟨le_trans T ha h, rest⟩, le_trans T hb h, rest⟩
  · rintro ⟨⟨h, rest⟩, hb', _⟩
    exact ⟨least u h hb', rest⟩

end Phylogenetics.ReconciliationSearch

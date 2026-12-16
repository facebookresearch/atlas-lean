/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
import Mathlib.Data.List.GetD

/-!
# Depth characterization of anomaly-producing species trees

The depth criterion is Rosenberg's Theorem 1. Here we compute the limiting probabilities
directly: among four lineages that reach the root, each balanced topology has two ranked
histories and each caterpillar has one. Two short branches near the root and long branches
in the four pendant subtrees approximate this comparison with positive, finite lengths.

## References

* [N. A. Rosenberg, *Discordance of Species Trees with Their Most Likely Gene Trees:
  A Unifying Principle* (Theorem 1)][rosenberg2013discordance].
-/

namespace WantedExt.Biology.DepthCharacterizationWanted

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

/-- Every species in `Fin n` labels exactly one leaf. -/
def WellFormed {n : ℕ} (ψ : SpeciesTree n) : Prop :=
  ψ.shape.leaves = (Finset.univ : Finset (Fin n)).val

/-- Maximum number of edges from a leaf to the root, with no edge above the root. -/
def depth {n : ℕ} : SpeciesTree n → ℕ
  | .leaf _ => 0
  | .node l r _ => max (depth l) (depth r) + 1

/-- All lengths stored at internal vertices, including this subtree's root, are positive. -/
def PositiveInternalLengths {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r t => PositiveInternalLengths l ∧ PositiveInternalLengths r ∧ 0 < t

/-- Internal edges below the root have positive lengths; the stored root value is unrestricted.
Real lengths are finite, and pendant lengths are absent with one lineage per species. -/
def AdmissibleLengths {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ => PositiveInternalLengths l ∧ PositiveInternalLengths r

/-- The root has an internal child, so an internal edge starts at the root. -/
def HasInternalChild {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => False
  | .node (.leaf _) (.leaf _) _ => False
  | .node _ _ _ => True

/-- Two consecutive internal edges occur on an ancestor–descendant path anywhere in the tree. -/
def HasConsecutiveInternalBranches {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => False
  | .node l r _ =>
      HasInternalChild l ∨ HasInternalChild r ∨
        HasConsecutiveInternalBranches l ∨ HasConsecutiveInternalBranches r

/-- A different labelled gene topology is strictly more probable than the matching topology.
Cluster sets identify unordered topologies, so exchanging children does not change the event. -/
def Anomalous {n : ℕ} (σ g : SpeciesTree n) : Prop :=
  WellFormed g ∧ g.clusters ≠ σ.clusters ∧
    geneTreeProb σ (· = σ.clusters) < geneTreeProb σ (· = g.clusters)

/-- Some admissible assignment of lengths to the selected topology admits an anomalous gene
topology. Equality of shapes changes only lengths in the selected planar representative. -/
def ProducesAnomalies {n : ℕ} (ψ : SpeciesTree n) : Prop :=
  ∃ σ : SpeciesTree n, σ.shape = ψ.shape ∧ AdmissibleLengths σ ∧
    ∃ g : SpeciesTree n, Anomalous σ g

end

noncomputable section

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.Phylogenetics.TreeCount
open Finset Filter MeasureTheory Topology

variable {n : ℕ}

private theorem internalChild_iff (T : SpeciesTree n) : HasInternalChild T ↔ 2 ≤ depth T := by
  cases T with
  | leaf => simp [HasInternalChild, depth]
  | node l r t => cases l <;> cases r <;> simp [HasInternalChild, depth]

private theorem consecutive_iff (T : SpeciesTree n) : HasConsecutiveInternalBranches T ↔
    3 ≤ depth T := by
  induction T with
  | leaf => simp [HasConsecutiveInternalBranches, depth]
  | node l r t hl hr =>
    simp only [HasConsecutiveInternalBranches, internalChild_iff, hl, hr, depth]
    omega

private abbrev Block (n : ℕ) := Finset (Fin n)
private abbrev Clusters (n : ℕ) := Finset (Block n)
private abbrev Cont (n : ℕ) := ℕ → List (Block n) → Clusters n → ℝ

-- Write a population transition as a finite sum over histories, with arbitrary count weights.
private def step (w : ℕ → ℕ → ℝ) (m : ℕ) (bs : List (Block n)) (cs : Clusters n)
    (k : Cont n) : ℝ :=
  ∑ j ∈ Icc 1 m, w m j * ∫ h, k j (mergeAlong bs h (m - j))
    (cs ∪ cladesAlong bs h (m - j)) ∂randomJoining m

private theorem step_limit {t : ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ m j, Tendsto (fun x => tavareProb m j (t x)) atTop (𝓝 (w m j)))
    {k : ℝ → Cont n} {K : Cont n}
    (hk : ∀ m bs cs, Tendsto (fun x => k x m bs cs) atTop (𝓝 (K m bs cs)))
    (m : ℕ) (bs : List (Block n)) (cs : Clusters n) :
    Tendsto (fun x => branchStep (t x) m bs cs (k x)) atTop (𝓝 (step w m bs cs K)) := by
  simp only [branchStep, step, integral_randomJoining]
  exact tendsto_finsetSum _ fun j _ => (hw m j).mul <|
    (tendsto_finsetSum _ fun h _ => hk j _ _).div_const _

-- The action of a family of subtrees converges to a deterministic exit state, even when the
-- continuation (the rest of the genealogy) varies with the length parameter.
private def Collapses (T : ℝ → SpeciesTree n) (m : ℕ) (bs : List (Block n)) (cs : Clusters n) :=
  ∀ (k : ℝ → Cont n) (K : Cont n),
    (∀ j b a, Tendsto (fun x => k x j b a) atTop (𝓝 (K j b a))) →
    Tendsto (fun x => exitLaw (T x) (k x)) atTop (𝓝 (K m bs cs))

private theorem collapse_node {L R : ℝ → SpeciesTree n} {ml mr : ℕ}
    {bl br : List (Block n)} {al ar : Clusters n}
    (hl : Collapses L ml bl al) (hr : Collapses R mr br ar)
    {t : ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ m j, Tendsto (fun x => tavareProb m j (t x)) atTop (𝓝 (w m j)))
    {m : ℕ} {bs : List (Block n)} {cs : Clusters n}
    (he : ∀ K, step w (ml + mr) (bl ++ br) (al ∪ ar) K = K m bs cs) :
    Collapses (fun x => .node (L x) (R x) (t x)) m bs cs := by
  intro k K hk
  rw [← he K]
  apply hl
  intro i b a
  apply hr
  intro j d c
  exact step_limit hw hk (i + j) (b ++ d) (a ∪ c)

-- Only the two-lineage row will matter on a long branch. Existence of limits for all rows
-- lets us compose the finite sums in the two daughter populations.
private def longWeight (m j : ℕ) : ℝ := limUnder atTop (tavareProb m j)

private theorem long_limit (m j : ℕ) : Tendsto (tavareProb m j) atTop (𝓝 (longWeight m j)) := by
  apply tendsto_nhds_limUnder
  have hex (k : ℕ) : ∃ c : ℝ, Tendsto (fun x : ℝ => Real.exp (-((k : ℝ) * (k - 1) * x / 2)))
      atTop (𝓝 c) := by
    rcases k with _ | _ | k
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · have hp : 0 < ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) - 1 : ℝ) / 2 := by
        push_cast
        exact div_pos (mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])) two_pos
      refine ⟨0, (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hp).2 tendsto_id)).congr fun x => ?_⟩
      dsimp; congr 1; push_cast; ring
  choose c hc using hex
  exact ⟨_, tendsto_finsetSum _ fun k _ => (((((hc k).mul_const _).mul_const _).mul_const
    _).mul_const _).div_const _⟩

private theorem short_limit (m j : ℕ) : Tendsto (fun x : ℝ => tavareProb m j x⁻¹)
    atTop (𝓝 (tavareProb m j 0)) := by
  have hc : Continuous (tavareProb m j) := by unfold tavareProb; fun_prop
  exact (hc.tendsto 0).comp tendsto_inv_atTop_zero

private theorem taxa_mem (T : SpeciesTree n) : T.taxa ∈ T.clusters := by
  cases T <;> simp [SpeciesTree.taxa, SpeciesTree.clusters]

private def longTree (T : SpeciesTree n) (x : ℝ) : SpeciesTree n :=
  match T with
  | .leaf i => .leaf i
  | .node l r _ => .node (longTree l x) (longTree r x) x

private theorem merge_pair (a b : Block n) (h : RankedHistory 2) :
    mergeAlong [a, b] h 1 = [a ∪ b] := by
  have hi : ∀ u : RankedHistory 2, ((u 0).1.map Fin.valEmbedding).min.getD 0 = 0 ∧
      ((u 0).1.map Fin.valEmbedding).max.getD 0 = 1 := by decide +kernel
  simp [mergeAlong, show List.finRange (2 - 1) = [0] from rfl, (hi h).1, (hi h).2, mergeBlocks]

private theorem long_collapse (T : SpeciesTree n) :
    Collapses (longTree T) 1 [T.taxa] T.clusters := by
  induction T with
  | leaf i => exact fun _ _ hk => hk 1 _ _
  | node l r t hl hr =>
    apply collapse_node hl hr long_limit
    intro K
    have hw₁ : longWeight 2 1 = 1 := by
      apply Tendsto.limUnder_eq
      change Tendsto (fun x => tavareProb 2 1 x) atTop (𝓝 1)
      simpa only [tavareProb_two_one, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
    have hw₂ : longWeight 2 2 = 0 := by
      apply Tendsto.limUnder_eq
      change Tendsto (fun x => tavareProb 2 2 x) atTop (𝓝 0)
      simpa only [tavareProb_two_two] using Real.tendsto_exp_neg_atTop_nhds_zero
    simp only [step, show Icc 1 (1 + 1) = {1, 2} by decide, sum_pair (show (1 : ℕ) ≠ 2 by decide),
      hw₁, hw₂, one_mul, zero_mul, add_zero, Nat.reduceAdd, Nat.reduceSub, List.cons_append,
      List.nil_append, merge_pair]
    have hcs (h : RankedHistory 2) : l.clusters ∪ r.clusters ∪ cladesAlong [l.taxa, r.taxa] h 1 =
        (SpeciesTree.node l r t).clusters := by
      ext u
      simp [cladesAlong, show range (1 + 1) = {0, 1} by decide, merge_pair,
        show mergeAlong [l.taxa, r.taxa] h 0 = [l.taxa, r.taxa] from rfl, SpeciesTree.clusters]
      grind [taxa_mem l, taxa_mem r]
    simp only [hcs, integral_const, probReal_univ, one_smul, SpeciesTree.taxa]

private def graft {k : ℕ} (B : Fin k → SpeciesTree n) (x : ℝ) : PlaneTree (Fin k) → SpeciesTree n
  | .leaf i => B i
  | .node l r => .node (graft B x l) (graft B x r) x

private def tips {k : ℕ} : PlaneTree (Fin k) → List (Fin k)
  | .leaf i => [i]
  | .node l r => tips l ++ tips r

private def background {k : ℕ} (B : Fin k → SpeciesTree n) (s : PlaneTree (Fin k)) : Clusters n :=
  (tips s).toFinset.biUnion fun i => (B i).clusters

private theorem background_node {k : ℕ} (B : Fin k → SpeciesTree n) (l r : PlaneTree (Fin k)) :
    background B (.node l r) = background B l ∪ background B r := by
  simp [background, tips, union_biUnion]

private theorem tips_pos {k : ℕ} (s : PlaneTree (Fin k)) : 0 < (tips s).length := by
  induction s <;> simp_all [tips]

private theorem short_step (m : ℕ) (hm : 1 ≤ m) (bs : List (Block n)) (cs : Clusters n)
    (hb : bs.toFinset ⊆ cs) (K : Cont n) :
    step (fun i j => tavareProb i j 0) m bs cs K = K m bs cs := by
  have hw (j : ℕ) (hj : j ∈ Icc 1 m) : tavareProb m j 0 = if m = j then 1 else 0 := by
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have h := exp_blockCountingGenerator_apply m 0 (Fin.last m) ⟨j, by omega⟩ hj₁ (Fin.le_last _)
    simpa [Matrix.one_apply, Fin.ext_iff] using h.symm
  unfold step
  rw [Finset.sum_eq_single m]
  · simp [hw m (mem_Icc.mpr ⟨hm, le_rfl⟩), cladesAlong, mergeAlong, union_eq_left.mpr hb]
  · intro j hj hne
    simp [hw j hj, Ne.symm hne]
  · simp [hm]

private def lengths {k : ℕ} (s : PlaneTree (Fin k)) (B : Fin k → SpeciesTree n) (x : ℝ) :=
  graft (fun i => longTree (B i) x) x⁻¹ s

private theorem short_collapse {k : ℕ} (B : Fin k → SpeciesTree n) (s : PlaneTree (Fin k)) :
    Collapses (lengths s B) (tips s).length ((tips s).map fun i => (B i).taxa)
      (background B s) := by
  induction s with
  | leaf i =>
    change Collapses (longTree (B i)) 1 [(B i).taxa] _
    simpa [background, tips] using long_collapse (B i)
  | node l r hl hr =>
    simp only [tips, List.length_append, List.map_append, background_node]
    apply collapse_node hl hr short_limit
    intro K
    apply short_step _ (by have := tips_pos l; omega)
    intro b hb
    simpa [List.mem_append, background] using
      (show (∃ i ∈ tips l, b ∈ (B i).clusters) ∨ (∃ i ∈ tips r, b ∈ (B i).clusters) from by
        simp only [List.mem_toFinset, List.mem_append, List.mem_map] at hb
        rcases hb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl ⟨i, hi, taxa_mem _⟩
        · exact Or.inr ⟨i, hi, taxa_mem _⟩)

-- In the limit, the root receives the clade of each pendant subtree as one lineage.
private def rootEval (m : ℕ) (bs : List (Block n)) (cs G : Clusters n) : ℝ :=
  ∫ h : RankedHistory m, if cs ∪ cladesAlong bs h (m - 1) = G then (1 : ℝ) else 0
    ∂randomJoining m

private def rootProb {k : ℕ} (s : PlaneTree (Fin k)) (B : Fin k → SpeciesTree n)
    (G : Clusters n) : ℝ :=
  rootEval (tips s).length ((tips s).map fun i => (B i).taxa) (background B s) G

private theorem root_limit {k : ℕ} (l r : PlaneTree (Fin k)) (B : Fin k → SpeciesTree n)
    (G : Clusters n) : Tendsto (fun x => geneTreeProb (lengths (.node l r) B x) (· = G))
      atTop (𝓝 (rootProb (.node l r) B G)) := by
  simp only [rootProb, tips, List.length_append, List.map_append, background_node]
  let F (i : ℕ) (b : List (Block n)) (a : Clusters n) (j : ℕ) (d : List (Block n))
      (c : Clusters n) := rootEval (i + j) (b ++ d) (a ∪ c) G
  apply short_collapse B l (fun x i b a => exitLaw (lengths r B x) (F i b a))
    (fun i b a => F i b a (tips r).length ((tips r).map fun z => (B z).taxa) (background B r))
  intro i b a
  exact short_collapse B r (fun _ => F i b a) (F i b a) fun _ _ _ => tendsto_const_nhds

-- Replacing an index by a whole clade commutes with every merger in a ranked history.
private theorem map_merges {q m : ℕ} (f : Block q → Block n) (h₀ : f ∅ = ∅)
    (hu : ∀ a b, f (a ∪ b) = f a ∪ f b) (bs : List (Block q)) (h : RankedHistory m) (t : ℕ) :
    mergeAlong (bs.map f) h t = (mergeAlong bs h t).map f := by
  have hstep (b : List (Block q)) (i j : ℕ) :
      mergeBlocks (b.map f) i j = (mergeBlocks b i j).map f := by
    have hd (v : ℕ) : (b.map f).getD v ∅ = f (b.getD v ∅) := by
      conv_lhs => rw [← h₀]
      rw [List.getD_map]
    simp only [mergeBlocks, hd, ← hu, ← List.map_set, List.eraseIdx_map]
  unfold mergeAlong
  generalize (List.finRange (m - 1)).take t = L
  induction L generalizing bs with
  | nil => rfl
  | cons i L ih => simp only [List.foldl_cons, hstep, ih]

private theorem map_clades {q m : ℕ} (f : Block q → Block n) (h₀ : f ∅ = ∅)
    (hu : ∀ a b, f (a ∪ b) = f a ∪ f b) (bs : List (Block q)) (h : RankedHistory m) (t : ℕ) :
    cladesAlong (bs.map f) h t = (cladesAlong bs h t).image f := by
  have hset (b : List (Block q)) : (b.map f).toFinset = b.toFinset.image f := by ext; simp
  simp only [cladesAlong, map_merges f h₀ hu, hset, biUnion_image]

private def inflate {q : ℕ} (B : Fin q → SpeciesTree n) (s : Block q) : Block n :=
  s.biUnion fun i => (B i).taxa

private def skeleton {q : ℕ} (s : PlaneTree (Fin q)) := graft SpeciesTree.leaf 0 s

private theorem graft_taxa {q : ℕ} (B : Fin q → SpeciesTree n) (s : PlaneTree (Fin q)) (t : ℝ) :
    (graft B t s).taxa = inflate B (skeleton s).taxa := by
  induction s with
  | leaf i => simp [graft, skeleton, inflate, SpeciesTree.taxa]
  | node l r hl hr =>
    simpa [graft, skeleton, SpeciesTree.taxa, inflate, union_biUnion] using congrArg₂ (· ∪ ·) hl hr

private theorem graft_clusters {q : ℕ} (B : Fin q → SpeciesTree n) (s : PlaneTree (Fin q)) (t : ℝ) :
    (graft B t s).clusters = background B s ∪ (skeleton s).clusters.image (inflate B) := by
  induction s with
  | leaf i => simp [graft, skeleton, background, tips, inflate, SpeciesTree.clusters, taxa_mem]
  | node l r hl hr =>
    change insert _ ((graft B t l).clusters ∪ (graft B t r).clusters) = _
    rw [hl, hr, graft_taxa, graft_taxa, background_node]
    simp only [skeleton, graft, SpeciesTree.clusters, image_insert, image_union]
    simp only [inflate, union_biUnion]
    ext u
    simp only [mem_insert, mem_union]
    tauto

private theorem taxa_leaves (T : SpeciesTree n) (i : Fin n) : i ∈ T.taxa ↔ i ∈ T.shape.leaves := by
  induction T <;> simp_all [SpeciesTree.taxa, SpeciesTree.shape, PlaneTree.leaves]

private theorem taxa_nonempty (T : SpeciesTree n) : T.taxa.Nonempty := by
  induction T with
  | leaf i => exact ⟨i, mem_singleton_self _⟩
  | node _ _ _ hl _ => exact hl.mono subset_union_left

private theorem cluster_subset (T : SpeciesTree n) {c : Block n} (hc : c ∈ T.clusters) :
    c ⊆ T.taxa := by
  induction T with
  | leaf i => exact (mem_singleton.mp hc).subset
  | node l r t hl hr =>
    rcases mem_insert.mp hc with h | h
    · exact h.subset
    · rcases mem_union.mp h with h | h
      · exact (hl h).trans subset_union_left
      · exact (hr h).trans subset_union_right

-- Distinct unions of the four clades remain distinguishable after the internal clusters of
-- their subtrees have been restored. Singletons are present in both contracted hierarchies.
private theorem lift_inj {q : ℕ} (B : Fin q → SpeciesTree n)
    (hd : Pairwise fun i j => Disjoint (B i).taxa (B j).taxa) (D : Clusters n)
    (hD : ∀ c ∈ D, ∃ i, c ⊆ (B i).taxa) {U V : Clusters q}
    (hu : ∀ c ∈ U, c.Nonempty) (hv : ∀ c ∈ V, c.Nonempty)
    (su : ∀ i, {i} ∈ U) (sv : ∀ i, {i} ∈ V) :
    D ∪ U.image (inflate B) = D ∪ V.image (inflate B) ↔ U = V := by
  classical
  have hmem (i : Fin q) (s : Block q) : (B i).taxa ⊆ inflate B s ↔ i ∈ s := by
    constructor
    · intro hs
      obtain ⟨a, ha⟩ := taxa_nonempty (B i)
      obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp (hs ha)
      by_contra hn
      exact disjoint_left.mp (hd (show i ≠ j by grind)) ha hj'
    · exact fun hi a ha => mem_biUnion.mpr ⟨i, hi, ha⟩
  have hinj : Function.Injective (inflate B) := by
    intro s t h
    ext i
    rw [← hmem, ← hmem, h]
  have mono (A C : Clusters q) (hne : ∀ c ∈ A, c.Nonempty) (hs : ∀ i, {i} ∈ C)
      (hle : D ∪ A.image (inflate B) ⊆ D ∪ C.image (inflate B)) : A ⊆ C := by
    intro c hc
    rcases mem_union.mp (hle (mem_union_right _ (mem_image_of_mem _ hc))) with h | h
    · obtain ⟨i, hi⟩ := hD _ h
      obtain ⟨j, hj⟩ := hne c hc
      have he (v : Fin q) (hv : v ∈ c) : v = i := by
        obtain ⟨a, ha⟩ := taxa_nonempty (B v)
        by_contra hn
        exact disjoint_left.mp (hd hn) ha (hi ((hmem v c).mpr hv ha))
      have : c = {i} := eq_singleton_iff_unique_mem.mpr ⟨he j hj ▸ hj, fun v hv => he v hv⟩
      simpa [this] using hs i
    · obtain ⟨v, hv, hvc⟩ := mem_image.mp h
      exact hinj hvc ▸ hv
  exact ⟨fun h => Subset.antisymm (mono _ _ hu sv h.subset) (mono _ _ hv su h.symm.subset),
    fun h => h ▸ rfl⟩

-- The four planar caterpillars, followed by the balanced shape. In each case the labels
-- are in left-to-right order, so the same list of lineages enters the root.
private def quartet : Fin 5 → PlaneTree (Fin 4)
  | 0 => .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
  | 1 => .node (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) (.leaf 3)
  | 2 => .node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3))
  | 3 => .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))
  | _ => .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

private theorem quartet_tips : ∀ i, tips (quartet i) = [0, 1, 2, 3] := by decide +kernel

private theorem decomposition (T : SpeciesTree n) (h : 3 ≤ depth T) :
    ∃ i : Fin 5, i ≠ 4 ∧ ∃ B : Fin 4 → SpeciesTree n, (graft B 0 (quartet i)).shape = T.shape := by
  cases T with
  | leaf a => simp [depth] at h
  | node l r t =>
    simp only [depth] at h
    rcases (show 2 ≤ depth l ∨ 2 ≤ depth r by omega) with hl | hr
    · cases l with
      | leaf => simp [depth] at hl
      | node a b _ =>
        simp only [depth] at hl
        rcases (show 1 ≤ depth a ∨ 1 ≤ depth b by omega) with ha | hb
        · cases a with
          | leaf => simp [depth] at ha
          | node A B _ => exact ⟨0, by decide, ![A, B, b, r], rfl⟩
        · cases b with
          | leaf => simp [depth] at hb
          | node B C _ => exact ⟨1, by decide, ![a, B, C, r], rfl⟩
    · cases r with
      | leaf => simp [depth] at hr
      | node a b _ =>
        simp only [depth] at hr
        rcases (show 1 ≤ depth a ∨ 1 ≤ depth b by omega) with ha | hb
        · cases a with
          | leaf => simp [depth] at ha
          | node B C _ => exact ⟨2, by decide, ![l, B, C, b], rfl⟩
        · cases b with
          | leaf => simp [depth] at hb
          | node C D _ => exact ⟨3, by decide, ![l, a, C, D], rfl⟩

private theorem graft_leaves {q : ℕ} (s : PlaneTree (Fin q)) (B : Fin q → SpeciesTree n) (t : ℝ) :
    (graft B t s).shape.leaves = ((tips s).map fun i => (B i).shape.leaves).sum := by
  induction s <;> simp_all [graft, tips, SpeciesTree.shape, PlaneTree.leaves]

private theorem quartet_disjoint (B : Fin 4 → SpeciesTree n) (i : Fin 5)
    (hw : WellFormed (graft B 0 (quartet i))) :
    Pairwise fun j k => Disjoint (B j).taxa (B k).taxa := by
  have h := hw ▸ (univ : Finset (Fin n)).nodup
  rw [graft_leaves, quartet_tips] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Multiset.nodup_add, Multiset.disjoint_add_right] at h
  intro j k hj
  apply disjoint_left.mpr
  intro a ha hb
  rw [taxa_leaves] at ha hb
  have hm : Disjoint (B j).shape.leaves (B k).shape.leaves := by
    fin_cases j <;> fin_cases k <;> first | exact (hj rfl).elim | tauto
  exact Multiset.disjoint_left.mp hm ha hb

private def histories (h : RankedHistory 4) : Clusters 4 :=
  cladesAlong [{0}, {1}, {2}, {3}] h 3

private theorem quartet_result (B : Fin 4 → SpeciesTree n) (i j : Fin 5)
    (hd : Pairwise fun a b => Disjoint (B a).taxa (B b).taxa) :
    rootProb (quartet i) B (graft B 0 (quartet j)).clusters =
      (if j = 4 then 2 else 1 : ℝ) / 18 := by
  let D := background B (quartet i)
  have hbg : background B (quartet j) = D := by simp [D, background, quartet_tips]
  have hD (c : Block n) (hc : c ∈ D) : ∃ a, c ⊆ (B a).taxa := by
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hc
    exact ⟨a, cluster_subset _ ha⟩
  have hH : ∀ h : RankedHistory 4, (∀ c ∈ histories h, c.Nonempty) ∧ (∀ a, {a} ∈ histories h) := by
    decide +kernel
  have hS : ∀ v, (∀ c ∈ (skeleton (quartet v)).clusters, c.Nonempty) ∧
      (∀ a, {a} ∈ (skeleton (quartet v)).clusters) := by decide +kernel
  have hc (h : RankedHistory 4) :
      D ∪ cladesAlong [(B 0).taxa, (B 1).taxa, (B 2).taxa, (B 3).taxa] h 3 =
        (graft B 0 (quartet j)).clusters ↔ histories h = (skeleton (quartet j)).clusters := by
    have hm := map_clades (inflate B) (by simp [inflate]) (fun _ _ => union_biUnion)
      [{0}, {1}, {2}, {3}] h 3
    simp only [List.map_cons, List.map_nil, inflate, singleton_biUnion] at hm
    rw [hm, graft_clusters, hbg]
    exact lift_inj B hd D hD (hH h).1 (hS j).1 (hH h).2 (hS j).2
  have hn : ∀ j : Fin 5, #{h : RankedHistory 4 | histories h = (skeleton (quartet j)).clusters} =
      if j = 4 then 2 else 1 := by decide +kernel
  unfold rootProb
  rw [quartet_tips]
  change (∫ h : RankedHistory 4, (if D ∪ cladesAlong
    [(B 0).taxa, (B 1).taxa, (B 2).taxa, (B 3).taxa] h 3 = (graft B 0 (quartet j)).clusters
    then (1 : ℝ) else 0)
    ∂randomJoining 4) = _
  simp_rw [hc]
  rw [integral_randomJoining, sum_boole, hn]
  norm_num [show Icc 2 4 = {2, 3, 4} by decide, Nat.choose]

private theorem shape_data (T S : SpeciesTree n) (h : T.shape = S.shape) :
    T.taxa = S.taxa ∧ T.clusters = S.clusters ∧ depth T = depth S := by
  induction T generalizing S with
  | leaf i =>
    cases S <;> simp_all [SpeciesTree.shape, SpeciesTree.taxa, SpeciesTree.clusters, depth]
  | node l r t hl hr =>
    cases S with
    | leaf => simp [SpeciesTree.shape] at h
    | node a b u =>
      obtain ⟨h₁, h₂⟩ := PlaneTree.node.inj h
      obtain ⟨ht₁, hc₁, hd₁⟩ := hl a h₁
      obtain ⟨ht₂, hc₂, hd₂⟩ := hr b h₂
      simp [SpeciesTree.taxa, SpeciesTree.clusters, depth, ht₁, ht₂, hc₁, hc₂, hd₁, hd₂]

private theorem lengths_shape {q : ℕ} (s : PlaneTree (Fin q)) (B : Fin q → SpeciesTree n) (x : ℝ) :
    (lengths s B x).shape = (graft B 0 s).shape := by
  have h (T : SpeciesTree n) : (longTree T x).shape = T.shape := by
    induction T <;> simp_all [longTree, SpeciesTree.shape]
  induction s with
  | leaf i => exact h (B i)
  | node l r hl hr => exact congrArg₂ PlaneTree.node hl hr

private theorem lengths_admissible {q : ℕ} (s : PlaneTree (Fin q)) (B : Fin q → SpeciesTree n)
    {x : ℝ} (hx : 0 < x) : AdmissibleLengths (lengths s B x) := by
  have hl (T : SpeciesTree n) : PositiveInternalLengths (longTree T x) := by
    induction T <;> simp_all [longTree, PositiveInternalLengths]
  have hs : PositiveInternalLengths (lengths s B x) := by
    induction s with
    | leaf i => exact hl (B i)
    | node l r a b => exact ⟨a, b, inv_pos.mpr hx⟩
  revert hs
  cases lengths s B x with
  | leaf => exact fun _ => trivial
  | node => exact fun hs => ⟨hs.1, hs.2.1⟩

private theorem deep_anomaly (T : SpeciesTree n) (hw : WellFormed T) (h : 3 ≤ depth T) :
    ProducesAnomalies T := by
  obtain ⟨i, hi, B, he⟩ := decomposition T h
  have hw' : WellFormed (graft B 0 (quartet i)) := (congrArg PlaneTree.leaves he).trans hw
  have hd := quartet_disjoint B i hw'
  let G (j : Fin 5) := (graft B 0 (quartet j)).clusters
  have lim (j : Fin 5) : Tendsto (fun x => geneTreeProb (lengths (quartet i) B x) (· = G j))
      atTop (𝓝 ((if j = 4 then 2 else 1 : ℝ) / 18)) := by
    rw [← quartet_result B i j hd]
    obtain ⟨l, r, hq⟩ : ∃ l r, quartet i = .node l r := by fin_cases i <;> exact ⟨_, _, rfl⟩
    unfold G
    rw [hq]
    exact root_limit _ _ _ _
  have hlt := (lim i).eventually_lt (lim 4) (by norm_num [hi])
  obtain ⟨x, hx, hgt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hlt).exists
  let σ := lengths (quartet i) B x
  have hσ : σ.shape = (graft B 0 (quartet i)).shape := lengths_shape _ _ _
  have hc : σ.clusters = G i := (shape_data _ _ hσ).2.1
  refine ⟨σ, hσ.trans he, lengths_admissible _ _ hx, graft B 0 (quartet 4), ?_, ?_, ?_⟩
  · change (graft B 0 (quartet 4)).shape.leaves = _
    rw [graft_leaves, quartet_tips]
    simpa only [WellFormed, graft_leaves, quartet_tips] using hw'
  · intro heq
    change G 4 = σ.clusters at heq
    rw [heq.trans hc] at hgt
    exact (lt_irrefl _ hgt)
  · change geneTreeProb σ (· = σ.clusters) < geneTreeProb σ (· = G 4)
    rwa [hc]

-- For small trees the existing formulas use a particular labeling. Transport the whole
-- cluster event, not just the names of the species below the root.
private def relabel {q : ℕ} (e : Fin q ≃ Fin n) : SpeciesTree q → SpeciesTree n
  | .leaf i => .leaf (e i)
  | .node l r t => .node (relabel e l) (relabel e r) t

private theorem relabel_exit {q : ℕ} (e : Fin q ≃ Fin n) (T : SpeciesTree q) (k : Cont n) :
    exitLaw (relabel e T) k = exitLaw T fun m bs cs =>
      k m (bs.map (Finset.map e.toEmbedding)) (cs.image (Finset.map e.toEmbedding)) := by
  let f := Finset.map e.toEmbedding
  have he : f ∅ = ∅ := map_empty _
  have hu : ∀ a b, f (a ∪ b) = f a ∪ f b := map_union
  induction T generalizing k with
  | leaf i => simp [relabel, exitLaw]
  | node l r t hl hr =>
    simp only [relabel, exitLaw]
    rw [hl]
    congr 1
    funext ml bl al
    rw [hr]
    congr 1
    funext mr br ar
    change branchStep t _ (bl.map f ++ br.map f) (al.image f ∪ ar.image f) k = _
    rw [← List.map_append, ← image_union]
    simp only [branchStep, map_merges f he hu, map_clades f he hu, image_union, f]

private theorem relabel_prob {q : ℕ} (e : Fin q ≃ Fin n) (T : SpeciesTree q) (G : Clusters q) :
    geneTreeProb (relabel e T) (· = G.image (Finset.map e.toEmbedding)) =
      geneTreeProb T (· = G) := by
  let f := Finset.map e.toEmbedding
  have he : f ∅ = ∅ := map_empty _
  have hu : ∀ a b, f (a ∪ b) = f a ∪ f b := map_union
  have hinj := image_injective (map_injective e.toEmbedding)
  cases T with
  | leaf i =>
    have hh : ({{i}} : Clusters q).image (Finset.map e.toEmbedding) = {{e i}} := by simp
    simp only [relabel, geneTreeProb, ← hh, hinj.eq_iff]
  | node l r t =>
    simp only [relabel, geneTreeProb, relabel_exit, ← List.map_append, ← image_union]
    simp only [map_clades (Finset.map e.toEmbedding) he hu, ← image_union, hinj.eq_iff]

private theorem balanced_major (a b c d : Fin 4) (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : WellFormed (.node (.node (.leaf a) (.leaf b) u) (.node (.leaf c) (.leaf d) v) t))
    (G : Clusters 4) :
    let T := SpeciesTree.node (.node (.leaf a) (.leaf b) u) (.node (.leaf c) (.leaf d) v) t
    geneTreeProb T (· = G) ≤ geneTreeProb T (· = T.clusters) := by
  let f : Fin 4 → Fin 4 := ![a, b, c, d]
  have hs : Function.Surjective f := by
    intro i
    have hi : i ∈ (univ : Finset (Fin 4)).val := mem_univ i
    rw [← hw] at hi
    simp only [SpeciesTree.shape, PlaneTree.leaves, Multiset.mem_add, Multiset.mem_singleton] at hi
    rcases hi with (rfl | rfl) | (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs)
  obtain ⟨G', hG⟩ := e.finsetCongr.finsetCongr.surjective G
  have hmap (C : Clusters 4) : e.finsetCongr.finsetCongr C = C.image (Finset.map e.toEmbedding) :=
    map_eq_image _ _
  rw [hmap] at hG
  have hC : (balancedTree 0 1 2 3).image (Finset.map e.toEmbedding) =
      (relabel e (balanced u v)).clusters := by
    have hc : balancedTree 0 1 2 3 = (balanced u v).clusters := by
      simp only [balanced, SpeciesTree.taxa, SpeciesTree.clusters, balancedTree]; decide
    rw [hc]
    simp [balanced, relabel, SpeciesTree.clusters, SpeciesTree.taxa]
  change geneTreeProb (relabel e (balanced u v)) (· = G) ≤
    geneTreeProb (relabel e (balanced u v)) (· = (relabel e (balanced u v)).clusters)
  rw [← hG, ← hC, relabel_prob, relabel_prob]
  exact balanced_no_anomaly hu hv _

-- To bound the probability of an arbitrary event of the form `Φ h = G`, only compare the
-- nonempty fibers of the ranked-history map. All absent topologies have probability zero.
private theorem mode_bound {m : ℕ} (Φ : RankedHistory m → Clusters n) (M G : Clusters n)
    (hm : ∀ h, #{j | Φ j = Φ h} ≤ #{j | Φ j = M}) :
    ∫ h, (if Φ h = G then (1 : ℝ) else 0) ∂randomJoining m ≤
      ∫ h, (if Φ h = M then (1 : ℝ) else 0) ∂randomJoining m := by
  rw [integral_randomJoining, integral_randomJoining, sum_boole, sum_boole]
  apply div_le_div_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
  norm_cast
  by_cases hg : ∃ h, Φ h = G
  · obtain ⟨h, rfl⟩ := hg
    exact hm h
  · push Not at hg
    simp [hg]

private theorem pair_major (a b : Fin 2) (t : ℝ) (G : Clusters 2) :
    let T := SpeciesTree.node (.leaf a) (.leaf b) t
    geneTreeProb T (· = G) ≤ geneTreeProb T (· = T.clusters) := by
  simp only [geneTreeProb, exitLaw, SpeciesTree.clusters, SpeciesTree.taxa]
  apply mode_bound
  revert a b
  decide +kernel

-- Either planar orientation is allowed, and the comparison covers *every* cluster set,
-- not just the two discordant cherries. Condition on whether the internal pair coalesced.
private def three (left : Bool) (a b c : Fin 3) (u t : ℝ) : SpeciesTree 3 :=
  if left then .node (.node (.leaf a) (.leaf b) u) (.leaf c) t
  else .node (.leaf a) (.node (.leaf b) (.leaf c) u) t

private theorem three_major (left : Bool) (a b c : Fin 3) (t : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (G : Clusters 3) :
    let T := three left a b c u t
    geneTreeProb T (· = G) ≤ geneTreeProb T (· = T.clusters) := by
  cases left <;> simp only [three, Bool.false_eq_true, ite_false, ite_true, geneTreeProb,
    exitLaw, branchStep, SpeciesTree.clusters, SpeciesTree.taxa]
  all_goals
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (tavareProb_nonneg hj hu)
    refine integral_mono .of_finite .of_finite fun h => ?_
    apply mode_bound
    rcases (show j = 1 ∨ j = 2 by have := mem_Icc.mp hj; omega) with rfl | rfl <;>
      revert a b c h <;> decide +kernel

private theorem low_shapes (T : SpeciesTree n) (h : depth T ≤ 1) :
    (∃ a, T = .leaf a) ∨ ∃ a b t, T = .node (.leaf a) (.leaf b) t := by
  cases T with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | node l r t =>
    cases l <;> cases r <;> first | exact Or.inr ⟨_, _, _, rfl⟩ | simp [depth] at h

private theorem shallow_major (T : SpeciesTree n) (hw : WellFormed T) (ha : AdmissibleLengths T)
    (hd : depth T < 3) (G : Clusters n) :
    geneTreeProb T (· = G) ≤ geneTreeProb T (· = T.clusters) := by
  have hc : T.shape.leaves.card = n := (congrArg Multiset.card hw).trans (card_fin n)
  cases T with
  | leaf i => simp [geneTreeProb, SpeciesTree.clusters]; split <;> norm_num
  | node l r t =>
    simp only [depth] at hd
    rcases low_shapes l (by omega) with ⟨a, rfl⟩ | ⟨a, b, u, rfl⟩ <;>
      rcases low_shapes r (by omega) with ⟨c, rfl⟩ | ⟨c, d, v, rfl⟩ <;>
      simp only [SpeciesTree.shape, PlaneTree.leaves, Multiset.card_add, Multiset.card_singleton,
        Nat.reduceAdd] at hc
    · subst n; exact pair_major a c t G
    · subst n; exact three_major false a c d t ha.2.2.2.le G
    · subst n; exact three_major true a b c t ha.1.2.2.le G
    · subst n; exact balanced_major a b c d u v t ha.1.2.2.le ha.2.2.2.le hw G

end

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

/-- A rooted binary labelled species-tree topology, with each species occurring exactly once,
produces anomalous gene trees under the multispecies coalescent with one lineage per species
if and only if its depth is at least three; equivalently, if and only if it contains two
consecutive internal branches in an ancestor–descendant relationship. Branch lengths range
over positive finite real values on non-root internal edges, and depth counts leaf-to-root
edges, excluding an edge above the root.

Source: N. A. Rosenberg, "Discordance of species trees with their most likely gene trees:
a unifying principle", Molecular Biology and Evolution 30(12) (2013), 2709–2713,
Equations 1–2, Theorem 1 and its proof, https://doi.org/10.1093/molbev/mst160. -/
public theorem producesAnomalies_iff_depth_ge_three (n : ℕ) (ψ : SpeciesTree n)
    (hψ : WellFormed ψ) :
    (ProducesAnomalies ψ ↔ 3 ≤ depth ψ) ∧
      (ProducesAnomalies ψ ↔ HasConsecutiveInternalBranches ψ) := by
  have main : ProducesAnomalies ψ ↔ 3 ≤ depth ψ := by
    refine ⟨?_, deep_anomaly ψ hψ⟩
    rintro ⟨σ, he, ha, g, _, _, hgt⟩
    by_contra! h
    have hw : WellFormed σ := (congrArg _ he).trans hψ
    have hd : depth σ < 3 := (shape_data _ _ he).2.2.trans_lt h
    exact hgt.not_ge (shallow_major σ hw ha hd g.clusters)
  exact ⟨main, main.trans (consecutive_iff ψ).symm⟩

end WantedExt.Biology.DepthCharacterizationWanted

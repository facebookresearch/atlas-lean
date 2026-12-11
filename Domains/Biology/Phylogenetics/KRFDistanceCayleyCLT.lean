/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Combinatorics.SimpleGraph.Cayley

/-!
# Local Robinson–Foulds distances on vertex-labelled trees

The two sides of a local split are unordered. They need not cover all the vertices:
only the portion of each component within the specified radius is retained.
-/

@[expose] public section

namespace Phylogenetics.Cayley

open SimpleGraph

/-- A Cayley tree on `n` distinct labels is a connected acyclic simple graph on `Fin n`.
All vertices, not just leaves, carry labels; trees are not taken modulo isomorphism.

Sources: Fuchs and Steel, §1.1, https://doi.org/10.1089/cmb.2025.0093. -/
abbrev Tree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

variable {n : ℕ}

/-- The ordered-pair sample space for two independently chosen labelled trees on `n ≥ 2`
vertices has `n^(2(n-2))` outcomes, before assignment of equal probability to each pair.

Sources: Fuchs and Steel, §§1.1 and 2, https://doi.org/10.1089/cmb.2025.0093;
A. Cayley, *A theorem on trees* (1889). -/
theorem card_treePairs (hn : 2 ≤ n) : Nat.card (Tree n × Tree n) = n ^ (2 * (n - 2)) := by
  classical
  let G : SimpleGraph (Fin n) := ⊤
  have hc := MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.cayley_formula hn
  rw [MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.numSpanningTrees_eq_card_trees] at hc
  have he : Nat.card (Tree n) = Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun H => ⟨fun h => ⟨le_top, h⟩, And.right⟩)
  rw [Nat.card_prod, he, hc, two_mul, pow_add]

/-- For a graph `H` on the labels, a natural radius `k` and a vertex `u`, take precisely the
vertices reachable from `u` at graph distance at most `k`. The reachability condition excludes
vertices in other components, for which the natural-valued graph distance is zero.

Sources: Fuchs and Steel, §1.1, https://doi.org/10.1089/cmb.2025.0093. -/
def side (H : SimpleGraph (Fin n)) (k : ℕ) (u : Fin n) : Set (Fin n) :=
  {x | H.Reachable u x ∧ H.dist u x ≤ k}

/-- For a labelled tree `T`, radius `k` and unordered pair `e`, delete `e` and take the
unordered pair of sets of vertices reachable within `k` steps from the respective endpoints.
Only actual edges are used in the split collection. The formula also defines the pair for
nonedges and for radii beyond the usual range `0 ≤ k ≤ n - 2`.

Sources: Fuchs and Steel, §1.1, https://doi.org/10.1089/cmb.2025.0093. -/
noncomputable def localSplit (T : Tree n) (k : ℕ) (e : Sym2 (Fin n)) : Sym2 (Set (Fin n)) :=
  e.map (side (T.val.deleteEdges {e}) k)

/-- At radius zero the two sides are the singleton endpoints, for every labelled tree and
unordered pair (in particular for every edge).

Sources: Fuchs and Steel, §1.1, https://doi.org/10.1089/cmb.2025.0093. -/
theorem localSplit_zero (T : Tree n) (e : Sym2 (Fin n)) :
    localSplit T 0 e = e.map (fun x => ({x} : Set (Fin n))) := by
  have hz (u : Fin n) : side (T.val.deleteEdges {e}) 0 u = {u} := by
    ext x
    change ((T.val.deleteEdges {e}).Reachable u x ∧ (T.val.deleteEdges {e}).dist u x ≤ 0) ↔ x = u
    constructor
    · rintro ⟨h, hd⟩
      exact (h.dist_eq_zero_iff.mp (by omega)).symm
    · rintro rfl
      exact ⟨.rfl, by simp⟩
  exact congrArg (fun f => e.map f) (funext hz)

private theorem side_eq_reachable (H : SimpleGraph (Fin n)) (u : Fin n) (k : ℕ)
    (away : Finset (Fin n)) (hdis : ∀ y ∈ away, ¬H.Reachable u y)
    (hk : n - away.card - 1 ≤ k) : side H k u = {x | H.Reachable u x} := by
  classical
  ext x
  change (H.Reachable u x ∧ _) ↔ H.Reachable u x
  refine ⟨And.left, fun hr => ⟨hr, ?_⟩⟩
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  have hsub : p.support.toFinset ⊆ Finset.univ \ away := by
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ha => ?_⟩
    exact hdis y ha (p.reachable_of_mem_support p.start_mem_support (List.mem_toFinset.mp hy))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support,
    Finset.card_sdiff_of_subset (Finset.subset_univ away), Finset.card_univ,
    Fintype.card_fin, hlen] at hcard
  omega

/-- For an edge `{u,v}` of a labelled tree on `n` vertices, radius `n - 2` gives the full
ordinary split: its sides are exactly the components of the two endpoints after deletion.

Sources: Fuchs and Steel, §1.1, https://doi.org/10.1089/cmb.2025.0093. -/
theorem localSplit_sub_two (T : Tree n) {u v : Fin n} (h : T.val.Adj u v) :
    localSplit T (n - 2) s(u, v) =
      s({x | (T.val.deleteEdges {s(u, v)}).Reachable u x},
        {x | (T.val.deleteEdges {s(u, v)}).Reachable v x}) := by
  let H := T.val.deleteEdges {s(u, v)}
  have hsep : ¬H.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp T.property.isAcyclic h)
  have hsep' : ¬H.Reachable v u := fun hx => hsep hx.symm
  change s(side H (n - 2) u, side H (n - 2) v) = _
  apply congrArg₂ Sym2.mk
  · exact side_eq_reachable H u (n - 2) {v} (by simpa using hsep) (by simp [Nat.sub_sub])
  · exact side_eq_reachable H v (n - 2) {u} (by simpa using hsep') (by simp [Nat.sub_sub])

/-- For an edge `{u,v}` of a labelled tree on `n` vertices, suppose that after deletion
`a ≠ u` is reachable from `u` and `b ≠ v` is reachable from `v`. Then the `(n - 3)`-local
split is the ordinary `(n - 2)`-local split: neither nonsingleton side is truncated.

Sources: Fuchs and Steel, §4, before Lemma 12, https://doi.org/10.1089/cmb.2025.0093. -/
theorem localSplit_sub_three_of_nonsingleton (T : Tree n) {u v a b : Fin n}
    (h : T.val.Adj u v) (ha : a ≠ u) (hb : b ≠ v)
    (hua : (T.val.deleteEdges {s(u, v)}).Reachable u a)
    (hvb : (T.val.deleteEdges {s(u, v)}).Reachable v b) :
    localSplit T (n - 3) s(u, v) = localSplit T (n - 2) s(u, v) := by
  classical
  let H := T.val.deleteEdges {s(u, v)}
  have hsep : ¬H.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp T.property.isAcyclic h)
  have hu : ∀ y ∈ ({b, v} : Finset _), ¬H.Reachable u y := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro y (rfl | rfl) hy
    · exact hsep (hy.trans hvb.symm)
    · exact hsep hy
  have hv : ∀ y ∈ ({a, u} : Finset _), ¬H.Reachable v y := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro y (rfl | rfl) hy
    · exact hsep (hua.trans hy.symm)
    · exact hsep hy.symm
  rw [localSplit_sub_two T h]
  change s(side H (n - 3) u, side H (n - 3) v) = _
  apply congrArg₂ Sym2.mk
  · exact side_eq_reachable H u (n - 3) {b, v} hu (by simp [hb, Nat.sub_sub])
  · exact side_eq_reachable H v (n - 3) {a, u} hv (by simp [ha, Nat.sub_sub])

private lemma crossing_eq {G : SimpleGraph (Fin n)} {u v a b : Fin n} {k : ℕ}
    (hsep : ¬(G.deleteEdges {s(a, b)}).Reachable a b) (huv : G.Adj u v)
    (hu : u ∈ side (G.deleteEdges {s(a, b)}) k a)
    (hv : v ∈ side (G.deleteEdges {s(a, b)}) k b) : s(u, v) = s(a, b) := by
  by_contra hne
  have hrem : (G.deleteEdges {s(a, b)}).Adj u v :=
    deleteEdges_adj.mpr ⟨huv, by simpa using hne⟩
  exact hsep ((hu.1.trans hrem.reachable).trans hv.1.symm)

private lemma injOn_localSplit (T : Tree n) (k : ℕ) :
    Set.InjOn (localSplit T k) T.val.edgeSet := by
  intro e he f hf
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
  obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective f
  have hsep := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp T.property.isAcyclic hf)
  have hself (e : Sym2 (Fin n)) (x : Fin n) : x ∈ side (T.val.deleteEdges {e}) k x :=
    ⟨Reachable.refl _, by simp⟩
  let U := side (T.val.deleteEdges {s(u, v)}) k
  let A := side (T.val.deleteEdges {s(a, b)}) k
  intro h
  change s(U u, U v) = s(A a, A b) at h
  change s(u, v) = s(a, b)
  have hu : u ∈ U u := hself _ u
  have hv : v ∈ U v := hself _ v
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁] at hu
    rw [h₂] at hv
    exact crossing_eq hsep (T.val.mem_edgeSet.mp he) hu hv
  · rw [h₁] at hu
    rw [h₂] at hv
    exact Sym2.eq_swap.trans (crossing_eq hsep (T.val.mem_edgeSet.mp he).symm hv hu)

/-- For any labelled tree and natural radius, the finite set of local splits is the image of
its edges under the unordered local-split map.

Sources: Fuchs and Steel, §1.1, https://doi.org/10.1089/cmb.2025.0093. -/
noncomputable def localSplits (T : Tree n) (k : ℕ) : Finset (Sym2 (Set (Fin n))) := by
  classical exact T.val.edgeFinset.image (localSplit T k)

/-- Every labelled tree on `n` vertices has exactly `n - 1` distinct local splits at every
natural radius. Indeed the original edge is the unique tree edge crossing its two sides.

Sources: Fuchs and Steel, §1.1 and (1), https://doi.org/10.1089/cmb.2025.0093. -/
theorem card_localSplits (T : Tree n) (k : ℕ) : (localSplits T k).card = n - 1 := by
  classical
  have hinj : Set.InjOn (localSplit T k) (↑T.val.edgeFinset) := by
    simpa using injOn_localSplit T k
  rw [localSplits, Finset.card_image_of_injOn hinj]
  have h := T.property.card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

/-- For two labelled trees on the same vertex set and natural radius `k`, `sharedSplits` is the
number of unordered `k`-local splits present in both trees.

Sources: Fuchs and Steel, §1.1, equation (1), https://doi.org/10.1089/cmb.2025.0093. -/
noncomputable def sharedSplits (T T' : Tree n) (k : ℕ) : ℕ := by
  classical exact ((localSplits T k) ∩ (localSplits T' k)).card

/-- For two labelled trees on the same vertex set and radius `k`, count the shared local splits
having a singleton side. Each unordered split counts only once. At radius `n - 2` these are
exactly the shared ordinary splits that cut off a leaf.

Sources: Fuchs and Steel, §2, Proposition 1 and §4, https://doi.org/10.1089/cmb.2025.0093. -/
noncomputable def sharedSingletonSplits (T T' : Tree n) (k : ℕ) : ℕ := by
  classical
  exact (((localSplits T k) ∩ (localSplits T' k)).filter
    (fun s => ∃ v : Fin n, ({v} : Set (Fin n)) ∈ s)).card

private lemma has_second {S : Set (Fin n)} {u : Fin n} (hu : u ∈ S) (h : S ≠ {u}) :
    ∃ a ∈ S, a ≠ u := by
  by_contra! hn
  exact h (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, hn⟩)

private lemma radii_eq_of_no_singleton (T : Tree n) {e : Sym2 (Fin n)} (he : e ∈ T.val.edgeSet)
    (k : ℕ) (hs : ¬ ∃ v : Fin n, ({v} : Set (Fin n)) ∈ localSplit T k e) :
    localSplit T (n - 3) e = localSplit T (n - 2) e := by
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
  let U := side (T.val.deleteEdges {s(u, v)}) k
  change ¬ ∃ w : Fin n, ({w} : Set (Fin n)) ∈ s(U u, U v) at hs
  have hself (x : Fin n) : x ∈ U x := ⟨.rfl, by simp⟩
  obtain ⟨a, ha, hne⟩ := has_second (hself u)
    (fun h => hs ⟨u, by rw [← h]; exact Sym2.mem_mk_left _ _⟩)
  obtain ⟨b, hb, hne'⟩ := has_second (hself v)
    (fun h => hs ⟨v, by rw [← h]; exact Sym2.mem_mk_right _ _⟩)
  exact localSplit_sub_three_of_nonsingleton T (T.val.mem_edgeSet.mp he) hne hne' ha.1 hb.1

private lemma mem_radii_iff (T : Tree n) {s : Sym2 (Set (Fin n))}
    (hs : ¬ ∃ v : Fin n, ({v} : Set (Fin n)) ∈ s) :
    s ∈ localSplits T (n - 3) ↔ s ∈ localSplits T (n - 2) := by
  classical
  simp only [localSplits, Finset.mem_image, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, (radii_eq_of_no_singleton T he _ hs).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, radii_eq_of_no_singleton T he _ hs⟩

/-- For any two labelled trees on `n` vertices, the change in their shared-split count between
radii `n - 2` and `n - 3` is exactly the change in shared splits having a singleton side.
The additive form avoids truncated subtraction and holds for each pair, before taking expectations.

Sources: Fuchs and Steel, §4, proof of Lemma 12, https://doi.org/10.1089/cmb.2025.0093. -/
theorem sharedSplits_sub_three_balance (T T' : Tree n) :
    sharedSplits T T' (n - 2) + sharedSingletonSplits T T' (n - 3) =
      sharedSplits T T' (n - 3) + sharedSingletonSplits T T' (n - 2) := by
  classical
  let A (k : ℕ) := localSplits T k ∩ localSplits T' k
  let P (s : Sym2 (Set (Fin n))) := ∃ v : Fin n, ({v} : Set (Fin n)) ∈ s
  have hrest : ((A (n - 3)).filter fun s => ¬ P s) = ((A (n - 2)).filter fun s => ¬ P s) := by
    ext s
    by_cases h : P s
    · simp [h]
    · simp only [Finset.mem_filter, A, Finset.mem_inter, mem_radii_iff T h, mem_radii_iff T' h]
  have h₃ := Finset.card_filter_add_card_filter_not (s := A (n - 3)) P
  have h₂ := Finset.card_filter_add_card_filter_not (s := A (n - 2)) P
  rw [hrest] at h₃
  change (A (n - 2)).card + ((A (n - 3)).filter P).card =
    (A (n - 3)).card + ((A (n - 2)).filter P).card
  omega

/-- For two labelled trees on the same `n` vertices, the `k`-RF distance counts splits in one
but not the other, in both directions. The definition extends to every natural radius `k`.

Sources: Fuchs and Steel, §1.1, equation (1), https://doi.org/10.1089/cmb.2025.0093. -/
noncomputable def rfDistance (T T' : Tree n) (k : ℕ) : ℕ := by
  classical
  let A := localSplits T k
  let B := localSplits T' k
  exact (A \ B).card + (B \ A).card

/-- For any two labelled trees on `n` vertices and any radius `k` (in particular `n - 2` and
`n - 3`), the RF distance is `2(n - 1) - 2S`, where `S` is their shared local-split count.

Sources: Fuchs and Steel, §1.1, equation (1), https://doi.org/10.1089/cmb.2025.0093. -/
theorem rfDistance_eq (T T' : Tree n) (k : ℕ) :
    rfDistance T T' k = 2 * (n - 1) - 2 * sharedSplits T T' k := by
  classical
  have h₁ := Finset.card_sdiff_add_card_inter (localSplits T k) (localSplits T' k)
  have h₂ := Finset.card_sdiff_add_card_inter (localSplits T' k) (localSplits T k)
  rw [Finset.inter_comm] at h₂
  rw [card_localSplits] at h₁ h₂
  change (localSplits T k \ localSplits T' k).card + (localSplits T' k \ localSplits T k).card =
    2 * (n - 1) - 2 * (localSplits T k ∩ localSplits T' k).card
  omega

open MeasureTheory ProbabilityTheory

open scoped Classical in
private theorem sharedSplits_power_sum (n k m : ℕ) :
    (∑ p : Tree n × Tree n, (sharedSplits p.1 p.2 k) ^ m) =
      ∑ s : Fin m → Sym2 (Set (Fin n)),
        (Nat.card {T : Tree n // ∀ i, s i ∈ localSplits T k}) ^ 2 := by
  classical
  let C (p : Tree n × Tree n) := localSplits p.1 k ∩ localSplits p.2 k
  let F (s : Fin m → Sym2 (Set (Fin n))) := {T : Tree n // ∀ i, s i ∈ localSplits T k}
  let e : (Σ p : Tree n × Tree n, Fin m → ↥(C p)) ≃
      (Σ s : Fin m → Sym2 (Set (Fin n)), F s × F s) :=
    { toFun := fun ⟨p, t⟩ => ⟨fun i => (t i).1,
        ⟨p.1, fun i => (Finset.mem_inter.mp (t i).2).1⟩,
        ⟨p.2, fun i => (Finset.mem_inter.mp (t i).2).2⟩⟩
      invFun := fun ⟨s, a, b⟩ => ⟨(a.1, b.1), fun i => ⟨s i,
        Finset.mem_inter.mpr ⟨a.2 i, b.2 i⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  simpa only [Nat.card_sigma, Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard, Nat.card_prod,
    sq, sharedSplits, C, F] using Nat.card_congr e

open scoped Classical in
/-- For two independent uniform trees on `n ≥ 2` labels, the `m`th raw moment of their shared
`k`-split count is the sum, over ordered `m`-tuples of possible splits, of the squared number
of individual trees displaying the tuple, divided by `n^(2(n-2))`. Repetitions are allowed.
At `m = 1` this gives the exact mean; at `m = 2` it gives the uncentered second moment.

Sources: Derived here by double counting, as in Fuchs and Steel, §2, proof of Theorem 2,
https://doi.org/10.1089/cmb.2025.0093. -/
theorem sharedSplits_rawMoment (hn : 2 ≤ n) (k m : ℕ) :
    (∫ p : Tree n × Tree n, (sharedSplits p.1 p.2 k : ℝ) ^ m
      ∂(@uniformOn (Tree n × Tree n) ⊤ Set.univ)) =
      ((∑ s : Fin m → Sym2 (Set (Fin n)),
        (Nat.card {T : Tree n // ∀ i, s i ∈ localSplits T k}) ^ 2 : ℕ) : ℝ) /
        (n ^ (2 * (n - 2)) : ℕ) := by
  classical
  let _ : MeasurableSpace (Tree n × Tree n) := ⊤
  have hvol : (Measure.count (Set.univ : Set (Tree n × Tree n))).toReal =
      (n ^ (2 * (n - 2)) : ℕ) := by
    change Measure.count.real Set.univ = _
    rw [Measure.count_real_univ, card_treePairs hn]
  rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure,
    integral_count,
    ENNReal.toReal_inv, hvol, ← sharedSplits_power_sum n k m]
  simp [div_eq_mul_inv, mul_comm]

open scoped Classical in
/-- For independent uniform trees on `n ≥ 2` labels and any radius `k`, let `M(j)` sum, over
ordered `j`-tuples of splits, the squared number of trees displaying them all, divided by the
number of tree pairs. The exact variance of the shared count is `M(2) - M(1)^2`.

Sources: Derived here from the two finite raw moments; cf. Fuchs and Steel, §2, equation (2),
https://doi.org/10.1089/cmb.2025.0093. -/
theorem sharedSplits_variance (hn : 2 ≤ n) (k : ℕ) :
    let M := fun (j : ℕ) => ((∑ s : Fin j → Sym2 (Set (Fin n)),
      (Nat.card {T : Tree n // ∀ i, s i ∈ localSplits T k}) ^ 2 : ℕ) : ℝ) /
        (n ^ (2 * (n - 2)) : ℕ)
    variance (fun p : Tree n × Tree n => (sharedSplits p.1 p.2 k : ℝ))
      (@uniformOn (Tree n × Tree n) ⊤ Set.univ) = M 2 - M 1 ^ 2 := by
  classical
  let _ : MeasurableSpace (Tree n × Tree n) := ⊤
  have _ : Nonempty (Tree n) := ⟨⟨_, isTree_pathGraph.mpr (by omega)⟩⟩
  let P := uniformOn (Set.univ : Set (Tree n × Tree n))
  let X := fun p : Tree n × Tree n => (sharedSplits p.1 p.2 k : ℝ)
  have hX : AEStronglyMeasurable X P := (measurable_of_discrete X).aestronglyMeasurable
  have hLp : MemLp X 2 P := ⟨hX, eLpNorm_lt_top_of_finite hX⟩
  dsimp only
  rw [variance_eq_sub hLp, ← sharedSplits_rawMoment hn k 2, ← sharedSplits_rawMoment hn k 1]
  simp only [Pi.pow_apply, pow_one]

end Phylogenetics.Cayley

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# Characterization of later-divergence-time graphs

We use the reconciliation-free definition: an edge compares the dates of the two LCAs.
The planted edges lie above all LCAs and do not enter these comparisons. Leaf dates need
not be constant, and the coloring need not be onto. For the converse, a displaying species
hierarchy supplies integer ranks. Connecting the gene edges up to each rank gives nested
partitions; their first connection levels supply the dates of a gene tree.
-/

@[expose] public section

namespace Phylogenetics.LaterDivergence

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted (lcaCluster)

/-- A dated phylogenetic tree on a finite leaf type is its cluster hierarchy (including the
full set and singletons) with real dates strictly increasing under proper cluster inclusion.
The planted root is suppressed; its date can be chosen above all cluster dates.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Section 2 and Definition 3, https://doi.org/10.1007/s00285-021-01631-0. -/
structure DatedTree (V : Type) [Fintype V] [DecidableEq V] where
  /-- The finite cluster family representing the tree above its leaves and below the plant.
  Sources: Schaller et al. (2021), Section 2, https://doi.org/10.1007/s00285-021-01631-0. -/
  clusters : Finset (Finset V)
  /-- The clusters are nonempty, nested or disjoint, and include the full set and all singletons.
  Sources: Schaller et al. (2021), Section 2, https://doi.org/10.1007/s00285-021-01631-0. -/
  hierarchy : IsHierarchy Finset.univ clusters
  /-- The real date of each vertex, read only on clusters of this hierarchy.
  Sources: Schaller et al. (2021), Definition 3, https://doi.org/10.1007/s00285-021-01631-0. -/
  date : Finset V → ℝ
  /-- For two clusters of this hierarchy, strict inclusion implies strictly increasing dates.
  Sources: Schaller et al. (2021), Definition 3, https://doi.org/10.1007/s00285-021-01631-0. -/
  increasing : ∀ C ∈ clusters, ∀ D ∈ clusters, C ⊂ D → date C < date D

/-- For leaves `x,y` of a finite dated tree, their divergence time is the date of their
smallest common cluster, including the singleton leaf cluster when `x = y`.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definition 8, https://doi.org/10.1007/s00285-021-01631-0. -/
noncomputable def DatedTree.divergence {V : Type} [Fintype V] [DecidableEq V]
    (T : DatedTree V) (x y : V) : ℝ := T.date (lcaCluster T.clusters x y)

/-- Given two dated trees on finite gene and species sets, they explain a simple graph with
coloring `σ` when corresponding leaves have equal dates and each edge is precisely a pair
whose gene LCA is younger than its species LCA. The coloring need not be surjective.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definitions 7–8, https://doi.org/10.1007/s00285-021-01631-0. -/
def Explains {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    (T : DatedTree V) (S : DatedTree M) (G : SimpleGraph V) (σ : V → M) : Prop :=
  (∀ x, T.date {x} = S.date {σ x}) ∧
    ∀ x y, G.Adj x y ↔ T.divergence x y < S.divergence (σ x) (σ y)

/-- A finite simple graph with coloring `σ` is a later-divergence-time graph if some dated
gene and species trees agree on each gene's leaf date and its species' leaf date, and two
genes are adjacent exactly when their LCA is strictly younger than their species' LCA.
There is no surjectivity condition. This is the μ-free definition, equivalent in the source
to existence of a relaxed scenario.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definitions 7–9 and Theorem 1, https://doi.org/10.1007/s00285-021-01631-0. -/
def IsLDT {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    (G : SimpleGraph V) (σ : V → M) : Prop :=
  ∃ (T : DatedTree V) (S : DatedTree M), Explains T S G σ

/-- The color triples of a simple graph with coloring `σ` are `σ(x)σ(y)|σ(z)` for
pairwise distinct colors such that `xz` and `yz` are edges and `xy` is not an edge.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definition 10, https://doi.org/10.1007/s00285-021-01631-0. -/
def colorTriples {V M : Type} (G : SimpleGraph V) (σ : V → M) : Set (Triplet M) :=
  {t | ∃ x y z, t = ⟨σ x, σ y, σ z⟩ ∧ σ x ≠ σ y ∧ σ x ≠ σ z ∧ σ y ≠ σ z ∧
    G.Adj x z ∧ G.Adj y z ∧ ¬ G.Adj x y}

section Clusters

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}

private theorem lca_spec (hH : IsHierarchy Finset.univ H) (x y : V) :
    lcaCluster H x y ∈ H ∧ x ∈ lcaCluster H x y ∧ y ∈ lcaCluster H x y ∧
    ∀ C ∈ H, x ∈ C → y ∈ C → lcaCluster H x y ⊆ C := by
  classical
  have mem (v : V) : v ∈ lcaCluster H x y ↔ ∀ C ∈ H, x ∈ C → y ∈ C → v ∈ C := by
    simp [lcaCluster]
  have hne : (H.filter fun C => x ∈ C ∧ y ∈ C).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨hH.1, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  obtain ⟨C, hc, hm⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hcH, hx, hy⟩ := Finset.mem_filter.mp hc
  have least (D) (hd : D ∈ H) (hxd : x ∈ D) (hyd : y ∈ D) : C ⊆ D := by
    rcases hH.2.2.2 C hcH D hd with h | h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h
        (hm D (Finset.mem_filter.mpr ⟨hd, hxd, hyd⟩))).ge
    · exact (Finset.disjoint_left.mp h hx hxd).elim
  have eqC : lcaCluster H x y = C := by
    ext v
    exact (mem v).trans ⟨fun h => h C hcH hx hy, fun hv D hd hxd hyd => least D hd hxd hyd hv⟩
  rw [eqC]
  exact ⟨hcH, hx, hy, least⟩

private theorem lca_self (hH : IsHierarchy Finset.univ H) (x : V) : lcaCluster H x x = {x} := by
  obtain ⟨_, hx, _, hm⟩ := lca_spec hH x x
  exact Finset.Subset.antisymm (hm _ (hH.2.2.1 x (Finset.mem_univ _)) (by simp) (by simp))
    (Finset.singleton_subset_iff.mpr hx)

private theorem lca_symm (hH : IsHierarchy Finset.univ H) (x y : V) :
    lcaCluster H x y = lcaCluster H y x := by
  obtain ⟨ha, hx, hy, hm⟩ := lca_spec hH x y
  obtain ⟨hb, hy', hx', hn⟩ := lca_spec hH y x
  exact Finset.Subset.antisymm (hm _ hb hx' hy') (hn _ ha hy hx)

private theorem date_le (T : DatedTree V) {C D} (hc : C ∈ T.clusters) (hd : D ∈ T.clusters)
    (h : C ⊆ D) : T.date C ≤ T.date D := by
  by_cases e : C = D
  · exact e ▸ le_rfl
  · exact (T.increasing _ hc _ hd (Finset.ssubset_iff_subset_ne.mpr ⟨h, e⟩)).le

private theorem divergence_le (T : DatedTree V) {C} (hC : C ∈ T.clusters) {x y}
    (hx : x ∈ C) (hy : y ∈ C) : T.divergence x y ≤ T.date C := by
  obtain ⟨ha, _, _, hm⟩ := lca_spec T.hierarchy x y
  exact date_le T ha hC (hm _ hC hx hy)

private theorem divergence_triangle (T : DatedTree V) (x y z : V) :
    T.divergence x z ≤ max (T.divergence x y) (T.divergence y z) := by
  obtain ⟨ha, hx, hy, _⟩ := lca_spec T.hierarchy x y
  obtain ⟨hb, hy', hz, _⟩ := lca_spec T.hierarchy y z
  rcases T.hierarchy.2.2.2 _ ha _ hb with h | h | h
  · exact (divergence_le T hb (h hx) hz).trans (le_max_right _ _)
  · exact (divergence_le T ha hx (h hz)).trans (le_max_left _ _)
  · exact (Finset.disjoint_left.mp h hy hy').elim

private theorem divergence_symm (T : DatedTree V) (x y : V) :
    T.divergence x y = T.divergence y x := congrArg T.date (lca_symm T.hierarchy x y)

end Clusters

private def Shortcuts {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj a c ∨ G.Adj b d ∨ G.Adj a d

private theorem shortcuts_iff {V : Type} (G : SimpleGraph V) :
    Shortcuts G ↔ ¬ (SimpleGraph.pathGraph 4).IsIndContained G := by
  classical
  constructor
  · intro h ⟨e⟩
    have adj (i j : Fin 4) : G.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
      e.map_rel_iff.trans SimpleGraph.pathGraph_adj
    rcases h _ _ _ _ ((adj 0 1).2 (by decide)) ((adj 1 2).2 (by decide))
        ((adj 2 3).2 (by decide)) with h | h | h
    · exact (by decide : ¬ (0 + 1 = 2 ∨ 2 + 1 = 0)) ((adj 0 2).1 h)
    · exact (by decide : ¬ (1 + 1 = 3 ∨ 3 + 1 = 1)) ((adj 1 3).1 h)
    · exact (by decide : ¬ (0 + 1 = 3 ∨ 3 + 1 = 0)) ((adj 0 3).1 h)
  · intro h a b c d hab hbc hcd
    by_contra! hn
    obtain ⟨hac, hbd, had⟩ := hn
    have nac : a ≠ c := by rintro rfl; exact had hcd
    have nbd : b ≠ d := by rintro rfl; exact had hab
    have nad : a ≠ d := by rintro rfl; exact hac hcd.symm
    let f : Fin 4 → V := ![a, b, c, d]
    apply h
    refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro i j eq
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hab.ne eq).elim | exact (hab.ne eq.symm).elim
        | exact (hbc.ne eq).elim | exact (hbc.ne eq.symm).elim
        | exact (hcd.ne eq).elim | exact (hcd.ne eq.symm).elim
        | exact (nac eq).elim | exact (nac eq.symm).elim
        | exact (nbd eq).elim | exact (nbd eq.symm).elim
        | exact (nad eq).elim | exact (nad eq.symm).elim
    · intro i j
      change G.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 4).Adj i j
      rw [SimpleGraph.pathGraph_adj]
      have hba := hab.symm
      have hcb := hbc.symm
      have hdc := hcd.symm
      have hca : ¬ G.Adj c a := mt SimpleGraph.Adj.symm hac
      have hdb : ¬ G.Adj d b := mt SimpleGraph.Adj.symm hbd
      have hda : ¬ G.Adj d a := mt SimpleGraph.Adj.symm had
      fin_cases i <;> fin_cases j <;> first
        | apply iff_of_true <;> first | assumption | decide
        | apply iff_of_false <;> first | assumption | exact G.loopless.irrefl _ | decide

section Necessity

variable {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

private theorem necessary {G : SimpleGraph V} {σ : V → M} {T : DatedTree V} {S : DatedTree M}
    (h : Explains T S G σ) : (∀ x y, G.Adj x y → σ x ≠ σ y) ∧ Shortcuts G ∧
      ∀ t ∈ colorTriples G σ, DisplaysTriplet S.clusters t := by
  obtain ⟨leaves, edge⟩ := h
  have notEdge {x y} (hxy : ¬ G.Adj x y) := le_of_not_gt (mt (edge x y).2 hxy)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy e
    have lt := (edge x y).1 hxy
    have self : S.divergence (σ x) (σ x) = S.date {σ x} :=
      congrArg S.date (lca_self S.hierarchy _)
    rw [← e, self, ← leaves] at lt
    obtain ⟨hc, hx, _, _⟩ := lca_spec T.hierarchy x y
    exact lt.not_ge (date_le T (T.hierarchy.2.2.1 x (Finset.mem_univ _)) hc
      (Finset.singleton_subset_iff.mpr hx))
  · intro a b c d hab hbc hcd
    by_contra! hn
    obtain ⟨hac, hbd, had⟩ := hn
    let m := max (S.divergence (σ a) (σ b))
      (max (S.divergence (σ b) (σ c)) (S.divergence (σ c) (σ d)))
    have gab : T.divergence a b < m := ((edge _ _).1 hab).trans_le (le_max_left _ _)
    have gbc : T.divergence b c < m := ((edge _ _).1 hbc).trans_le
      ((le_max_left _ _).trans (le_max_right _ _))
    have gcd : T.divergence c d < m := ((edge _ _).1 hcd).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))
    have joinT {x y z} (h₁ : T.divergence x y < m) (h₂ : T.divergence y z < m) :=
      (divergence_triangle T x y z).trans_lt (max_lt h₁ h₂)
    have joinS {x y z} (h₁ : S.divergence x y < m) (h₂ : S.divergence y z < m) :=
      (divergence_triangle S x y z).trans_lt (max_lt h₁ h₂)
    have ac := (notEdge hac).trans_lt (joinT gab gbc)
    have bd := (notEdge hbd).trans_lt (joinT gbc gcd)
    have ad := (notEdge had).trans_lt (joinT gab (joinT gbc gcd))
    have db := divergence_symm S (σ b) (σ d) ▸ bd
    have ab := joinS ad db
    have ba := divergence_symm S (σ a) (σ b) ▸ ab
    have ca := divergence_symm S (σ a) (σ c) ▸ ac
    exact lt_irrefl m (max_lt ab (max_lt (joinS ba ac) (joinS ca ad)))
  · rintro t ⟨x, y, z, rfl, _, _, _, hxz, hyz, hxy⟩
    obtain ⟨hc, hx, hy, _⟩ := lca_spec S.hierarchy (σ x) (σ y)
    refine ⟨_, hc, hx, hy, fun hz => ?_⟩
    have gx := ((edge x z).1 hxz).trans_le (divergence_le S hc hx hz)
    have gy := ((edge y z).1 hyz).trans_le (divergence_le S hc hy hz)
    rw [divergence_symm T y z] at gy
    exact (notEdge hxy).not_gt ((divergence_triangle T x z y).trans_lt (max_lt gx gy))

/-- In every explaining pair of dated trees for a finite graph with coloring `σ`, the species
hierarchy displays every color triple, and the gene hierarchy displays `xy|z` whenever `xy`
is an edge but neither `xz` nor `yz` is. These edge conditions already imply distinct genes.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Lemmas 6–7, https://doi.org/10.1007/s00285-021-01631-0. -/
theorem Explains.displays {G : SimpleGraph V} {σ : V → M} {T : DatedTree V} {S : DatedTree M}
    (h : Explains T S G σ) : (∀ t ∈ colorTriples G σ, DisplaysTriplet S.clusters t) ∧
      ∀ x y z, G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → DisplaysTriplet T.clusters ⟨x, y, z⟩ := by
  refine ⟨(necessary h).2.2, ?_⟩
  intro x y z hxy hxz hyz
  obtain ⟨hc, hx, hy, _⟩ := lca_spec T.hierarchy x y
  refine ⟨_, hc, hx, hy, fun hz => ?_⟩
  have sx := (le_of_not_gt (mt (h.2 x z).2 hxz)).trans (divergence_le T hc hx hz)
  have sy := (le_of_not_gt (mt (h.2 y z).2 hyz)).trans (divergence_le T hc hy hz)
  rw [divergence_symm S (σ y) (σ z)] at sy
  exact ((h.2 x y).1 hxy).not_ge
    ((divergence_triangle S (σ x) (σ z) (σ y)).trans (max_le sx sy))

end Necessity

/-! At level `k`, retain the gene edges whose species have already coalesced. -/

private def threshold {V : Type} (G : SimpleGraph V) (r : V → V → ℕ)
    (hs : ∀ x y, r x y = r y x) (k : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ r x y ≤ k
  symm.symm x y h := ⟨h.1.symm, (hs x y) ▸ h.2⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private theorem short_walk {V : Type} {G : SimpleGraph V} (h : Shortcuts G) {a b}
    (p : G.Walk a b) : a = b ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b d hab _ ih =>
    rcases ih with rfl | hbd | ⟨c, hbc, hcd⟩
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr ⟨b, hab, hbd⟩)
    · rcases h a b c d hab hbc hcd with hac | hbd | had
      · exact Or.inr (Or.inr ⟨c, hac, hcd⟩)
      · exact Or.inr (Or.inr ⟨b, hab, hbd⟩)
      · exact Or.inr (Or.inl had)

private theorem threshold_shortcuts {V : Type} {G : SimpleGraph V} (h : Shortcuts G)
    {r : V → V → ℕ} (hs : ∀ x y, r x y = r y x)
    (ht : ∀ x y z, r x z ≤ max (r x y) (r y z)) (k : ℕ) :
    Shortcuts (threshold G r hs k) := by
  intro a b c d hab hbc hcd
  have ac := (ht a b c).trans (max_le hab.2 hbc.2)
  have bd := (ht b c d).trans (max_le hbc.2 hcd.2)
  rcases h a b c d hab.1 hbc.1 hcd.1 with e | e | e
  · exact Or.inl ⟨e, ac⟩
  · exact Or.inr (Or.inl ⟨e, bd⟩)
  · exact Or.inr (Or.inr ⟨e, (ht a c d).trans (max_le ac hcd.2)⟩)

private theorem sufficient {V M : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype M] [DecidableEq M] (G : SimpleGraph V) (σ : V → M)
    (proper : ∀ x y, G.Adj x y → σ x ≠ σ y) (short : Shortcuts G)
    {H : Finset (Finset M)} (hH : IsHierarchy Finset.univ H)
    (display : ∀ t ∈ colorTriples G σ, DisplaysTriplet H t) :
    ∃ (T : DatedTree V) (S : DatedTree M), S.clusters = H ∧ Explains T S G σ := by
  classical
  let S : DatedTree M := ⟨H, hH, fun C => 2 * ((C.card : ℝ) - 1), by
    intro C _ D _ h
    have hc : (C.card : ℝ) < D.card := by exact_mod_cast Finset.card_lt_card h
    linarith⟩
  let r (x y : V) := (lcaCluster H (σ x) (σ y)).card - 1
  have rtime (x y) : S.divergence (σ x) (σ y) = 2 * (r x y : ℝ) := by
    obtain ⟨hc, _, _, _⟩ := lca_spec hH (σ x) (σ y)
    have hp := (hH.2.1 _ hc).1.card_pos
    simp [S, DatedTree.divergence, r, Nat.cast_sub (by omega : 1 ≤ (lcaCluster H (σ x) (σ y)).card)]
  have rs (x y) : r x y = r y x := congrArg (fun C : Finset M => C.card - 1)
    (lca_symm hH (σ x) (σ y))
  have rt (x y z) : r x z ≤ max (r x y) (r y z) := by
    have h := divergence_triangle S (σ x) (σ y) (σ z)
    simp only [rtime, le_max_iff] at h
    rcases h with h | h
    · exact le_max_of_le_left (by exact_mod_cast (by linarith : (r x z : ℝ) ≤ r x y))
    · exact le_max_of_le_right (by exact_mod_cast (by linarith : (r x z : ℝ) ≤ r y z))
  have req (x y) : r x y = 0 ↔ σ x = σ y := by
    obtain ⟨_, hx, hy, _⟩ := lca_spec hH (σ x) (σ y)
    constructor
    · intro h0
      exact Finset.card_le_one.mp (by unfold r at h0; omega) _ hx _ hy
    · intro e
      simp [r, e, lca_self hH]
  let B := Fintype.card M + 1
  have bound (x y) : r x y < B := by
    have := Finset.card_le_univ (lcaCluster H (σ x) (σ y))
    dsimp [B, r]; omega
  let K (k : ℕ) := threshold G r rs k
  let P (x y : V) (k : ℕ) := B ≤ k ∨ (K k).Reachable x y
  have exP (x y) : ∃ k, P x y k := ⟨B, Or.inl le_rfl⟩
  let lev (x y) := Nat.find (exP x y)
  have level (x y k) : lev x y ≤ k ↔ P x y k := by
    refine ⟨fun h => ?_, Nat.find_min' (exP x y)⟩
    rcases Nat.find_spec (exP x y) with hb | hr
    · exact Or.inl (hb.trans h)
    · exact Or.inr (SimpleGraph.Reachable.mono (G := K (lev x y)) (G' := K k)
        (fun _ _ e => ⟨e.1, e.2.trans h⟩) hr)
  have ls (x y) : lev x y = lev y x := by
    have flip (u v : V) : lev u v ≤ lev v u := by
      apply (level ..).2
      rcases (level v u _).1 le_rfl with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    exact le_antisymm (flip x y) (flip y x)
  have ltg (x y z) : lev x z ≤ max (lev x y) (lev y z) := by
    apply (level ..).2
    rcases (level x y _).1 (le_max_left _ (lev y z)) with h | h
    · exact Or.inl h
    rcases (level y z _).1 (le_max_right (lev x y) _) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (h.trans h')
  have lzero (x y) : lev x y = 0 ↔ x = y := by
    constructor
    · intro e
      rcases (level x y 0).1 e.le with hb | hr
      · dsimp [B] at hb; omega
      · obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons e _ => exact (proper _ _ e.1 ((req _ _).1 (Nat.eq_zero_of_le_zero e.2))).elim
    · rintro rfl
      exact Nat.eq_zero_of_le_zero ((level ..).2 (Or.inr (.refl _)))
  have recognize (x y) : G.Adj x y ↔ 0 < r x y ∧ lev x y ≤ r x y := by
    constructor
    · intro e
      exact ⟨Nat.pos_of_ne_zero (mt (req _ _).1 (proper _ _ e)), (level ..).2
        (Or.inr (SimpleGraph.Adj.reachable (G := K (r x y)) ⟨e, le_rfl⟩))⟩
    · rintro ⟨hpos, hle⟩
      rcases (level ..).1 hle with hb | hr
      · exact (Nat.not_le_of_lt (bound x y) hb).elim
      obtain ⟨p⟩ := hr
      rcases short_walk (threshold_shortcuts short rs rt _) p with e | h | ⟨z, hx, hy⟩
      · exact (hpos.ne' ((req x y).2 (congrArg σ e))).elim
      · exact h.1
      · by_contra hxy
        have tmem : (⟨σ x, σ y, σ z⟩ : Triplet M) ∈ colorTriples G σ :=
          ⟨x, y, z, rfl, mt (req x y).2 hpos.ne', proper _ _ hx.1,
            proper _ _ hy.1.symm, hx.1, hy.1.symm, hxy⟩
        obtain ⟨C, hc, hxC, hyC, hzC⟩ := display _ tmem
        obtain ⟨ha, _, _, hm⟩ := lca_spec hH (σ x) (σ y)
        obtain ⟨hb, hxB, hzB, _⟩ := lca_spec hH (σ x) (σ z)
        have hCB : C ⊂ lcaCluster H (σ x) (σ z) := by
          rcases hH.2.2.2 _ hc _ hb with h | h | h
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => hzC (e ▸ hzB)⟩
          · exact (hzC (h hzB)).elim
          · exact (Finset.disjoint_left.mp h hxC hxB).elim
        have h₁ := Finset.card_le_card (hm _ hc hxC hyC)
        have h₂ := Finset.card_lt_card hCB
        have h₃ := (hH.2.1 _ ha).1.card_pos
        have h₄ : r x z ≤ r x y := hx.2
        dsimp [r] at h₄
        omega
  let g (x y) : ℝ := (2 * lev x y - 1 : ℕ)
  have gu : IsUltrametric g := by
    refine ⟨fun x y => by simp only [g, ls x y], fun x => by simp [g, (lzero x x).2 rfl], ?_, ?_⟩
    · intro x y hne
      have hpos := Nat.pos_of_ne_zero (mt (lzero x y).1 hne)
      dsimp only [g]
      exact_mod_cast (by omega : 0 < 2 * lev x y - 1)
    · intro x y z
      dsimp only [g]
      rcases le_max_iff.mp (ltg x y z) with h | h
      · exact le_max_of_le_left (by exact_mod_cast (by omega : 2 * lev x z - 1 ≤ 2 * lev x y - 1))
      · exact le_max_of_le_right (by exact_mod_cast (by omega : 2 * lev x z - 1 ≤ 2 * lev y z - 1))
  obtain ⟨HT, date, tree, leaf, inc, pairs⟩ := (isUltrametric_iff_isDatedTreeMetric g).1 gu
  let T : DatedTree V := ⟨HT, tree, date, inc⟩
  have rep (x y) : T.divergence x y = g x y := by
    obtain ⟨C, hc, hx, hy, heq, hm⟩ := pairs x y
    obtain ⟨ha, hxa, hya, hma⟩ := lca_spec tree x y
    have e := Finset.Subset.antisymm (hma _ hc hx hy) (hm _ ha hxa hya)
    exact (congrArg date e).trans heq.symm
  refine ⟨T, S, rfl, fun x => by simp [T, S, leaf], fun x y => ?_⟩
  rw [rep, rtime, recognize]
  change _ ↔ ((2 * lev x y - 1 : ℕ) : ℝ) < 2 * (r x y : ℝ)
  exact_mod_cast (by omega : 0 < r x y ∧ lev x y ≤ r x y ↔ 2 * lev x y - 1 < 2 * r x y)

/-- A finite nonempty simple graph with genes colored by any finite species set (not
necessarily surjectively) is an LDT graph if and only if no edge is monochromatic, it
contains no induced four-vertex path, and a single species hierarchy on the entire color
set displays all its color triples. Display means a cluster contains the two ingroup
species but omits the outgroup. No connectedness assumption is needed.

Sources: Schaller, Lafond, Stadler, Wieseke and Hellmuth, *Indirect identification of
horizontal gene transfer*, J. Math. Biol. 83 (2021), Theorem 3 and Definition 10,
https://doi.org/10.1007/s00285-021-01631-0. -/
theorem isLDT_iff {V M : Type} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype M]
    [DecidableEq M] (G : SimpleGraph V) (σ : V → M) :
    IsLDT G σ ↔ (∀ x y, G.Adj x y → σ x ≠ σ y) ∧
      ¬ (SimpleGraph.pathGraph 4).IsIndContained G ∧
      ∃ H, IsHierarchy Finset.univ H ∧ ∀ t ∈ colorTriples G σ, DisplaysTriplet H t := by
  constructor
  · rintro ⟨T, S, h⟩
    obtain ⟨hp, hs, hd⟩ := necessary h
    exact ⟨hp, (shortcuts_iff G).1 hs, S.clusters, S.hierarchy, hd⟩
  · rintro ⟨hp, hs, H, hH, hd⟩
    obtain ⟨T, S, _, h⟩ := sufficient G σ hp ((shortcuts_iff G).2 hs) hH hd
    exact ⟨T, S, h⟩

/-- For a finite nonempty LDT graph with coloring `σ` into a finite species set, **every**
hierarchy on that species set displaying its color triples is the species hierarchy of an
explaining pair of dated trees. The topology is fixed, not its dates.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Corollary 4 (μ-free form, Definition 8), https://doi.org/10.1007/s00285-021-01631-0. -/
theorem IsLDT.exists_explainingTrees {V M : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype M] [DecidableEq M] {G : SimpleGraph V} {σ : V → M} (h : IsLDT G σ)
    {H : Finset (Finset M)} (hH : IsHierarchy Finset.univ H)
    (hd : ∀ t ∈ colorTriples G σ, DisplaysTriplet H t) :
    ∃ (T : DatedTree V) (S : DatedTree M), S.clusters = H ∧ Explains T S G σ := by
  obtain ⟨T, S, h⟩ := h
  obtain ⟨hp, hs, _⟩ := necessary h
  exact sufficient G σ hp hs hH hd

/-- Restricting a finite LDT graph with coloring `σ` to a nonempty subset of genes induces
another LDT graph, with the coloring restricted on its domain and the finite species set
unchanged. Neither coloring needs to be surjective.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Corollary 3, https://doi.org/10.1007/s00285-021-01631-0. -/
theorem IsLDT.induce {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} {σ : V → M} (h : IsLDT G σ) (W : Set V) [Fintype W] [Nonempty W] :
    IsLDT (G.induce W) (fun x => σ x.val) := by
  obtain ⟨T, S, h⟩ := h
  obtain ⟨hp, hs, hd⟩ := necessary h
  apply (isLDT_iff _ _).2
  refine ⟨fun x y hxy => hp x y hxy, (shortcuts_iff _).1 ?_, S.clusters, S.hierarchy, ?_⟩
  · intro a b c d hab hbc hcd
    exact hs a b c d hab hbc hcd
  · rintro t ⟨x, y, z, ht, hxy, hxz, hyz, ha, hb, hn⟩
    exact hd t ⟨x.val, y.val, z.val, ht, hxy, hxz, hyz, ha, hb, hn⟩

end Phylogenetics.LaterDivergence

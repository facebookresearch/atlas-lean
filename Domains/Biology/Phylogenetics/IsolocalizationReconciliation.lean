/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal

/-!
# Isolocalization confounds gene tree reconciliation

Isorthology is measured in the true history, not in the gene tree being reconciled. A mutant
edge at a surviving duplication below a surviving speciation separates extant functional lineages.
The global obstruction does not require the speciation and duplication to share a witness gene.

Sources: K. M. Swenson and N. El-Mabrouk, *Gene trees and species trees: irreconcilable
differences*, BMC Bioinformatics 13 (Suppl 19), S15 (2012), Definitions 2–5, Hypothesis 1,
Theorem 1 and Corollaries 1–2. https://doi.org/10.1186/1471-2105-13-S19-S15
-/

@[expose] public section

namespace Biology.Phylogenetics.Isolocalization

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

/-- An event-labelled binary history with extant leaf set `extant`; other leaves are losses.
At each internal vertex, `mutant = none` denotes speciation; `some m` denotes duplication with
child `m` the mutant and the unique other child the retainer. No positional role is prescribed.
Sources: Swenson and El-Mabrouk (2012), “Histories” and Hypothesis 1. -/
structure History (V : Type*) [Fintype V] where
  /-- A finite rooted binary tree, including its loss leaves.
  Sources: Swenson and El-Mabrouk (2012), “Trees” and “Histories”. -/
  tree : RootedBinTree V
  /-- The subset of vertices observed as extant genes.
  Sources: Swenson and El-Mabrouk (2012), “Histories”. -/
  extant : Set V
  /-- Every observed gene is a leaf of the history.
  Sources: Swenson and El-Mabrouk (2012), “Histories”. -/
  extant_leaf : ∀ x ∈ extant, tree.IsLeaf x
  /-- The unique mutant child at a duplication; no mutant at a speciation or leaf.
  Sources: Swenson and El-Mabrouk (2012), Hypothesis 1. -/
  mutant : V → Option V
  /-- If `d` specifies mutant `m`, then `m` is a child of `d`.
  Sources: Swenson and El-Mabrouk (2012), Hypothesis 1. -/
  mutant_child : ∀ {d m}, mutant d = some m → m ∈ tree.children d

/-- `u` is the least common ancestor of vertices `x,y` in a finite rooted binary tree `T`:
it is above both and below every common ancestor, with ancestry including equality.
Sources: Swenson and El-Mabrouk (2012), “Trees”. -/
def IsPairLCA {V : Type*} [Fintype V] (T : RootedBinTree V) (x y u : V) : Prop :=
  T.Le x u ∧ T.Le y u ∧ ∀ v, T.Le x v → T.Le y v → T.Le u v

/-- For a finite rooted binary tree `T` and vertex labels `f : Γ → V`, the cluster of `a,b`
consists of labels below every common ancestor of `f a,f b`, hence below their LCA. With only
extant leaves labelled, this describes the loss-pruned topology: neither deleting unlabelled
branches nor suppressing a unary vertex changes which labels are below the pair's LCA.
Sources: Swenson and El-Mabrouk (2012), “Trees” and the proof of Theorem 1. -/
def pairClade {V Γ : Type*} [Fintype V] (T : RootedBinTree V) (f : Γ → V) (a b : Γ) : Set Γ :=
  {z | ∀ u, T.Le (f a) u → T.Le (f b) u → T.Le (f z) u}

/-- In a finite rooted binary tree with vertex labelling `f`, let `u` be the LCA of `f a,f b`.
Then `z` belongs to their pair cluster exactly when `f z` descends from `u`, including equality.
Sources: Swenson and El-Mabrouk (2012), “Trees” and Definition 5; characterization derived here. -/
theorem mem_pairClade_iff_of_isPairLCA {V Γ : Type*} [Fintype V] {T : RootedBinTree V}
    {f : Γ → V} {a b z : Γ} {u : V} (hu : IsPairLCA T (f a) (f b) u) :
    z ∈ pairClade T f a b ↔ T.Le (f z) u :=
  ⟨fun h => h u hu.1 hu.2.1, fun h v ha hb => le_trans T h (hu.2.2 v ha hb)⟩

variable {V : Type*} [Fintype V]

/-- The mutant edges on the root-to-`v` path, represented by their lower endpoints. Equality
of traces at an ancestor and a descendant means no mutant edge intervened: the descendant
retained the ancestral function throughout, not merely a function with the same final name.
Sources: Swenson and El-Mabrouk (2012), Definition 3 and Hypothesis 1; path encoding derived
here. -/
def History.mutantTrace (H : History V) (v : V) : Set V :=
  {m | (∃ d, H.mutant d = some m) ∧ H.tree.Le v m}

/-- Distinct extant genes `a,b` survive the speciation `s` as isorthologs: `s` is their LCA,
`s` is not a duplication, and both paths from `s` to the genes retain the function of `s`.
Sources: Swenson and El-Mabrouk (2012), Definitions 2–3, Hypothesis 1 and Theorem 1. -/
def History.IsorthologsAt (H : History V) (s : V) (a b : H.extant) : Prop :=
  a ≠ b ∧ H.mutant s = none ∧ IsPairLCA H.tree a b s ∧
    H.mutantTrace a = H.mutantTrace s ∧ H.mutantTrace b = H.mutantTrace s

/-- The duplication `d` survives through the extant genes `x,y` if it has a mutant child and
is their LCA. Thus each of its two daughter subtrees has an extant descendant.
Sources: Swenson and El-Mabrouk (2012), Definition 4 and the paragraph before Theorem 1. -/
def History.ParalogsAt (H : History V) (d : V) (x y : H.extant) : Prop :=
  (∃ m, H.mutant d = some m) ∧ IsPairLCA H.tree x y d

/-- Two extant genes belong to the same isorthogroup if they are the same gene or if they are
isorthologs at a speciation of the true history.
Sources: Swenson and El-Mabrouk (2012), Definition 3 and the discussion following it. -/
def History.SameGroup (H : History V) (a b : H.extant) : Prop :=
  a = b ∨ ∃ s, H.IsorthologsAt s a b

/-- Given pair clusters `C` on the extant genes and a leaf set `A`, isolocalization on `A`
means that for any isorthologs `a,b` in `A`, every leaf of `A` in `C a b` belongs to the
isorthogroup of each endpoint. Take all genes for the whole tree, or a clade for a subtree.
Sources: Swenson and El-Mabrouk (2012), Definition 5 and Corollary 2. -/
def History.IsolocalizedOn (H : History V) (C : H.extant → H.extant → Set H.extant)
    (A : Set H.extant) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (∃ s, H.IsorthologsAt s a b) →
    ∀ z ∈ A, z ∈ C a b → H.SameGroup z a ∧ H.SameGroup z b

private theorem trace_eq_of_sameGroup {H : History V} {a b : H.extant} (h : H.SameGroup a b) :
    H.mutantTrace a = H.mutantTrace b := by
  rcases h with rfl | ⟨s, _, _, _, ha, hb⟩
  · rfl
  · exact ha.trans hb.symm

private theorem through_child (T : RootedBinTree V) {x d : V} (hx : T.Le x d) (hne : x ≠ d) :
    ∃ c ∈ T.children d, T.Le x c := by
  classical
  obtain ⟨k, hk⟩ := hx
  cases k with
  | zero => exact (hne (Option.some.inj hk)).elim
  | succ k =>
    rw [ancestor_succ] at hk
    cases hc : T.ancestor k x with
    | none => simp [hc] at hk
    | some c =>
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hc] using hk⟩, k, hc⟩

private theorem trace_ne_of_paralogs {H : History V} {d : V} {x y : H.extant}
    (h : H.ParalogsAt d x y) : H.mutantTrace x ≠ H.mutantTrace y := by
  classical
  obtain ⟨⟨m, hm⟩, hx, hy, hleast⟩ := h
  have hmem := H.mutant_child hm
  have hd := child_internal H.tree hmem
  have split (a : H.extant) (ha : H.tree.Le a d) : ∃ c ∈ H.tree.children d, H.tree.Le a c :=
    through_child H.tree ha (fun he => hd (he ▸ H.extant_leaf a a.property))
  obtain ⟨c, hc, hxc⟩ := split x hx
  obtain ⟨e, he, hye⟩ := split y hy
  have apart (v : V) (hv : v ∈ H.tree.children d) (h₁ : H.tree.Le x v) (h₂ : H.tree.Le y v) :
      False := by
    have hle := le_depth H.tree (hleast v h₁ h₂)
    have hdepth := depth_child H.tree hv
    omega
  have hce : c ≠ e := fun eq => apart e he (eq ▸ hxc) hye
  have hcard : (H.tree.children d).card = 2 :=
    (H.tree.binary d).resolve_left (fun hzero => hd (Finset.card_eq_zero.mp hzero))
  have cover : H.tree.children d = {c, e} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hc
      · simpa only [Finset.mem_singleton.mp hv] using he
    · simp [hcard, hce]
  have hmce : m = c ∨ m = e := by
    simpa only [cover, Finset.mem_insert, Finset.mem_singleton] using hmem
  intro eq
  have side : H.tree.Le x m ↔ H.tree.Le y m := by
    have iff := Set.ext_iff.mp eq m
    exact ⟨fun h => (iff.mp ⟨⟨d, hm⟩, h⟩).2, fun h => (iff.mpr ⟨⟨d, hm⟩, h⟩).2⟩
  rcases hmce with rfl | rfl
  · exact apart _ hc hxc (side.mp hxc)
  · exact apart _ he (side.mpr hye) hye

/-- The true history restricted to its extant leaves fails isolocalization under these hypotheses:
* At `s`, an extant isortholog pair survives a speciation.
* At `d`, an extant paralog pair survives a duplication.
* The duplication `d` descends from `s` (equality is excluded by the event labels).
The pairs need not share a gene.
Sources: Swenson and El-Mabrouk (2012), Theorem 1. -/
theorem not_isolocalized_of_surviving_duplication (H : History V) {s d : V}
    (hs : ∃ a b, H.IsorthologsAt s a b) (hd : ∃ x y, H.ParalogsAt d x y)
    (hds : H.tree.Le d s) : ¬ H.IsolocalizedOn (pairClade H.tree Subtype.val) Set.univ := by
  obtain ⟨a, b, hab⟩ := hs
  obtain ⟨x, y, hxy⟩ := hd
  intro iso
  have mono {z : H.extant} (hz : H.tree.Le z d) : z ∈ pairClade H.tree Subtype.val a b :=
    (mem_pairClade_iff_of_isPairLCA hab.2.2.1).mpr (le_trans H.tree hz hds)
  have group := iso a (Set.mem_univ _) b (Set.mem_univ _) ⟨s, hab⟩
  have hxa := trace_eq_of_sameGroup (group x (Set.mem_univ _) (mono hxy.2.1)).1
  have hya := trace_eq_of_sameGroup (group y (Set.mem_univ _) (mono hxy.2.2.1)).1
  exact trace_ne_of_paralogs hxy (hxa.trans hya.symm)

variable {W S : Type*} [Fintype W] [Fintype S]

/-- The observable branching data of extant genes `a,b`: their leaf-labelled LCA cluster,
and whether that LCA is a duplication for the internal-node labels `dup` on `T`. The map `f`
identifies genes with their vertices. Pruning losses discards no branching event of an extant pair.
Sources: Swenson and El-Mabrouk (2012), “Reconciliation” and Definition 4; encoding derived here. -/
def branchingRecord {Γ : Type*} (T : RootedBinTree W) (f : Γ → W) (dup : W → Prop) (a b : Γ) :
    Set Γ × Prop :=
  (pairClade T f a b, ∃ u, IsPairLCA T (f a) (f b) u ∧ dup u)

/-- For a gene tree `G` bijectively leaf-labelled by extant genes, species tree `T` and species
assignment `lab`, an LCA reconciliation matches the extant branching records of `H` if there is
an LCA map sending gene leaves to species leaves and all pair records agree (clusters and
speciation/duplication labels). This is necessary for equivalence of histories; it does not
require agreement on invisible losses.
Sources: Swenson and El-Mabrouk (2012), “Reconciliation” and Corollary 1; observable test
derived here. -/
def History.MatchesReconciliation (H : History V) (G : RootedBinTree W)
    (leaf : H.extant ≃ {w // G.IsLeaf w}) (T : RootedBinTree S) (lab : W → S) : Prop :=
  ∃ M, IsLCAReconciliation G T lab M ∧ (∀ w, G.IsLeaf w → T.IsLeaf (lab w)) ∧
    branchingRecord G (fun a => (leaf a).val) (IsDup G T M) =
      branchingRecord H.tree Subtype.val (fun d => (H.mutant d).isSome)

/-- For a gene tree `G` bijectively labelled by the extant genes, if its pair clusters differ
from those of the true history, no LCA reconciliation with species tree `T` and assignment
`lab` matches the true history's extant branching records.
Sources: Swenson and El-Mabrouk (2012), “Reconciliation”; projection to topology derived here. -/
theorem not_matchesReconciliation_of_clades_ne (H : History V) (G : RootedBinTree W)
    (leaf : H.extant ≃ {w // G.IsLeaf w}) (T : RootedBinTree S) (lab : W → S)
    (hne : pairClade G (fun a => (leaf a).val) ≠ pairClade H.tree Subtype.val) :
    ¬ H.MatchesReconciliation G leaf T lab := by
  rintro ⟨_, _, _, he⟩
  exact hne (funext fun a => funext fun b => congrArg Prod.fst (congrFun (congrFun he a) b))

/-- The gene tree and the loss-pruned history differ on an extant pair's cluster provided:
* `G` is a rooted binary gene tree bijectively labelled by the extant genes of `H`.
* An isortholog pair survives the speciation `s` in `H`.
* A paralog pair survives the duplication `d` in `H`.
* `d` descends from `s`.
* The whole gene tree `G` is isolocalized for the true isorthology relation.
Thus the topology required by an equivalent reconciliation already fails.
Sources: Swenson and El-Mabrouk (2012), Corollary 1. -/
theorem isolocalization_confounds_reconciliation (H : History V) (G : RootedBinTree W)
    (leaf : H.extant ≃ {w // G.IsLeaf w}) {s d : V}
    (hs : ∃ a b, H.IsorthologsAt s a b) (hd : ∃ x y, H.ParalogsAt d x y)
    (hds : H.tree.Le d s) (iso : H.IsolocalizedOn (pairClade G (fun a => (leaf a).val)) Set.univ) :
    pairClade G (fun a => (leaf a).val) ≠ pairClade H.tree Subtype.val := by
  intro he
  exact not_isolocalized_of_surviving_duplication H hs hd hds (he ▸ iso)

/-- The gene tree and the loss-pruned history differ on an extant pair's cluster provided:
* `G` is a rooted binary gene tree bijectively labelled by the extant genes of `H`.
* `a,b` survive the speciation `s` as isorthologs in `H`.
* `b,z` survive the duplication `d` as paralogs in `H`.
* `d` descends from `s`.
* `a`, `b` and `z` are all leaves of the subtree of `G` at `r`.
* That subtree is isolocalized. No condition is imposed on the remainder of `G`.
Sources: Swenson and El-Mabrouk (2012), Corollary 2. -/
theorem subtree_isolocalization_confounds_reconciliation (H : History V) (G : RootedBinTree W)
    (leaf : H.extant ≃ {w // G.IsLeaf w}) {r : W} {s d : V} {a b z : H.extant}
    (hs : H.IsorthologsAt s a b) (hd : H.ParalogsAt d b z)
    (hds : H.tree.Le d s) (ha : G.Le (leaf a) r) (hb : G.Le (leaf b) r) (hz : G.Le (leaf z) r)
    (iso : H.IsolocalizedOn (pairClade G (fun i => (leaf i).val)) {i | G.Le (leaf i) r}) :
    pairClade G (fun i => (leaf i).val) ≠ pairClade H.tree Subtype.val := by
  intro he
  have hin : z ∈ pairClade H.tree Subtype.val a b :=
    (mem_pairClade_iff_of_isPairLCA hs.2.2.1).mpr (le_trans H.tree hd.2.2.1 hds)
  rw [← he] at hin
  exact trace_ne_of_paralogs hd (trace_eq_of_sameGroup ((iso a ha b hb ⟨s, hs⟩ z hz hin).2)).symm

end Biology.Phylogenetics.Isolocalization

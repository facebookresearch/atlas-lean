/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs

/-!
# Rooted subtree prune and regraft in cluster coordinates

The cut criterion lifts to distance one under the rooted, leaf-labelled tree representation.
One move cannot change both the rooted triples inside a common cluster and the triples seen
when that cluster is contracted to a representative leaf.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork

/-- Pruning the pendant cluster `A` from a rooted tree with cluster family `H` removes `A` from
all clusters, discards empty results and identifies equal results. This set formula is defined
for any family of subsets, without requiring that `A` is a cluster.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and proof of Theorem 6.8. -/
def prunedClusters {X : Type*} (H : Set (Set X)) (A : Set X) : Set (Set X) :=
  {B | B.Nonempty ∧ ∃ C ∈ H, C \ A = B}

/-- The one-prune-and-regraft graph on a set `P` of rooted trees represented by cluster families.
Two distinct families are joined if they contain a common pendant cluster `A`, agree on all its
subclusters, and give the same remaining tree after pruning `A`. On arbitrary families the same
formula simply defines a simple graph.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and proof of Theorem 6.8 (line 6). -/
def clusterSPRGraph {X : Type*} (P : Set (Set (Set X))) : SimpleGraph P where
  Adj H K := H ≠ K ∧ ∃ A, A ∈ H.1 ∧ A ∈ K.1 ∧
    (∀ B ⊆ A, B ∈ H.1 ↔ B ∈ K.1) ∧ prunedClusters H.1 A = prunedClusters K.1 A
  symm.symm := fun _ _ ⟨hne, A, hH, hK, hsub, hprune⟩ =>
    ⟨hne.symm, A, hK, hH, fun B hB => (hsub B hB).symm, hprune.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

/-- Two cluster families contain **conflicting rooted triples on `D`** if there are clusters `U`
of the first tree and `V` of the second, and three labels in `D`: one in `U` only, one in `V`
only and one in both. Thus one family groups the first and third against the second, while the
other groups the second and third against the first.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §6 (rooted triples). -/
def CrossingClustersOn {X : Type*} (H K : Set (Set X)) (D : Set X) : Prop :=
  ∃ U ∈ H, ∃ V ∈ K, ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D,
    x ∈ U ∧ x ∉ V ∧ y ∉ U ∧ y ∈ V ∧ z ∈ U ∧ z ∈ V

private theorem laminar_no_cross {X : Type*} {H : Set (Set X)}
    (hl : ∀ U ∈ H, ∀ V ∈ H, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    {U V : Set X} (hU : U ∈ H) (hV : V ∈ H) {x y z : X} (h₁ : x ∈ U) (h₂ : x ∉ V)
    (h₃ : y ∉ U) (h₄ : y ∈ V) (h₅ : z ∈ U) (h₆ : z ∈ V) : False := by
  rcases hl _ hU _ hV with h | h | h
  · exact h₂ (h h₁)
  · exact h₃ (h h₄)
  · exact Set.disjoint_left.mp h h₅ h₆

/-- Let two vertices `H,K` of a cluster prune-and-regraft graph have laminar cluster families:
within each family clusters are nested or disjoint. Let `B` be a cluster of `H`. If the families
have conflicting rooted triples inside `B` and also on `(X ∖ B) ∪ {b}` for *each* `b ∈ B`, then
they are not adjacent. There is no assumption that the changing subtrees are disjoint.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, exclusion of extra edges in Lemma 5.5;
the cluster-family version is derived here. -/
theorem not_clusterSPRGraph_adj_of_crossings {X : Type*} {P : Set (Set (Set X))} {H K : P}
    (hlH : ∀ U ∈ H.1, ∀ V ∈ H.1, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (hlK : ∀ U ∈ K.1, ∀ V ∈ K.1, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    {B : Set X} (hB : B ∈ H.1) (hin : CrossingClustersOn H.1 K.1 B)
    (hout : ∀ b ∈ B, CrossingClustersOn H.1 K.1 (insert b Bᶜ)) : ¬ (clusterSPRGraph P).Adj H K := by
  rintro ⟨_, A, hAH, _, hs, he⟩
  have inside {D : Set X} (hD : D ⊆ A) (h : CrossingClustersOn H.1 K.1 D) : False := by
    obtain ⟨U, hU, V, hV, x, dx, y, dy, z, _, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    rcases hlH U hU A hAH with hu | hu | hu
    · exact laminar_no_cross hlK ((hs U hu).mp hU) hV h₁ h₂ h₃ h₄ h₅ h₆
    · exact h₃ (hu (hD dy))
    · exact Set.disjoint_left.mp hu h₁ (hD dx)
  have outside {D : Set X} (hd : Disjoint D A) (h : CrossingClustersOn H.1 K.1 D) : False := by
    obtain ⟨U, hU, V, hV, x, dx, y, dy, z, dz, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    have cut : U \ A ∈ prunedClusters H.1 A :=
      ⟨⟨x, h₁, Set.disjoint_left.mp hd dx⟩, U, hU, rfl⟩
    rw [he] at cut
    obtain ⟨_, W, hW, hw⟩ := cut
    have agree {j : X} (dj : j ∈ D) : j ∈ W ↔ j ∈ U := by
      simpa [Set.disjoint_left.mp hd dj] using Set.ext_iff.mp hw j
    exact laminar_no_cross hlK hW hV ((agree dx).mpr h₁) h₂
      (fun h => h₃ ((agree dy).mp h)) h₄ ((agree dz).mpr h₅) h₆
  by_cases hBA : B ⊆ A
  · exact inside hBA hin
  rcases hlH A hAH B hB with hab | hab | dis
  · obtain ⟨b, hb, hbA⟩ := Set.not_subset.mp hBA
    apply outside (D := insert b Bᶜ) _ (hout b hb)
    apply Set.disjoint_left.mpr
    rintro x (rfl | hx) hxA
    · exact hbA hxA
    · exact hx (hab hxA)
  · exact hBA hab
  · exact outside dis.symm hin

section RootedDistance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- For a finite taxon type `Y` with distinguished root leaf `ρ`, the cluster family of a
`ρ`-augmented binary tree consists of the ordinary taxon sets of all its clusters seen from `ρ`.
The auxiliary label `ρ` belongs to none of these clusters.

Sources: Bordewich and Semple, *On the computational complexity of the rooted subtree prune
and regraft distance* (2005), §2; Döcker, Linz and Semple, arXiv:2211.06549, §2. -/
def rootedClusterFamily (ρ : Y) (T : UnrootedBinaryTree Y) : Set (Set Y) :=
  {A | ∃ C ∈ clusterSet T ρ, (C : Set Y) = A}

private abbrev TripletIn (H : Set (Set Y)) (a b c : Y) :=
  ∃ C ∈ H, a ∈ C ∧ b ∈ C ∧ c ∉ C

private theorem rootedTriplet_iff (T : UnrootedBinaryTree Y) (ρ a b c : Y) :
    Cslib.Bioinformatics.Phylogenetics.Splits.DisplaysQuartet T a b c ρ ↔
      TripletIn (rootedClusterFamily ρ T) a b c := by
  unfold Cslib.Bioinformatics.Phylogenetics.Splits.DisplaysQuartet
  rw [← splitSet_eq_edgeSplits T ρ]
  constructor
  · rintro ⟨C, hC, ha, hb, hc, hρ⟩
    rcases Finset.mem_union.mp hC with h | h
    · exact ⟨C, ⟨C, h, rfl⟩, ha, hb, hc⟩
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
      exact (notMem_of_mem_clusterSet T ρ hD (by simpa using hρ)).elim
  · rintro ⟨_, ⟨C, h, rfl⟩, ha, hb, hc⟩
    exact ⟨C, Finset.mem_union_left _ h, ha, hb, hc, notMem_of_mem_clusterSet T ρ h⟩

private theorem inside_triplet {ρ a b c : Y} {T U : UnrootedBinaryTree Y} {A : Set Y}
    (hA : A ∈ rootedClusterFamily ρ T)
    (hsub : ∀ D ⊆ A, D ∈ rootedClusterFamily ρ T → D ∈ rootedClusterFamily ρ U)
    (ha : a ∈ A) (hc : c ∈ A) (h : TripletIn (rootedClusterFamily ρ T) a b c) :
    TripletIn (rootedClusterFamily ρ U) a b c := by
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨_, ⟨C, hC, rfl⟩, h₁, h₂, h₃⟩ := h
  have hn := (isBinaryHierarchy_clusterSet T ρ).2.2.2.1 C hC A' hA'
  rcases hn with h₄ | h₄ | h₄
  · exact ⟨C, hsub _ h₄ ⟨C, hC, rfl⟩, h₁, h₂, h₃⟩
  · exact (h₃ (h₄ hc)).elim
  · exact (Finset.disjoint_left.mp h₄ h₁ ha).elim

omit [Fintype Y] [DecidableEq Y] in
private theorem outside_triplet {a b c : Y} {H K : Set (Set Y)} {A : Set Y}
    (he : prunedClusters H A = prunedClusters K A) (ha : a ∉ A) (hb : b ∉ A) (hc : c ∉ A)
    (h : TripletIn H a b c) : TripletIn K a b c := by
  obtain ⟨C, hC, h₁, h₂, h₃⟩ := h
  have hw : C \ A ∈ prunedClusters H A := ⟨⟨a, h₁, ha⟩, C, hC, rfl⟩
  rw [he] at hw
  obtain ⟨_, D, hD, hDC⟩ := hw
  have key (z : Y) (hz : z ∉ A) : z ∈ D ↔ z ∈ C := by
    simpa [hz] using Set.ext_iff.mp hDC z
  exact ⟨D, hD, (key a ha).mpr h₁, (key b hb).mpr h₂, fun hz => h₃ ((key c hc).mp hz)⟩

/-- If the cluster families of two rooted binary trees on a finite label type with auxiliary root
leaf `ρ` are adjacent in the prune-and-regraft graph of a family containing both, their rooted
subtree-prune-and-regraft distance is exactly one (not merely at most one).

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and Theorem 6.8, proof, line 6;
Bordewich and Semple (2005), §2, the rooted agreement-forest representation of an rSPR move. -/
theorem rsprDist_eq_one_of_clusterSPRGraph_adj {ρ : Y} {T U : UnrootedBinaryTree Y}
    {P : Set (Set (Set Y))} {hT : rootedClusterFamily ρ T ∈ P} {hU : rootedClusterFamily ρ U ∈ P}
    (h : (clusterSPRGraph P).Adj ⟨_, hT⟩ ⟨_, hU⟩) : rsprDist ρ T U = 1 := by
  obtain ⟨hne, A, hA, hA', hsub, he⟩ := h
  have hnot : ¬ T.Iso U := by
    intro hTU
    apply hne
    apply Subtype.ext
    simp only [rootedClusterFamily, clusterSet_eq_of_iso hTU ρ]
  obtain ⟨A', hA₀, rfl⟩ := hA
  obtain ⟨A'', hA₁, hcoe⟩ := hA'
  have hsame : A'' = A' := Finset.coe_injective hcoe
  subst A''
  have hroot := notMem_of_mem_clusterSet T ρ hA₀
  have edge {V : UnrootedBinaryTree Y} (hC : A' ∈ clusterSet V ρ) : A' ∈ edgeSplits V := by
    rw [← splitSet_eq_edgeSplits V ρ]; exact Finset.mem_union_left _ hC
  have step : IsRSPRStep ρ T U := by
    refine ⟨A', hroot, edge hA₀, edge hA₁, ?_, ?_⟩
    · intro a ha b hb c hc _
      rw [rootedTriplet_iff, rootedTriplet_iff]
      exact ⟨outside_triplet he (Finset.mem_compl.mp ha) (Finset.mem_compl.mp hb)
        (Finset.mem_compl.mp hc), outside_triplet he.symm (Finset.mem_compl.mp ha)
        (Finset.mem_compl.mp hb) (Finset.mem_compl.mp hc)⟩
    · intro a ha b _ c hc hd
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp at hd
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp at hd
      rw [rootedTriplet_iff, rootedTriplet_iff]
      exact ⟨inside_triplet ⟨A', hA₀, rfl⟩ (fun D hD => (hsub D hD).mp) ha hc,
        inside_triplet ⟨A', hA₁, rfl⟩ (fun D hD => (hsub D hD).mpr) ha hc⟩
  have h1 : RSPRReachIn ρ 1 T U := by
    refine ⟨fun i : Fin 2 => if i = 0 then T else U, rfl, ?_, ?_⟩
    · change (if Fin.last 1 = 0 then T else U).Iso U
      simp only [show Fin.last 1 ≠ 0 by decide, ite_false]
      exact ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact step
  have h0 : ¬ RSPRReachIn ρ 0 T U := by
    rintro ⟨f, rfl, hi, _⟩
    exact hnot hi
  let D : Set ℕ := {k | RSPRReachIn ρ k T U}
  have hmem : sInf D ∈ D := Nat.sInf_mem ⟨1, h1⟩
  have hle : sInf D ≤ 1 := Nat.sInf_le (show 1 ∈ D from h1)
  have hne0 : sInf D ≠ 0 := fun he => h0 (he ▸ hmem : 0 ∈ D)
  change sInf D = 1
  omega

private theorem restriction_mono {ρ : Y} {T U : UnrootedBinaryTree Y} {A B : Finset Y}
    (h : RootedRestrictionsAgree ρ T U B) (hAB : A ⊆ B) : RootedRestrictionsAgree ρ T U A :=
  fun a ha b hb c hc nd => h a (hAB ha) b (hAB hb) c (hAB hc) nd

private theorem moving_cluster {ρ : Y} {T : UnrootedBinaryTree Y} {A : Finset Y}
    (hρ : ρ ∉ A) (hA : A ∈ edgeSplits T) : A ∈ clusterSet T ρ := by
  rw [← splitSet_eq_edgeSplits T ρ] at hA
  rcases Finset.mem_union.mp hA with h | h
  · exact h
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    exact (hρ (Finset.mem_compl.mpr (notMem_of_mem_clusterSet T ρ hD))).elim

/-- Let `T` and `U` be rooted binary trees on the same finite taxon type with auxiliary root leaf
`ρ`. If one rSPR move takes `T` to `U` and `B` is a cluster of `T`, then either all rooted triples
inside `B` agree, or there is a representative `b ∈ B` such that all rooted triples on `Bᶜ ∪ {b}`
agree. Thus a single move cannot change both the interior of a common pendant subtree and the
result of contracting it to a representative, for every choice of representative.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, proof of Lemma 5.5 (common pendant
subtree reduction). The restriction dichotomy is derived here from the two-component cut. -/
theorem isRSPRStep_restriction_dichotomy {ρ : Y} {T U : UnrootedBinaryTree Y} {B : Finset Y}
    (h : IsRSPRStep ρ T U) (hB : B ∈ clusterSet T ρ) :
    RootedRestrictionsAgree ρ T U B ∨
      ∃ b ∈ B, RootedRestrictionsAgree ρ T U (insert b Bᶜ) := by
  obtain ⟨A, hr, hA, _, hout, hin⟩ := h
  have hc := (isBinaryHierarchy_clusterSet T ρ).2.2.2.1 A (moving_cluster hr hA) B hB
  by_cases hBA : B ⊆ A
  · exact Or.inl (restriction_mono hin (hBA.trans (Finset.subset_insert _ _)))
  rcases hc with hab | hab | hd
  · obtain ⟨b, hb, hbA⟩ := Set.not_subset.mp (show ¬ (B : Set Y) ⊆ A from hBA)
    refine Or.inr ⟨b, hb, restriction_mono hout ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_compl.mpr hbA
    · exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp hx (hab h))
  · exact (hBA hab).elim
  · exact Or.inl (restriction_mono hout fun _ hx =>
      Finset.mem_compl.mpr (fun ha => Finset.disjoint_left.mp hd ha hx))

private theorem step_of_iso_target {ρ : Y} {T S U : UnrootedBinaryTree Y} (hs : IsRSPRStep ρ T S)
    (hi : S.Iso U) : IsRSPRStep ρ T U := by
  obtain ⟨A, hr, ht, hS, outside, inside⟩ := hs
  have hcl := clusterSet_eq_of_iso hi ρ
  have hsp : edgeSplits S = edgeSplits U := by
    rw [← splitSet_eq_edgeSplits S ρ, ← splitSet_eq_edgeSplits U ρ]
    simp only [splitSet, hcl]
  have transfer {L : Finset Y} (hL : RootedRestrictionsAgree ρ T S L) :
      RootedRestrictionsAgree ρ T U L := by
    intro a ha b hb c hc hd
    rw [hL a ha b hb c hc hd, rootedTriplet_iff, rootedTriplet_iff]
    simp only [rootedClusterFamily, hcl]
  exact ⟨A, hr, ht, hsp ▸ hS, transfer outside, transfer inside⟩

/-- Let `T` and `U` be rooted binary trees on the same finite label set with auxiliary root leaf
`ρ`, and `B` a cluster of `T`. Suppose their rooted triples differ on `B`, and for every `b ∈ B`
their rooted triples also differ on `Bᶜ ∪ {b}`. Then **every sequence** of rSPR moves taking `T`
to a tree isomorphic to `U` has length at least two.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Lemma 5.5, exclusion of nonpartner edges;
the two-restriction obstruction is derived here. -/
theorem two_le_reachIn_of_restrictions_differ {ρ : Y} {T U : UnrootedBinaryTree Y}
    {B : Finset Y} (hB : B ∈ clusterSet T ρ) (hin : ¬ RootedRestrictionsAgree ρ T U B)
    (hout : ∀ b ∈ B, ¬ RootedRestrictionsAgree ρ T U (insert b Bᶜ)) {k : ℕ}
    (h : RSPRReachIn ρ k T U) : 2 ≤ k := by
  by_contra! hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · obtain ⟨f, rfl, hi, _⟩ := h
    have he := clusterSet_eq_of_iso hi ρ
    apply hin
    intro a _ b _ c _ _
    rw [rootedTriplet_iff, rootedTriplet_iff]
    change TripletIn (rootedClusterFamily ρ (f (Fin.last 0))) a b c ↔ _
    simp only [rootedClusterFamily, he]
  · obtain ⟨f, rfl, hi, hm⟩ := h
    have hstep : IsRSPRStep ρ (f 0) (f (Fin.last 1)) := hm 0
    exact (isRSPRStep_restriction_dichotomy (step_of_iso_target hstep hi) hB).elim hin
      (fun ⟨b, hb, he⟩ => hout b hb he)

/-- For two rooted binary trees on a finite taxon type with auxiliary root leaf `ρ`, suppose a
sequence of rSPR moves joins the trees. If rooted triples disagree within a cluster `B` of the
first tree and also on `Bᶜ ∪ {b}` for every `b ∈ B`, their rSPR distance is at least two.
Reachability supplies a witness for the minimum in the natural-valued distance definition.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, proof of Lemma 5.5; derived here. -/
theorem two_le_rsprDist_of_restrictions_differ {ρ : Y} {T U : UnrootedBinaryTree Y}
    {B : Finset Y} (hB : B ∈ clusterSet T ρ) (hin : ¬ RootedRestrictionsAgree ρ T U B)
    (hout : ∀ b ∈ B, ¬ RootedRestrictionsAgree ρ T U (insert b Bᶜ))
    (hreach : ∃ k, RSPRReachIn ρ k T U) : 2 ≤ rsprDist ρ T U :=
  two_le_reachIn_of_restrictions_differ hB hin hout
    (Nat.sInf_mem (show ({k | RSPRReachIn ρ k T U} : Set ℕ).Nonempty from hreach))

/-- Two finite rooted binary trees with an auxiliary root leaf `ρ` have rSPR distance zero if
all the clusters seen from `ρ` are the same. Equality here is up to label-preserving isomorphism,
not equality of the chosen vertex types.

Sources: Bordewich and Semple (2005), §2 (rooted distance); Semple and Steel (2003), §3.1
(a labelled rooted tree is determined by its hierarchy). -/
theorem rsprDist_zero_of_rootedClusterFamily_eq {ρ : Y} {T U : UnrootedBinaryTree Y}
    (h : rootedClusterFamily ρ T = rootedClusterFamily ρ U) : rsprDist ρ T U = 0 := by
  have mem (S : UnrootedBinaryTree Y) (C : Finset Y) :
      (C : Set Y) ∈ rootedClusterFamily ρ S ↔ C ∈ clusterSet S ρ := by
    refine ⟨?_, fun hm => ⟨C, hm, rfl⟩⟩
    rintro ⟨D, hD, he⟩
    exact Finset.coe_injective he ▸ hD
  have eq : clusterSet T ρ = clusterSet U ρ := by
    ext C
    rw [← mem T, ← mem U, h]
  have hzero : RSPRReachIn ρ 0 T U :=
    ⟨fun _ => T, rfl, iso_of_clusterSet_eq ρ eq, fun i => Fin.elim0 i⟩
  exact Nat.le_zero.mp (Nat.sInf_le (show 0 ∈ {k | RSPRReachIn ρ k T U} from hzero))

end RootedDistance

section AugmentedTrees

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

/-- Relabel every ordinary taxon `x` by `some x` and reserve `none` for the artificial root leaf.
For a family `H` the resulting ordinary clusters are exactly the images of its members; none of
these contains the artificial label.

Sources: Bordewich and Semple (2005), §2, root augmentation; Döcker, Linz and Semple,
arXiv:2211.06549, §2. -/
def rootAugmentedClusters {X : Type*} (H : Set (Set X)) : Set (Set (Option X)) :=
  Set.image Option.some '' H

private theorem prune_augmented {X : Type*} (H : Set (Set X)) (A : Set X) :
    prunedClusters (rootAugmentedClusters H) (Option.some '' A) =
      rootAugmentedClusters (prunedClusters H A) := by
  ext D
  constructor
  · rintro ⟨hne, _, ⟨C, hC, rfl⟩, rfl⟩
    rw [← Set.image_sdiff (Option.some_injective X)] at hne ⊢
    exact ⟨_, ⟨Set.image_nonempty.mp hne, C, hC, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hne, C, hC, rfl⟩, rfl⟩
    exact ⟨hne.image _, _, ⟨C, hC, rfl⟩, (Set.image_sdiff (Option.some_injective X) _ _).symm⟩

private theorem adj_augmented {X : Type*} {P : Set (Set (Set X))} {H K : P}
    (h : (clusterSPRGraph P).Adj H K) : (clusterSPRGraph Set.univ).Adj
      ⟨rootAugmentedClusters H.1, trivial⟩ ⟨rootAugmentedClusters K.1, trivial⟩ := by
  obtain ⟨hne, A, hAH, hAK, sub, prune⟩ := h
  have liftSub {J L : Set (Set X)} (hs : ∀ D ⊆ A, D ∈ J → D ∈ L) {W : Set (Option X)}
      (hW : W ⊆ Option.some '' A) : W ∈ rootAugmentedClusters J → W ∈ rootAugmentedClusters L := by
    rintro ⟨D, hD, rfl⟩
    exact ⟨D, hs D ((Set.image_subset_image_iff (Option.some_injective X)).mp hW) hD, rfl⟩
  refine ⟨fun he => hne (Subtype.ext ((Option.some_injective X).image_injective.image_injective
    (congrArg Subtype.val he))), _, ⟨A, hAH, rfl⟩, ⟨A, hAK, rfl⟩,
    fun _ hW => ⟨liftSub (fun D hd => (sub D hd).mp) hW,
      liftSub (fun D hd => (sub D hd).mpr) hW⟩, ?_⟩
  rw [prune_augmented, prune_augmented, prune]

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem augmented_hierarchy {H : Finset (Finset X)} (h : IsBinaryHierarchy Finset.univ H) :
    IsBinaryHierarchy (Finset.univ.erase (none : Option X))
      (H.image (Finset.map Function.Embedding.some)) := by
  classical
  let f : X ↪ Option X := Function.Embedding.some
  have full : Finset.univ.map f = Finset.univ.erase none := by
    ext j; cases j <;> simp [f, Finset.mem_map]
  rw [← full]
  refine ⟨Finset.mem_image.mpr ⟨_, h.1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨C₀, h₀, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨(h.2.1 C₀ h₀).1.map, Finset.map_subset_map.mpr (Finset.subset_univ C₀)⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨{y}, h.2.2.1 y (Finset.mem_univ _), by simp [f]⟩
  · intro C hc D hd
    obtain ⟨C₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨D₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
    rcases h.2.2.2.1 C₀ hc₀ D₀ hd₀ with a | a | a
    · exact .inl (Finset.map_subset_map.mpr a)
    · exact .inr (.inl (Finset.map_subset_map.mpr a))
    · exact .inr (.inr ((Finset.disjoint_map f).mpr a))
  · intro C hC hc
    obtain ⟨C₀, h₀, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨D, hD, E, hE, hd, he⟩ := h.2.2.2.2 C₀ h₀ (by simpa using hc)
    exact ⟨_, Finset.mem_image_of_mem _ hD, _, Finset.mem_image_of_mem _ hE,
      (Finset.disjoint_map f).mpr hd, by rw [← Finset.map_union, he]⟩

open Classical in
/-- Every binary hierarchy `H` on a finite taxon type is represented by a rooted binary tree
with auxiliary leaf `none`: seen from that leaf the tree has exactly the clusters of `H`, with
ordinary labels embedded by `some`.

Sources: C. Semple and M. Steel, *Phylogenetics* (2003), §3.1 (hierarchies and rooted trees);
Bordewich and Semple (2005), §2 (root augmentation). -/
theorem exists_rootAugmentedTree (H : Set (Set X))
    (hH : IsBinaryHierarchy Finset.univ (Finset.univ.filter fun C : Finset X => (C : Set X) ∈ H)) :
    ∃ T : UnrootedBinaryTree (Option X), rootedClusterFamily none T = rootAugmentedClusters H := by
  classical
  obtain ⟨T, hT⟩ := exists_clusterSet_eq none _ (augmented_hierarchy hH)
  refine ⟨T, Set.ext fun D => ?_⟩
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [hT] at hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨B, (Finset.mem_filter.mp hB).2, (Finset.coe_map Function.Embedding.some B).symm⟩
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.toFinset.map Function.Embedding.some, hT ▸ Finset.mem_image_of_mem _ ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hB⟩
    · simp [Finset.coe_map]

/-- If two distinct vertices of a cluster graph are adjacent, then any augmented rooted trees on
a finite taxon type representing them have ordinary rSPR distance one. Intermediate trees are
not constrained to the display set in the definition of distance.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 and proof of Theorem 6.8; Bordewich and
Semple (2005), §2. -/
theorem rsprDist_eq_one_of_adj_augmented {P : Set (Set (Set X))} {H K : P}
    {T U : UnrootedBinaryTree (Option X)}
    (hT : rootedClusterFamily none T = rootAugmentedClusters H.1)
    (hU : rootedClusterFamily none U = rootAugmentedClusters K.1)
    (h : (clusterSPRGraph P).Adj H K) :
    rsprDist none T U = 1 := by
  have h' : (clusterSPRGraph Set.univ).Adj ⟨rootedClusterFamily none T, trivial⟩
      ⟨rootedClusterFamily none U, trivial⟩ := by simpa only [hT, hU] using adj_augmented h
  exact rsprDist_eq_one_of_clusterSPRGraph_adj h'

private theorem step_of_adj_augmented {P : Set (Set (Set X))} {H K : P}
    {T U : UnrootedBinaryTree (Option X)}
    (hT : rootedClusterFamily none T = rootAugmentedClusters H.1)
    (hU : rootedClusterFamily none U = rootAugmentedClusters K.1)
    (h : (clusterSPRGraph P).Adj H K) :
    IsRSPRStep none T U := by
  have hd := rsprDist_eq_one_of_adj_augmented hT hU h
  let D : Set ℕ := {k | RSPRReachIn none k T U}
  change sInf D = 1 at hd
  have hD : D.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at hd
    simp at hd
  have h1 : RSPRReachIn none 1 T U := hd ▸ Nat.sInf_mem hD
  obtain ⟨f, rfl, hi, move⟩ := h1
  exact step_of_iso_target (move 0) hi

/-- A walk of length `k` in a graph of cluster families gives a sequence of `k` genuine rSPR
operations on augmented rooted tree representatives, provided each chosen representative has
exactly the original family's clusters, with ordinary labels mapped by `some`.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 (rSPR graph and distance). -/
theorem reachIn_of_clusterWalk {P : Set (Set (Set X))} (T : P → UnrootedBinaryTree (Option X))
    (hT : ∀ H, rootedClusterFamily none (T H) = rootAugmentedClusters H.1) {H K : P}
    (p : (clusterSPRGraph P).Walk H K) : RSPRReachIn none p.length (T H) (T K) := by
  refine ⟨fun i => T (p.getVert i.val), by simp, ?_, ?_⟩
  · simp only [Fin.val_last, SimpleGraph.Walk.getVert_length]
    exact ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩
  · intro j
    exact step_of_adj_augmented (hT _) (hT _) (p.adj_getVert_succ j.isLt)

private theorem rooted_family_laminar (T : UnrootedBinaryTree (Option X)) :
    ∀ C ∈ rootedClusterFamily none T, ∀ D ∈ rootedClusterFamily none T,
      C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  rintro _ ⟨C, hc, rfl⟩ _ ⟨D, hd, rfl⟩
  rcases (isBinaryHierarchy_clusterSet T none).2.2.2.1 C hc D hd with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.disjoint_coe.mpr h))

private theorem crossing_not_agree {H K : Set (Set X)} {T U : UnrootedBinaryTree (Option X)}
    (hT : rootedClusterFamily none T = rootAugmentedClusters H)
    (hU : rootedClusterFamily none U = rootAugmentedClusters K) {D : Set X} {L : Finset (Option X)}
    (inL : ∀ x ∈ D, some x ∈ L) (hc : CrossingClustersOn H K D) :
    ¬ RootedRestrictionsAgree none T U L := by
  obtain ⟨A, hA, B, hB, x, dx, y, dy, z, dz, ax, bx, ay, by', az, bz⟩ := hc
  have ins {x : X} {A : Set X} : some x ∈ some '' A ↔ x ∈ A := by simp
  have hAB : some '' A ∈ rootedClusterFamily none T := hT ▸ ⟨A, hA, rfl⟩
  have hBB : some '' B ∈ rootedClusterFamily none U := hU ▸ ⟨B, hB, rfl⟩
  have hxy : x ≠ y := fun h => ay (h ▸ ax)
  have hxz : x ≠ z := fun h => bx (h ▸ bz)
  have hzy : z ≠ y := fun h => ay (h ▸ az)
  intro agree
  have nd : [some x, some z, some y, (none : Option X)].Nodup := by simp [hxz, hxy, hzy]
  have hq := (agree _ (inL x dx) _ (inL z dz) _ (inL y dy) nd).mp
    ((rootedTriplet_iff ..).mpr ⟨_, hAB, ins.mpr ax, ins.mpr az, fun h => ay (ins.mp h)⟩)
  obtain ⟨W, hW, wx, wz, wy⟩ := (rootedTriplet_iff ..).mp hq
  exact laminar_no_cross (rooted_family_laminar U) hW hBB
    wx (fun h => bx (ins.mp h)) wy (ins.mpr by') wz (ins.mpr bz)

/-- For a set `P` of rooted-tree cluster families on a finite taxon type, choose one augmented
rooted tree for each vertex whose ordinary clusters are exactly those of that vertex. Let `H,K`
be connected by a walk in the cluster graph. If they have conflicting triples within a cluster `B`
of `H` and also on `(X ∖ B) ∪ {b}` for every `b ∈ B`, then the **ambient** rSPR distance between
the augmented trees is at least two, even allowing intermediate trees not in `P`.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §5, proof of Lemma 5.5; the restriction
obstruction is applied to the ordinary rooted distance of Bordewich and Semple (2005), §2. -/
theorem two_le_augmented_rsprDist_of_crossings {P : Set (Set (Set X))}
    (T : P → UnrootedBinaryTree (Option X))
    (hT : ∀ H, rootedClusterFamily none (T H) = rootAugmentedClusters H.1) {H K : P}
    (walk : (clusterSPRGraph P).Walk H K) {B : Set X} (hB : B ∈ H.1)
    (hin : CrossingClustersOn H.1 K.1 B)
    (hout : ∀ b ∈ B, CrossingClustersOn H.1 K.1 (insert b Bᶜ)) :
    2 ≤ rsprDist none (T H) (T K) := by
  have hC : some '' B ∈ rootedClusterFamily none (T H) := (hT H) ▸ ⟨B, hB, rfl⟩
  obtain ⟨A, hA, eA⟩ := hC
  have mem (x : X) : some x ∈ A ↔ x ∈ B := by
    change some x ∈ (A : Set (Option X)) ↔ _
    rw [eA]; simp
  apply two_le_rsprDist_of_restrictions_differ hA
    (crossing_not_agree (hT H) (hT K) (fun x hx => (mem x).mpr hx) hin) _
    ⟨_, reachIn_of_clusterWalk T hT walk⟩
  intro b hb
  have hm : b ∈ some '' B := eA ▸ (show b ∈ (A : Set (Option X)) from hb)
  obtain ⟨x, hx, rfl⟩ := hm
  apply crossing_not_agree (hT H) (hT K) _ (hout x hx)
  rintro y (rfl | hy)
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_compl.mpr (fun h => hy ((mem _).mp h)))

end AugmentedTrees

end Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork

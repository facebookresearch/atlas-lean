/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Data.Finset.LaminarSeparator
public import MathlibExt.Data.Finset.SymmDiffMedian

/-!
# Majority-rule (+) supertrees

A tree, possibly unresolved, is represented by its compatible nontrivial edge splits.
An anchor taxon only chooses which side to store; there is no biological root. Input anchors
may differ, and an input need not contain the anchor used for the supertree. Both orientations
are tested when displaying a partial split. The strict consensus ranges over optimal selections
of plenary refinements, not just the majority of the original profile.
-/

@[expose] public section

namespace Phylogenetics.MajorityRulePlus

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

variable {X ι : Type} [Fintype X] [DecidableEq X]

/-- A split description of an unrooted, possibly unresolved tree on `U`: its anchor belongs to
`U`; each stored side is a subset of `U` away from the anchor, has at least two taxa on each side,
and every two stored splits are compatible. Trivial splits are implicit.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, “Basic definitions and notation”; Semple and Steel, *Phylogenetics*, Thm. 3.1.4. -/
def IsTreeOn (U : Finset X) (a : X) (F : Finset (Finset X)) : Prop :=
  a ∈ U ∧ (∀ C ∈ F, C ⊆ U ∧ a ∉ C ∧ 2 ≤ C.card ∧ 2 ≤ (U \ C).card) ∧
    ∀ C ∈ F, ∀ D ∈ F, Compatible C D

/-- An input tree records its own finite leaf set, an anchor for choosing split sides, and the
compatible nontrivial splits of a tree on precisely those leaves.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, “Basic definitions and notation”. -/
structure InputTree (X : Type) [Fintype X] [DecidableEq X] where
  /-- The leaf labels of this input.
Sources: Dong et al. (2010), Preliminaries, leaf set. -/
  leaves : Finset X
  /-- A reference leaf used only to orient this tree's splits.
Sources: Semple and Steel, *Phylogenetics*, §3.5 (hierarchies). -/
  anchor : X
  /-- The sides of the nontrivial splits not containing the reference leaf.
Sources: Dong et al. (2010), Preliminaries, nontrivial full splits. -/
  splits : Finset (Finset X)
  /-- The anchor, side sizes, leaf containment, and pairwise compatibility are valid.
Sources: Dong et al. (2010), Preliminaries; Semple and Steel, *Phylogenetics*, Thm. 3.1.4. -/
  valid : IsTreeOn leaves anchor splits

/-- A finite indexed profile of input trees. Its plenary taxon type `X` is exactly the union
of the input leaf sets: every taxon occurs in at least one input.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, definition of a profile. -/
structure Profile (ι X : Type) [Fintype X] [DecidableEq X] where
  /-- The input tree at each index, allowing repeated trees.
Sources: Dong et al. (2010), Preliminaries, profile. -/
  tree : ι → InputTree X
  /-- Each plenary taxon occurs in at least one input tree.
Sources: Dong et al. (2010), Preliminaries, leaf set of a profile. -/
  covers : ∀ x, ∃ i, x ∈ (tree i).leaves

/-- The unordered split with sides `A,B` is displayed by an edge of the tree with leaf set `U`
and stored sides `F` if the two sides lie on opposite sides of that edge. For a partial split,
neither containment need be equality. The inputs of interest are nontrivial splits.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, definition of display. -/
def Displays (U : Finset X) (F : Finset (Finset X)) (A B : Finset X) : Prop :=
  ∃ C ∈ F, (A ⊆ C ∧ B ⊆ U \ C) ∨ (B ⊆ C ∧ A ⊆ U \ C)

/-- A plenary split system on `X`, oriented away from `a`, represents input tree `t` iff it is a
valid tree and extends every nontrivial split of `t` in either orientation. It may refine input
polytomies as well as add missing taxa.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, “Majority-rule (+) supertrees”, span of an input tree. -/
def Represents (a : X) (F : Finset (Finset X)) (t : InputTree X) : Prop :=
  IsTreeOn univ a F ∧ ∀ C ∈ t.splits, Displays univ F C (t.leaves \ C)

private theorem represents_exists (a : X) (t : InputTree X) : ∃ F, Represents a F t := by
  classical
  let norm (C : Finset X) := if a ∈ C then Cᶜ else C
  refine ⟨t.splits.image norm, ⟨mem_univ _, ?_, ?_⟩, ?_⟩
  · intro C hC
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
    obtain ⟨_, _, h₁, h₂⟩ := t.valid.2.1 _ hD
    have sub : t.leaves \ D ⊆ Dᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
    have h₃ := h₂.trans (card_le_card sub)
    by_cases ha : a ∈ D <;> simp [norm, ha, ← compl_eq_univ_sdiff, h₁, h₃]
  · intro C hC D hD
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hC
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hD
    have h := t.valid.2.2 _ hE _ hG
    by_cases hc : a ∈ E <;> by_cases hd : a ∈ G <;>
      simpa [norm, hc, hd, compatible_compl_left, compatible_compl_right] using h
  · intro C hC
    refine ⟨norm C, mem_image_of_mem _ hC, ?_⟩
    by_cases ha : a ∈ C
    · right
      simp [norm, ha]
    · left
      simp [norm, ha, ← compl_eq_univ_sdiff]

omit [Fintype X] in
private theorem displays_mono {A B C D : Finset X} {U : Finset X} {F : Finset (Finset X)}
    (h : Displays U F C D) (hA : A ⊆ C) (hB : B ⊆ D) : Displays U F A B := by
  obtain ⟨E, hE, h | h⟩ := h
  · exact ⟨E, hE, Or.inl ⟨hA.trans h.1, hB.trans h.2⟩⟩
  · exact ⟨E, hE, Or.inr ⟨hB.trans h.1, hA.trans h.2⟩⟩

omit [Fintype X] in
private theorem displays_swap {A B U : Finset X} {F : Finset (Finset X)} :
    Displays U F A B ↔ Displays U F B A := by simp only [Displays, or_comm]

private theorem represents_displays {a : X} {F : Finset (Finset X)} {t : InputTree X}
    (h : Represents a F t) {A B : Finset X} (hd : Displays t.leaves t.splits A B) :
    Displays univ F A B := by
  obtain ⟨C, hC, hd | hd⟩ := hd
  · exact displays_mono (h.2 _ hC) hd.1 hd.2
  · exact displays_swap.mp (displays_mono (h.2 _ hC) hd.1 hd.2)

private theorem mem_of_displays_full {a : X} {F : Finset (Finset X)} (h : IsTreeOn univ a F)
    {A : Finset X} (ha : a ∉ A) (hd : Displays univ F A Aᶜ) : A ∈ F := by
  obtain ⟨C, hC, h | h⟩ := hd
  · have hs : Aᶜ ⊆ Cᶜ := h.2
    rwa [le_antisymm h.1 (Finset.compl_subset_compl.mp hs)]
  · exact False.elim ((‹IsTreeOn univ a F›.2.1 _ hC).2.1 (h.1 (mem_compl.mpr ha)))

variable [Fintype ι]

private theorem joint_voter {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Fintype.card ι < 2 * (univ.filter p).card)
    (hq : Fintype.card ι < 2 * (univ.filter q).card) : ∃ i, p i ∧ q i := by
  classical
  let A := univ.filter p
  let B := univ.filter q
  have hc := card_union_add_card_inter A B
  have hb := card_le_univ (A ∪ B)
  change Fintype.card ι < 2 * A.card at hp
  change Fintype.card ι < 2 * B.card at hq
  obtain ⟨i, hi⟩ : (A ∩ B).Nonempty := card_pos.mp (by omega)
  exact ⟨i, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2⟩

private theorem majority_vote {R : ι → Finset (Finset X)} {C : Finset X} :
    C ∈ strictMajority R ↔ Fintype.card ι < 2 * (univ.filter fun i => C ∈ R i).card := by
  simp [strictMajority]

/-- For a finite family of valid plenary split systems on `X` sharing reference leaf `a`, the
strict-majority splits are themselves exactly a valid, possibly unresolved, tree on `X`.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, majority-rule consensus; Margush and McMorris, *Consensus n-trees* (1981). -/
theorem majority_isTreeOn {a : X} {R : ι → Finset (Finset X)}
    (hR : ∀ i, IsTreeOn univ a (R i)) : IsTreeOn univ a (strictMajority R) := by
  refine ⟨mem_univ _, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, hi, _⟩ := joint_voter (majority_vote.mp hC) (majority_vote.mp hC)
    exact (hR i).2.1 _ hi
  · intro C hC D hD
    obtain ⟨i, hi, hj⟩ := joint_voter (majority_vote.mp hC) (majority_vote.mp hD)
    exact (hR i).2.2 _ hi _ hj

/-- For a finite family of plenary trees oriented at `a`, the majority-rule consensus is the
strict consensus of the Robinson–Foulds medians: a split is present iff every valid tree
minimizing total distance over valid trees contains it. Unresolved competitors are allowed.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, final paragraph of “Basic definitions and notation”. -/
theorem majority_eq_strictConsensus_medians {a : X} {R : ι → Finset (Finset X)}
    (hR : ∀ i, IsTreeOn univ a (R i)) (C : Finset X) : C ∈ strictMajority R ↔
      ∀ F, IsTreeOn univ a F → (∀ G, IsTreeOn univ a G → symmDiffScore R F ≤ symmDiffScore R G) →
        C ∈ F := by
  constructor
  · intro hC F _ hmin
    have h := hmin _ (majority_isTreeOn hR)
    have hm := (symmDiffScore_minimal_iff R F).mp (fun T => h.trans (strictMajority_minimizes R T))
    exact hm.1 hC
  · exact fun h => h _ (majority_isTreeOn hR) fun T _ => strictMajority_minimizes R T

/-- An optimal representative selection for a finite input profile consists of one plenary tree
oriented at `a` displaying each input; its median RF score is no greater than that of *every*
other selection. The score is evaluated at the ordinary majority tree of the selection.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, “Majority-rule (+) supertrees”. -/
def Optimal (a : X) (P : Profile ι X) (R : ι → Finset (Finset X)) : Prop :=
  (∀ i, Represents a (R i) (P.tree i)) ∧ ∀ S, (∀ i, Represents a (S i) (P.tree i)) →
    symmDiffScore R (strictMajority R) ≤ symmDiffScore S (strictMajority S)

/-- Every finite profile on the plenary taxon type admits an optimal representative selection
for any reference leaf `a`; no common tree displaying all inputs is required.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, optimal representative selections; existence derived here. -/
theorem exists_optimal (a : X) (P : Profile ι X) : ∃ R, Optimal a P R := by
  classical
  choose S hS using fun i => represents_exists a (P.tree i)
  let good (n : ℕ) := ∃ R, (∀ i, Represents a (R i) (P.tree i)) ∧
    symmDiffScore R (strictMajority R) = n
  have ex : ∃ n, good n := ⟨_, S, hS, rfl⟩
  obtain ⟨R, hR, he⟩ := Nat.find_spec ex
  refine ⟨R, hR, fun T hT => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨T, hT, rfl⟩

/-- The majority-rule (+) supertree of a finite profile on its union of leaf labels consists of
exactly the nontrivial splits in the majority tree of every optimal representative selection,
with the side away from `a` used to count each split once.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, “Majority-rule (+) supertrees”. -/
noncomputable def majorityPlus (a : X) (P : Profile ι X) : Finset (Finset X) := by
  classical
  exact univ.filter fun C => ∀ R, Optimal a P R → C ∈ strictMajority R

private theorem mem_plus {a : X} {P : Profile ι X} {C : Finset X} :
    C ∈ majorityPlus a P ↔ ∀ R, Optimal a P R → C ∈ strictMajority R := by
  classical
  simp [majorityPlus]

/-- The strict consensus of all optimal candidates is a valid plenary tree for every finite
input profile and reference leaf `a`. In particular its nontrivial splits are pairwise compatible.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, majority-rule (+) supertree; validity derived here. -/
theorem majorityPlus_isTreeOn (a : X) (P : Profile ι X) : IsTreeOn univ a (majorityPlus a P) := by
  obtain ⟨R, hR⟩ := exists_optimal a P
  have h := majority_isTreeOn fun i => (hR.1 i).1
  have sub : majorityPlus a P ⊆ strictMajority R := fun _ hx => mem_plus.mp hx R hR
  exact ⟨mem_univ _, fun _ hx => h.2.1 _ (sub hx), fun _ hx _ hy => h.2.2 _ (sub hx) _ (sub hy)⟩

/-- If more than half the input trees display the plenary split `A | Aᶜ`, with the reference
leaf `a` outside `A`, then the majority-rule (+) supertree displays this split.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, property (CW1). -/
theorem majority_plenary_mem {P : Profile ι X} {a : X} {A : Finset X} (ha : a ∉ A)
    [DecidablePred fun i => Displays (P.tree i).leaves (P.tree i).splits A Aᶜ]
    (h : Fintype.card ι < 2 * (univ.filter fun i =>
      Displays (P.tree i).leaves (P.tree i).splits A Aᶜ).card) : A ∈ majorityPlus a P := by
  apply mem_plus.mpr
  intro R hR
  apply majority_vote.mpr
  apply lt_of_lt_of_le h (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, mem_of_displays_full (hR.1 i).1 ha
    (represents_displays (hR.1 i) (mem_filter.mp hi).2)⟩

/-- Each split of the majority-rule (+) supertree of a finite profile is compatible with more
than half the inputs: each counted input has a plenary refinement that contains the split.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, property (CW3). -/
theorem compatible_majority_of_mem {P : Profile ι X} {a : X} {A : Finset X}
    [DecidablePred fun i => ∃ F, Represents a F (P.tree i) ∧ A ∈ F] (h : A ∈ majorityPlus a P) :
    Fintype.card ι < 2 * (univ.filter fun i => ∃ F, Represents a F (P.tree i) ∧ A ∈ F).card := by
  obtain ⟨R, hR⟩ := exists_optimal a P
  have hv := majority_vote.mp (mem_plus.mp h R hR)
  apply lt_of_lt_of_le hv (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, R i, hR.1 i, (mem_filter.mp hi).2⟩

/-- For any finite family of plenary trees, no competitor weakly improves every RF distance
from the strict-majority median while strictly improving the distance to at least one tree.
This Pareto property in fact holds for an arbitrary indexed family of split sets.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, median characterization; the Pareto consequence is derived here. -/
theorem majority_pareto (R : ι → Finset (Finset X)) (S : Finset (Finset X))
    (h : ∀ i, (S ∆ R i).card ≤ (strictMajority R ∆ R i).card) :
    ∀ i, (S ∆ R i).card = (strictMajority R ∆ R i).card := by
  have he := le_antisymm (Finset.sum_le_sum (fun i _ => h i) (s := univ))
    (strictMajority_minimizes R S)
  exact fun i => (sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (mem_univ i)

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount in
/-- For a finite family of unrooted binary trees with common reference taxon `a`, the existing
majority-split consensus has total distance no greater than the summed Robinson–Foulds distance
to any binary competitor `T`. The common trivial clusters cancel in each distance.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, equation (1) and median trees. -/
theorem majoritySplits_le_sum_rfDist (a : X) (R : ι → UnrootedBinaryTree X)
    (T : UnrootedBinaryTree X) :
    symmDiffScore (fun i => clusterSet (R i) a) (majoritySplits R a) ≤ ∑ i, rfDist a T (R i) :=
  strictMajority_minimizes (fun i => clusterSet (R i) a) (clusterSet T a)

/-- An input profile admits a common plenary tree displaying every input iff some optimal
representative selection has median score zero. No input is required to be binary or plenary.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
proof of Theorem 2 (zero score for compatible quartets), generalized here to arbitrary inputs. -/
theorem compatible_iff_zero_score (P : Profile ι X) (a : X) :
    (∃ T, ∀ i, Represents a T (P.tree i)) ↔
      ∃ R, Optimal a P R ∧ symmDiffScore R (strictMajority R) = 0 := by
  constructor
  · rintro ⟨T, hT⟩
    let R : ι → Finset (Finset X) := fun _ => T
    have hz : symmDiffScore R (strictMajority R) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (strictMajority_minimizes R T).trans (by simp [symmDiffScore, R])
    exact ⟨R, ⟨hT, fun _ _ => hz ▸ Nat.zero_le _⟩, hz⟩
  · rintro ⟨R, hR, hz⟩
    refine ⟨strictMajority R, fun i => ?_⟩
    have h := single_le_sum (s := univ) (f := fun j => (strictMajority R ∆ R j).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have eq : strictMajority R = R i := symmDiff_eq_empty.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.trans hz.le)))
    exact eq ▸ hR.1 i

/-- Every nontrivial split retained by the majority-rule (+) supertree of a finite profile
extends at least one nontrivial full split of an input tree, in one of its two orientations.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, property (CW4). -/
theorem extends_input_of_mem {P : Profile ι X} {a : X} {A : Finset X} (h : A ∈ majorityPlus a P) :
    ∃ i, ∃ C ∈ (P.tree i).splits, Displays univ {A} C ((P.tree i).leaves \ C) := by
  classical
  by_contra hn
  obtain ⟨R, hR⟩ := exists_optimal a P
  let S (i : ι) := (R i).erase A
  have hs (i : ι) : Represents a (S i) (P.tree i) := by
    obtain ⟨ht, hd⟩ := hR.1 i
    refine ⟨⟨ht.1, fun _ hx => ht.2.1 _ (mem_of_mem_erase hx),
      fun _ hx _ hy => ht.2.2 _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)⟩, ?_⟩
    intro C hC
    obtain ⟨D, hD, he⟩ := hd C hC
    refine ⟨D, mem_erase.mpr ⟨?_, hD⟩, he⟩
    rintro rfl
    exact hn ⟨i, C, hC, D, mem_singleton_self _, he⟩
  let M := strictMajority R
  have hle : symmDiffScore S (M.erase A) ≤ symmDiffScore R M := by
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro C hC
    rcases mem_symmDiff.mp hC with hC | hC
    · exact mem_symmDiff.mpr (Or.inl ⟨mem_of_mem_erase hC.1,
        fun hc => hC.2 (mem_erase.mpr ⟨(mem_erase.mp hC.1).1, hc⟩)⟩)
    · exact mem_symmDiff.mpr (Or.inr ⟨mem_of_mem_erase hC.1,
        fun hc => hC.2 (mem_erase.mpr ⟨(mem_erase.mp hC.1).1, hc⟩)⟩)
  have ho : Optimal a P S := ⟨hs, fun T hT =>
    (strictMajority_minimizes S _).trans (hle.trans (hR.2 T hT))⟩
  have hv := majority_vote.mp (mem_plus.mp h S ho)
  simp [S] at hv

private def orient (b : X) (C : Finset X) := if b ∈ C then Cᶜ else C

private theorem outside (b : X) (C : Finset X) : b ∉ orient b C := by
  by_cases h : b ∈ C <;> simp [orient, h]

private theorem oriented {b : X} {C E : Finset X} : Compatible (orient b C) E ↔ Compatible C E := by
  by_cases h : b ∈ C <;> simp [orient, h, compatible_compl_left]

/-- If a nontrivial partial split `A | B` (disjoint sides of size at least two) is displayed by
more than half the input trees, the majority-rule (+) supertree is compatible with it: one can
add a single plenary split extending it without deleting any output split. The same conclusion
holds when `A | B` is plenary.
Sources: Dong, Fernández-Baca and McMorris, *Constructing majority-rule supertrees* (2010),
Preliminaries, property (CW2). -/
theorem compatible_majority_partial {P : Profile ι X} (a : X) {A B : Finset X}
    (hAB : Disjoint A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    [DecidablePred fun i => Displays (P.tree i).leaves (P.tree i).splits A B]
    (hv : Fintype.card ι < 2 * (univ.filter fun i =>
      Displays (P.tree i).leaves (P.tree i).splits A B).card) :
    ∃ D, IsTreeOn univ a (insert D (majorityPlus a P)) ∧ Displays univ {D} A B := by
  classical
  obtain ⟨b, hb⟩ : B.Nonempty := card_pos.mp (by omega)
  let F := (majorityPlus a P).image (orient b)
  have ht := majorityPlus_isTreeOn a P
  have out {C : Finset X} (hc : C ∈ F) : b ∉ C := by
    obtain ⟨E, _, rfl⟩ := mem_image.mp hc
    exact outside b E
  have lam : ∀ C ∈ F, ∀ E ∈ F, C ⊆ E ∨ E ⊆ C ∨ Disjoint C E := by
    intro C hc E he
    apply (compatible_iff_nested_or_disjoint (out hc) (out he)).mp
    obtain ⟨C', hc', rfl⟩ := mem_image.mp hc
    obtain ⟨E', he', rfl⟩ := mem_image.mp he
    exact oriented.mpr (oriented.mpr (ht.2.2 _ hc' _ he').symm).symm
  have sep : ∀ C ∈ F, ¬ Disjoint C A → ¬ A ⊆ C → Disjoint C B := by
    intro C hc hm hn
    have hbc := out hc
    obtain ⟨C', hc', rfl⟩ := mem_image.mp hc
    obtain ⟨R, hR⟩ := exists_optimal a P
    obtain ⟨i, hi, hj⟩ := joint_voter (majority_vote.mp (mem_plus.mp hc' R hR)) hv
    obtain ⟨E, he, hd⟩ := represents_displays (hR.1 i) hj
    have comp := (oriented (b := b)).mpr ((hR.1 i).1.2.2 _ hi _ he)
    have witness : ∃ G : Finset X, Compatible (orient b C') G ∧ A ⊆ G ∧ B ⊆ Gᶜ := by
      rcases hd with h | h
      · exact ⟨E, comp, h.1, h.2⟩
      · exact ⟨Eᶜ, compatible_compl_right.mpr comp, h.2, (compl_compl E).symm ▸ h.1⟩
    obtain ⟨G, hg, ha, hbg⟩ := witness
    rcases hg with h | h | h | h
    · exact (hm (h.mono_right ha)).elim
    · exact h.mono_right hbg
    · exact (hn (ha.trans (disjoint_compl_left_iff.mp h))).elim
    · exact (hbc ((disjoint_compl_left_iff.mp h) (hbg hb))).elim
  obtain ⟨D, had, hdB, hdlam⟩ := exists_laminar_separator hAB lam sep
  have hbd : B ⊆ Dᶜ := fun _ hx => mem_compl.mpr fun hy => disjoint_left.mp hdB hy hx
  have db : b ∉ D := fun h => disjoint_left.mp hdB h hb
  have dc := hA.trans (card_le_card had)
  have dcc := hB.trans (card_le_card hbd)
  have pair {C : Finset X} (hc : C ∈ majorityPlus a P) : Compatible (orient a D) C := by
    apply oriented.mpr
    have hc' := mem_image_of_mem (orient b) hc
    have h := (compatible_iff_nested_or_disjoint (outside b C) db).mpr (hdlam _ hc')
    exact (oriented.mp h).symm
  refine ⟨orient a D, ⟨ht.1, ?_, ?_⟩, orient a D, mem_singleton_self _, ?_⟩
  · intro C hc
    rcases mem_insert.mp hc with rfl | hc
    · by_cases ha : a ∈ D <;> simp [orient, ha, ← compl_eq_univ_sdiff, dc, dcc]
    · exact ht.2.1 _ hc
  · intro C hc E he
    rcases mem_insert.mp hc with rfl | hc <;> rcases mem_insert.mp he with rfl | he
    · exact (compatible_iff_nested_or_disjoint (outside a D) (outside a D)).mpr (Or.inl le_rfl)
    · exact pair he
    · exact (pair hc).symm
    · exact ht.2.2 _ hc _ he
  · by_cases ha : a ∈ D
    · exact Or.inr (by simpa [orient, ha, ← compl_eq_univ_sdiff] using And.intro hbd had)
    · exact Or.inl (by simpa [orient, ha, ← compl_eq_univ_sdiff] using And.intro had hbd)

end Phylogenetics.MajorityRulePlus

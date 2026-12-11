/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import MathlibExt.LinearAlgebra.Matrix.PartialIncidence
public import Mathlib.Basic.NNReal.Basic

/-!
# Restricting trees with pendant lengths and their BHV extension spaces

Splits are oriented away from label zero only for storage. The inclusion of retained leaves need
not preserve zero. Zero weights are allowed on closed orthants. A pruned split has no output
coordinate, while the lengths of distinct edges inducing the same surviving split are added.
-/

@[expose] public section

namespace Phylogenetics.BHV

open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped NNReal
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

/-- On `n + 1` labeled leaves, an unoriented edge split is stored as its nonempty side not
containing label zero; this includes pendant splits and excludes empty-sided partitions.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§2.1–2.2; orientation convention as in
Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §3.2. -/
abbrev EdgeSplit (n : ℕ) := {C : Finset (Fin (n + 1)) // 0 ∉ C ∧ C.Nonempty}

/-- A tree on `n + 1` labels is a nonnegative length on every split, including pendant splits,
whose positive splits are pairwise compatible. With no positive split this is the cone point.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§2.1–2.2. -/
abbrev WeightedTree (n : ℕ) := {w : EdgeSplit n → ℝ≥0 //
  ∀ a b, 0 < w a → 0 < w b → Compatible a.val b.val}

/-- Forget the pendant lengths of a nonnegatively weighted tree on `n + 1` leaves: retain its
length on each thick split, and put zero on all other sides, in the interior-edge BHV model.

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.2, the first factor of the tree-space product. -/
noncomputable def interiorTree {n : ℕ} (x : WeightedTree n) : TreeSpace n := by
  classical
  let side (C : Finset (Fin (n + 1))) (h : IsThick n C) : EdgeSplit n :=
    ⟨C, h.1, Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.2.1)⟩
  let w (C : Finset (Fin (n + 1))) := if h : IsThick n C then (x.val (side C h) : ℝ) else 0
  have thick {C} (hc : 0 < w C) : IsThick n C := by
    by_contra h
    simp [w, h] at hc
  refine ⟨w, ?_, fun _ h => thick h, ?_⟩
  · intro C
    dsimp [w]
    split <;> positivity
  · intro C D hC hD
    exact x.property (side C (thick hC)) (side D (thick hD))
      (by simpa [w, thick hC] using hC) (by simpa [w, thick hD] using hD)

private def inverseSide {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (C : Finset (Fin (n + 1))) :=
  Finset.univ.filter fun a => f a ∈ C

/-- Pull back a side `C` of a split along an inclusion of labeled leaf sets, taking its
complement if necessary so the resulting side avoids the distinguished retained label zero.
The side can be empty even if `C` is nonempty.

Sources: Grindstaff and Owen, arXiv:1807.04235, paragraph following Definition 2.4. -/
def orientedSide {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (C : Finset (Fin (n + 1))) :=
  let A := Finset.univ.filter fun a => f a ∈ C
  if f 0 ∈ C then Aᶜ else A

/-- Restrict both sides of a split to the image of an inclusion of `m + 1` labels into `n + 1`
labels. Return the side not containing the small tree's zero, or no split if either side is empty.

Sources: Grindstaff and Owen, arXiv:1807.04235, Definition 2.4 and the paragraph following it. -/
def splitProjection {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (q : EdgeSplit n) :
    Option (EdgeSplit m) := if h : (orientedSide f q.val).Nonempty then
  some ⟨_, by by_cases h0 : f 0 ∈ q.val <;> simp [orientedSide, h0], h⟩ else none

private theorem side_of_projection {m n : ℕ} {f : Fin (m + 1) ↪ Fin (n + 1)}
    {q : EdgeSplit n} {p : EdgeSplit m} (h : splitProjection f q = some p) :
    orientedSide f q.val = p.val := by
  unfold splitProjection at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · contradiction

private theorem compatible_orientedSide {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    {C D : Finset (Fin (n + 1))} (h : Compatible C D) :
    Compatible (orientedSide f C) (orientedSide f D) := by
  have core : Compatible (inverseSide f C) (inverseSide f D) := by
    unfold Compatible at h ⊢
    simp only [Finset.disjoint_left, inverseSide, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl] at h ⊢
    rcases h with h | h | h | h
    · exact Or.inl fun {_} ha => h ha
    · exact Or.inr (Or.inl fun {_} ha => h ha)
    · exact Or.inr (Or.inr (Or.inl fun {_} ha => h ha))
    · exact Or.inr (Or.inr (Or.inr fun {_} ha => h ha))
  change Compatible (if f 0 ∈ C then (inverseSide f C)ᶜ else inverseSide f C)
    (if f 0 ∈ D then (inverseSide f D)ᶜ else inverseSide f D)
  split <;> split <;> simpa only [compatible_compl_left, compatible_compl_right] using core

/-- If two compatible splits both survive restriction along an inclusion, their induced splits
are compatible on the retained labels, regardless of which sides contain the new label zero.

Sources: Grindstaff and Owen, arXiv:1807.04235, Definitions 2.2 and 2.4; derived here. -/
theorem compatible_of_projection {m n : ℕ} {f : Fin (m + 1) ↪ Fin (n + 1)}
    {a b : EdgeSplit n} {p r : EdgeSplit m} (h : Compatible a.val b.val)
    (ha : splitProjection f a = some p) (hb : splitProjection f b = some r) :
    Compatible p.val r.val := by
  rw [← side_of_projection ha, ← side_of_projection hb]
  exact compatible_orientedSide f h

/-- For any inclusion of leaf sets and nonnegatively weighted tree, the restricted length at a
surviving split is the sum of the lengths of the edges inducing that split. Deleted edges do not
contribute. The resulting positive splits are again pairwise compatible.

Sources: Grindstaff and Owen, arXiv:1807.04235, Definition 2.4 and §3.3.2, equation (1). -/
noncomputable def restrictTree {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (x : WeightedTree n) :
    WeightedTree m := by
  refine ⟨(Matrix.partialIncidence (splitProjection f) ℝ≥0).mulVec x.val, ?_⟩
  intro p r hp hr
  obtain ⟨a, ha, hw⟩ := (Matrix.partialIncidence_mulVec_pos_iff _ _ _).mp hp
  obtain ⟨b, hb, hv⟩ := (Matrix.partialIncidence_mulVec_pos_iff _ _ _).mp hr
  exact compatible_of_projection (x.property a b hw hv) ha hb

private def cutValue {X : Type*} [DecidableEq X] (C : Finset X) (a b : X) : ℝ≥0 :=
  if (a ∈ C ↔ b ∈ C) then 0 else 1

/-- The path distance of two labeled leaves of a nonnegatively weighted tree is the sum of the
edge lengths of the splits separating them (including pendant edges, and zero on the diagonal).

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.4, additive distance matrix. -/
noncomputable def leafDistance {n : ℕ} (x : WeightedTree n) (a b : Fin (n + 1)) : ℝ≥0 :=
  ∑ q : EdgeSplit n, (if (a ∈ q.val ↔ b ∈ q.val) then 0 else 1) * x.val q

/-- For any inclusion `f` of leaf sets and any nonnegatively weighted tree `x`, the additive
distance between any two retained labels is unchanged under restriction, even when labels have
zero pendant length. This is leaf-to-leaf path distance, not the BHV distance between trees.

Sources: Grindstaff and Owen, arXiv:1807.04235, Proposition 2.5. -/
theorem leafDistance_restrictTree {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (x : WeightedTree n)
    (a b : Fin (m + 1)) : leafDistance (restrictTree f x) a b = leafDistance x (f a) (f b) := by
  change ∑ p : EdgeSplit m, cutValue p.val a b *
    ((Matrix.partialIncidence (splitProjection f) ℝ≥0).mulVec x.val) p =
      ∑ q : EdgeSplit n, cutValue q.val (f a) (f b) * x.val q
  rw [Matrix.sum_mul_partialIncidence_mulVec]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have hside : cutValue (orientedSide f q.val) a b = cutValue q.val (f a) (f b) := by
    by_cases h : f 0 ∈ q.val <;> simp [cutValue, orientedSide, h, not_iff_not]
  rw [← hside]
  unfold splitProjection
  split
  · rfl
  · rename_i he
    simp [Finset.not_nonempty_iff_eq_empty.mp he, cutValue]

/-- In the closed split-coordinate orthant indexed by `O`, the extension piece for `T` consists
of trees zero outside `O` for which the lengths in each surviving projection class sum to the
corresponding length of `T`. The equations make sense for any set of columns `O`.

Sources: Grindstaff and Owen, arXiv:1807.04235, Definition 3.9, equation (1). -/
noncomputable def orthantPiece {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (O : Set (EdgeSplit n))
    (T : WeightedTree m) : Set (WeightedTree n) := by
  classical
  exact {x | (∀ q, q ∉ O → x.val q = 0) ∧ ∀ p,
    ∑ q ∈ Finset.univ.filter (fun q => q ∈ O ∧ splitProjection f q = some p), x.val q = T.val p}

/-- For any leaf inclusion `f`, target `T`, set of allowed splits `O` and tree `x`, the orthant
system holds exactly when `x` is zero outside `O` and its restriction equals `T`.

Sources: Grindstaff and Owen, arXiv:1807.04235, proof of Theorem 3.12, orthantwise equivalence. -/
theorem mem_orthantPiece_iff {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (O : Set (EdgeSplit n))
    (T : WeightedTree m) (x : WeightedTree n) :
    x ∈ orthantPiece f O T ↔ (∀ q, q ∉ O → x.val q = 0) ∧ restrictTree f x = T := by
  classical
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro hx
  rw [Subtype.ext_iff, funext_iff]
  apply forall_congr'
  intro p
  change (_ = _) ↔ ((Matrix.partialIncidence _ ℝ≥0).mulVec _ p = _)
  rw [Matrix.partialIncidence_mulVec_apply]
  apply Iff.of_eq
  apply congrArg (· = T.val p)
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ O
  · simp [hq]
  · simp [hq, hx q hq]

/-- For a leaf inclusion and a target tree, take the union of orthant solution sets over
pairwise compatible families whose surviving projections are exactly the positive target splits.
Families may index lower-dimensional faces; repeated projections contribute to the same row.

Sources: Grindstaff and Owen, arXiv:1807.04235, Lemma 3.7 and Definition 3.9; using all faces. -/
def extensionSpace {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (T : WeightedTree m) :
    Set (WeightedTree n) := {x | ∃ O : Set (EdgeSplit n),
  (∀ a ∈ O, ∀ b ∈ O, Compatible a.val b.val) ∧
  (∀ i, (∃ j ∈ O, splitProjection f j = some i) ↔ 0 < T.val i) ∧ x ∈ orthantPiece f O T}

/-- For any inclusion of finite nonempty labeled leaf sets and any target with nonnegative
split lengths and compatible positive support, the union of its orthant solution sets is
precisely the preimage of the singleton target under leaf restriction.

Sources: Grindstaff and Owen, arXiv:1807.04235, Theorem 3.12; all compatible faces are allowed. -/
theorem extensionSpace_eq_preimage {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (T : WeightedTree m) :
    extensionSpace f T = restrictTree f ⁻¹' {T} := by
  ext x
  change (∃ O, _ ∧ _ ∧ _) ↔ restrictTree f x = T
  constructor
  · rintro ⟨O, -, -, hx⟩
    exact ((mem_orthantPiece_iff f O T x).mp hx).2
  · rintro rfl
    refine ⟨{q | 0 < x.val q}, fun a ha b hb => x.property a b ha hb, ?_,
      (mem_orthantPiece_iff _ _ _ _).mpr ⟨fun q hq => ?_, rfl⟩⟩
    · intro i
      change (∃ j, 0 < x.val j ∧ splitProjection f j = some i) ↔ _
      simpa only [and_comm] using (Matrix.partialIncidence_mulVec_pos_iff
        (splitProjection f) x.val i).symm
    · exact le_antisymm (not_lt.mp hq) (bot_le : (0 : ℝ≥0) ≤ _)

/-- For any two split families `O` and `U` on the larger leaf set, a leaf inclusion `f` and
target tree `T`, the extension piece on their common face is the intersection of the pieces.

Sources: Grindstaff and Owen, arXiv:1807.04235, Proposition 3.10, common-face identity. -/
theorem orthantPiece_inter {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (T : WeightedTree m)
    (O U : Set (EdgeSplit n)) :
    orthantPiece f (O ∩ U) T = orthantPiece f O T ∩ orthantPiece f U T := by
  ext x
  simp only [Set.mem_inter_iff, mem_orthantPiece_iff]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨⟨fun q hq => h q (fun h' => hq h'.1), he⟩, ⟨fun q hq => h q (fun h' => hq h'.2), he⟩⟩
  · rintro ⟨⟨hO, he⟩, hU, -⟩
    refine ⟨fun q hq => ?_, he⟩
    by_cases h : q ∈ O
    · exact hU q (fun hu => hq ⟨h, hu⟩)
    · exact hO q h

end Phylogenetics.BHV

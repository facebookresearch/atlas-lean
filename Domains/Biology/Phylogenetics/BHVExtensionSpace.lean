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
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Restricting trees with pendant lengths and their BHV extension spaces

Splits are oriented away from label zero only for storage. The inclusion of retained leaves need
not preserve zero. Zero weights are allowed on closed orthants. A pruned split has no output
coordinate, while the lengths of distinct edges inducing the same surviving split are added.

Here `extensionSpace` uses all pairwise compatible split families with the prescribed surviving
image, including nonmaximal faces. Grindstaff and Owen instead index the connection space by
maximal orthants of binary grafting topologies (§§3.2–3.3). The fiber theorem below concerns the
all-compatible-faces formulation; it does not identify the two indexing families.
-/

@[expose] public section

namespace Phylogenetics.BHV

open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped NNReal
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

/-- On `n + 1` labeled leaves, an unoriented edge split is stored as its nonempty side not
containing label zero; this includes pendant splits and excludes empty-sided partitions.
With at least three leaves the pendant splits are distinct. On two leaves (`EdgeSplit 1`),
the two singleton sides describe the same unoriented bipartition and give just one coordinate;
on one leaf (`EdgeSplit 0`) there is no split.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§2.1–2.2; orientation convention as in
Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §3.2. -/
abbrev EdgeSplit (n : ℕ) := {C : Finset (Fin (n + 1)) // 0 ∉ C ∧ C.Nonempty}

/-- A tree on `n + 1` labels is a nonnegative length on every split, including pendant splits,
whose positive splits are pairwise compatible. With no positive split this is the cone point.
The interpretation as interior BHV coordinates times one independent pendant length per label
applies when the leaf count `n + 1` is at least three. For two leaves there is only one edge
length, not two independent pendant lengths.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§2.1–2.2. -/
abbrev WeightedTree (n : ℕ) := {w : EdgeSplit n → ℝ≥0 //
  ∀ a b, 0 < w a → 0 < w b → Compatible a.val b.val}

/-- Forget the pendant lengths of a nonnegatively weighted tree on `n + 1` leaves: retain its
length on each thick split, and put zero on all other sides, in the interior-edge BHV model.
For at least three leaves this forgets one independent pendant coordinate per label; with two
leaves it forgets the single split coordinate, and with one there is nothing to forget.

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.2 (interior factor for at least three leaves). -/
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

private def inverseSide {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (C : Finset (Fin (n + 1))) :=
  Finset.univ.filter fun a => f a ∈ C

/-- Pull back a side `C` of a split along a map of finite labeled leaf sets, taking its
complement if necessary so the resulting side avoids the distinguished retained label zero.
The side can be empty even if `C` is nonempty.

Sources: Grindstaff and Owen, arXiv:1807.04235, paragraph following Definition 2.4. -/
def orientedSide {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (C : Finset (Fin (n + 1))) :=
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

private theorem compatible_orientedSide {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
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
  change (_ = T.val p) ↔
    ((Matrix.partialIncidence (splitProjection f) ℝ≥0).mulVec x.val p = T.val p)
  rw [Matrix.partialIncidence_mulVec_apply]
  apply Iff.of_eq
  apply congrArg (· = T.val p)
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ O
  · simp [hq]
  · simp [hq, hx q hq]

/-- For a leaf inclusion and a target tree, `extensionSpace` is the all-compatible-faces union:
use the solution set on every pairwise compatible split family whose surviving projections
are exactly the positive target splits. This includes nonmaximal families; repeated projections
contribute to the same row. There is no requirement that a family be a maximal binary graft.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§3.2–3.3, Lemma 3.7 and Definition 3.9.
The source indexes by maximal binary grafting topologies; the all-faces formulation is used here. -/
def extensionSpace {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (T : WeightedTree m) :
    Set (WeightedTree n) := {x | ∃ O : Set (EdgeSplit n),
  (∀ a ∈ O, ∀ b ∈ O, Compatible a.val b.val) ∧
  (∀ i, (∃ j ∈ O, splitProjection f j = some i) ↔ 0 < T.val i) ∧ x ∈ orthantPiece f O T}

/-- For any inclusion of finite nonempty labeled leaf sets and any target with nonnegative
split lengths and compatible positive support, the all-compatible-faces union is precisely the
preimage of the singleton target. A preimage point's own positive support supplies its face in
the union; no extension to a maximal binary topology is required or proved here.

Sources: Grindstaff and Owen, arXiv:1807.04235, Theorem 3.12 states the fiber equality for their
maximal-binary-grafting construction; the equality for the all-faces definition is derived here. -/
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
      simpa only [restrictTree, and_comm] using (Matrix.partialIncidence_mulVec_pos_iff
        (splitProjection f) x.val i).symm
    · exact le_antisymm (not_lt.mp hq) (bot_le : (0 : ℝ≥0) ≤ _)

/-- For any two allowed split families `O` and `U` on the larger leaf set, a leaf inclusion `f`
and target tree `T`, the solution set supported on `O ∩ U` equals the intersection of the two
solution sets. When `O` and `U` are each pairwise compatible and thus index orthants, this is
the common-face identity. The set equality does not require compatibility.

Sources: Grindstaff and Owen, arXiv:1807.04235, Proposition 3.10 for adjacent orthants;
the arbitrary-family identity is derived here. -/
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

/-- In a closed orthant given by a pairwise compatible family `O`, the extension piece of a
target `T` is nonempty if and only if every positive split of `T` is induced by a split of `O`.
An extra allowed split is harmless in a closed orthant because it may have zero length.

Sources: Grindstaff and Owen, arXiv:1807.04235, Lemma 3.7 and equation (1); the arbitrary
closed-face formulation follows here by choosing one preimage per positive row. -/
theorem orthantPiece_nonempty_iff {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (T : WeightedTree m)
    (O : Set (EdgeSplit n)) (hO : ∀ a ∈ O, ∀ b ∈ O, Compatible a.val b.val) :
    (orthantPiece f O T).Nonempty ↔ ∀ i, 0 < T.val i → ∃ j ∈ O, splitProjection f j = some i := by
  rw [← Matrix.exists_partialIncidence_mulVec_eq (splitProjection f) O T.val]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hw, he⟩ := (mem_orthantPiece_iff f O T x).mp hx
    exact ⟨x.val, hw, congrArg Subtype.val he⟩
  · rintro ⟨v, hv, he⟩
    have hm {q} (hq : 0 < v q) : q ∈ O := by by_contra h; exact hq.ne' (hv q h)
    let x : WeightedTree n := ⟨v, fun a b ha hb => hO a (hm ha) b (hm hb)⟩
    exact ⟨x, (mem_orthantPiece_iff f O T x).mpr ⟨hv, Subtype.ext he⟩⟩

/-- Every nonnegatively weighted tree on a nonempty finite leaf set extends along every
inclusion into a larger finite label set: leaf restriction is surjective, including at faces
where pendant or internal lengths vanish.

Sources: Grindstaff and Owen, arXiv:1807.04235, Lemma 3.3 and Theorem 3.12; the boundary
case follows here by lifting the compatible positive splits along a retraction of labels. -/
theorem restrictTree_surjective {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) :
    Function.Surjective (restrictTree f) := by
  classical
  intro T
  let r := Function.invFun f
  have hr (a) : r (f a) = a := Function.leftInverse_invFun f.injective a
  have hside (s : EdgeSplit m) : orientedSide f (orientedSide r s.val) = s.val := by
    ext a
    by_cases hz : r 0 ∈ s.val <;> simp [orientedSide, hz, hr, s.property.1]
  let lift (s : EdgeSplit m) : EdgeSplit n := ⟨orientedSide r s.val,
    by by_cases hz : r 0 ∈ s.val <;> simp [orientedSide, hz], by
      by_cases hz : r 0 ∈ s.val
      · exact ⟨f 0, by simp [orientedSide, hz, hr, s.property.1]⟩
      · obtain ⟨a, ha⟩ := s.property.2
        exact ⟨f a, by simp [orientedSide, hz, hr, ha]⟩⟩
  have hp (s) : splitProjection f (lift s) = some s := by
    unfold splitProjection
    split
    · exact congrArg some (Subtype.ext (hside s))
    · rename_i hn
      exact (hn (by change (orientedSide f (orientedSide r s.val)).Nonempty; rw [hside];
                    exact s.property.2)).elim
  let O := lift '' {s | 0 < T.val s}
  have hO : ∀ a ∈ O, ∀ b ∈ O, Compatible a.val b.val := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact compatible_orientedSide r (T.property a b ha hb)
  obtain ⟨x, hx⟩ := (orthantPiece_nonempty_iff f T O hO).mpr fun s hs =>
    ⟨lift s, ⟨s, hs, rfl⟩, hp s⟩
  exact ⟨x, ((mem_orthantPiece_iff f O T x).mp hx).2⟩

/-- The split-weight vectors in each extension piece are convex: for a pairwise compatible
allowed family `O`, two trees in the cell, and nonnegative coefficients `a + b = 1`, another
tree in the cell has their coordinatewise weighted average. Deleted coordinates stay free.

Sources: Grindstaff and Owen, arXiv:1807.04235, proof of Proposition 3.10, affine orthant pieces. -/
theorem exists_orthantPiece_combination {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (O : Set (EdgeSplit n)) (T : WeightedTree m) (hO : ∀ q ∈ O, ∀ r ∈ O, Compatible q.val r.val)
    {x y : WeightedTree n} (hx : x ∈ orthantPiece f O T) (hy : y ∈ orthantPiece f O T)
    (a b : ℝ≥0) (hab : a + b = 1) :
    ∃ z ∈ orthantPiece f O T, z.val = a • x.val + b • y.val := by
  obtain ⟨hxo, hxt⟩ := (mem_orthantPiece_iff f O T x).mp hx
  obtain ⟨hyo, hyt⟩ := (mem_orthantPiece_iff f O T y).mp hy
  let v := a • x.val + b • y.val
  have hv (j) (hj : j ∉ O) : v j = 0 := by simp [v, hxo j hj, hyo j hj]
  have hm {j} (hj : 0 < v j) : j ∈ O := by by_contra h; exact hj.ne' (hv j h)
  let z : WeightedTree n := ⟨v, fun q r hq hr => hO q (hm hq) r (hm hr)⟩
  refine ⟨z, (mem_orthantPiece_iff f O T z).mpr ⟨hv, Subtype.ext ?_⟩, rfl⟩
  change (Matrix.partialIncidence (splitProjection f) ℝ≥0).mulVec (a • x.val + b • y.val) = T.val
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  change a • (restrictTree f x).val + b • (restrictTree f y).val = T.val
  rw [hxt, hyt, ← add_smul, hab, one_smul]

open scoped ENNReal

/-- Two trees on the same labels belong to a common closed orthant if all splits of positive
length in either tree are jointly compatible, pendant splits included.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§2.1–2.2. -/
def inCommonOrthant {n : ℕ} (x y : WeightedTree n) : Prop := ∀ a b,
  (0 < x.val a ∨ 0 < y.val a) → (0 < x.val b ∨ 0 < y.val b) → Compatible a.val b.val

/-- The BHV path distance, including pendant lengths, is the infimum over finite sequences
between two trees on the same labels whose successive points share orthants, of the sums
of the Euclidean lengths of their segments. We take the infimum in the extended nonnegative
reals so that the convention for an empty indexing set is infinity, not zero.

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.2; Billera, Holmes and Vogtmann, §4. -/
noncomputable def treeEDist {n : ℕ} (x y : WeightedTree n) : ℝ≥0∞ :=
  sInf {d | ∃ (k : ℕ) (p : ℕ → WeightedTree n), p 0 = x ∧ p k = y ∧
    (∀ i < k, inCommonOrthant (p i) (p (i + 1))) ∧
    d = ∑ i ∈ Finset.range k, edist (WithLp.toLp 2 (p i).val) (WithLp.toLp 2 (p (i + 1)).val)}

private theorem chord_le_treeEDist {n : ℕ} (x y : WeightedTree n) :
    edist (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) ≤ treeEDist x y := by
  apply le_sInf
  rintro _ ⟨k, p, rfl, rfl, -, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (edist_triangle _ (WithLp.toLp 2 (p k).val) _).trans (add_le_add ih le_rfl)

/-- For any two trees on the same labels whose positive split families are jointly compatible,
the BHV distance equals the length of their Euclidean chord, including all pendant coordinates.

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.2, orthant geometry; derived here. -/
theorem treeEDist_eq_chord {n : ℕ} {x y : WeightedTree n} (h : inCommonOrthant x y) :
    treeEDist x y = edist (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) := by
  refine le_antisymm (sInf_le ?_) (chord_le_treeEDist x y)
  let p (i : ℕ) := if i = 0 then x else y
  refine ⟨1, p, by simp [p], by simp [p], fun i hi => ?_, by simp [p]⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  simpa [p] using h

/-- Any pair of ambient trees on the same leaf set is at finite BHV distance: each can be
joined to the zero-length tree by a segment in a single orthant.

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.2, the orthants share their cone point. -/
theorem treeEDist_lt_top {n : ℕ} (x y : WeightedTree n) : treeEDist x y < ⊤ := by
  let z : WeightedTree n := ⟨0, fun _ _ h _ => (lt_irrefl _ h).elim⟩
  let p (i : ℕ) := if i = 0 then x else if i = 1 then z else y
  let d := ∑ i ∈ Finset.range 2, edist (WithLp.toLp 2 (p i).val) (WithLp.toLp 2 (p (i + 1)).val)
  have hd : treeEDist x y ≤ d := by
    apply sInf_le
    refine ⟨2, p, by simp [p], by simp [p], ?_, rfl⟩
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simpa [p, inCommonOrthant, z] using x.property
    · simpa [p, inCommonOrthant, z] using y.property
  exact hd.trans_lt (ENNReal.sum_lt_top.mpr fun _ _ => edist_lt_top _ _)

/-- For a leaf inclusion, target tree and pairwise compatible allowed splits, two points `x,y`
in the same extension piece are joined by a constant-speed BHV geodesic within it: at times
`s,t ∈ [0,1]` the distance is `|s-t|` times the distance from `x` to `y`. This is local to a
single closed orthant; it makes no convexity assertion about the union of all pieces.

Sources: Grindstaff and Owen, arXiv:1807.04235, §2.2 and proof of Proposition 3.10; the
parametrized geodesic statement is derived here. -/
theorem exists_geodesic_in_orthantPiece {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (O : Set (EdgeSplit n)) (T : WeightedTree m) (hO : ∀ q ∈ O, ∀ r ∈ O, Compatible q.val r.val)
    {x y : WeightedTree n} (hx : x ∈ orthantPiece f O T) (hy : y ∈ orthantPiece f O T) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → WeightedTree n,
      γ ⟨0, by simp⟩ = x ∧ γ ⟨1, by simp⟩ = y ∧ (∀ t, γ t ∈ orthantPiece f O T) ∧
      ∀ s t, (treeEDist (γ s) (γ t)).toReal = dist s.val t.val * (treeEDist x y).toReal := by
  classical
  let a (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := ⟨1 - t.val, sub_nonneg.mpr t.property.2⟩
  let b (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := ⟨t.val, t.property.1⟩
  have hab (t) : a t + b t = 1 := NNReal.eq (sub_add_cancel 1 t.val)
  choose γ hmem hvec using fun t => exists_orthantPiece_combination f O T hO hx hy (a t) (b t)
    (hab t)
  let V (z : WeightedTree n) : PiLp 2 (fun _ : EdgeSplit n => ℝ) :=
    WithLp.toLp 2 fun q => (z.val q : ℝ)
  have hline (t) : V (γ t) = AffineMap.lineMap (V x) (V y) t.val := by
    rw [AffineMap.lineMap_apply_module]
    apply PiLp.ext
    intro q
    change ((γ t).val q : ℝ) = (1 - t.val) * (x.val q : ℝ) + t.val * (y.val q : ℝ)
    rw [hvec t]
    rfl
  have inj : Function.Injective V := fun z w h => Subtype.ext (funext fun q => NNReal.eq
    (congrArg (fun v : PiLp 2 (fun _ : EdgeSplit n => ℝ) => v q) h))
  have inO {z : WeightedTree n} (hz : z ∈ orthantPiece f O T) {q} (hq : 0 < z.val q) : q ∈ O := by
    by_contra hn
    exact hq.ne' (((mem_orthantPiece_iff f O T z).mp hz).1 q hn)
  have chord {z w : WeightedTree n} (hz : z ∈ orthantPiece f O T) (hw : w ∈ orthantPiece f O T) :
      (treeEDist z w).toReal = dist (V z) (V w) := by
    have hzw : inCommonOrthant z w := fun q r hq hr =>
      hO q (hq.elim (inO hz) (inO hw)) r (hr.elim (inO hz) (inO hw))
    rw [treeEDist_eq_chord hzw, ← dist_edist]
    simp only [V, PiLp.dist_eq_sum (p := 2) (by norm_num)]
    rfl
  refine ⟨γ, inj ?_, inj ?_, hmem, fun s t => ?_⟩
  · rw [hline]; exact AffineMap.lineMap_apply_zero _ _
  · rw [hline]; exact AffineMap.lineMap_apply_one _ _
  · rw [chord (hmem s) (hmem t), chord hx hy, hline, hline, dist_lineMap_lineMap]

private abbrev Weights (n : ℕ) := EdgeSplit n → ℝ≥0

private def admissible (n : ℕ) : Set (Weights n) :=
  {w | ∀ a b, 0 < w a → 0 < w b → Compatible a.val b.val}

private theorem isClosed_admissible (n : ℕ) : IsClosed (admissible n) := by
  classical
  have he : admissible n = ⋂ a : EdgeSplit n, ⋂ b : EdgeSplit n, ⋂ (_ : ¬ Compatible a.val b.val),
      ({w : Weights n | w a = 0} ∪ {w : Weights n | w b = 0}) := by
    ext w
    simp only [admissible, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
    constructor
    · intro hw a b hn
      by_contra! h
      exact hn (hw a b (pos_iff_ne_zero.mpr h.1) (pos_iff_ne_zero.mpr h.2))
    · intro hw a b ha hb
      by_contra h
      exact (hw a b h).elim ha.ne' hb.ne'
  rw [he]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    (isClosed_eq (continuous_apply a) continuous_const).union
      (isClosed_eq (continuous_apply b) continuous_const)

private def boundedFiber {n m : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) (T : WeightedTree m)
    (B : ℝ≥0) : Set (Weights n) := (Set.Icc 0 (fun _ => B) ∩ admissible n) ∩
      {w | (Matrix.partialIncidence (splitProjection f) ℝ≥0).mulVec w = T.val}

private theorem compact_boundedFiber {n m : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (T : WeightedTree m) (B : ℝ≥0) : IsCompact (boundedFiber f T B) := by
  apply (isCompact_Icc.inter_right (isClosed_admissible n)).inter_right
  apply isClosed_eq _ continuous_const
  apply continuous_pi
  intro i
  simp only [Matrix.partialIncidence_mulVec_apply]
  fun_prop

private theorem cap_mem_boundedFiber {n m : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (T : WeightedTree m) {B : ℝ≥0} (bound : ∀ i, T.val i ≤ B) {x : WeightedTree n}
    (hx : restrictTree f x = T) : (fun j => min (x.val j) B) ∈ boundedFiber f T B := by
  classical
  refine ⟨⟨⟨bot_le, fun j => min_le_right _ _⟩, fun a b ha hb =>
    x.property a b (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))⟩, ?_⟩
  funext i
  have hs := congrFun (congrArg Subtype.val hx) i
  change ((Matrix.partialIncidence (splitProjection f) ℝ≥0).mulVec x.val) i = T.val i at hs
  rw [Matrix.partialIncidence_mulVec_apply] at hs ⊢
  rw [← hs]
  apply Finset.sum_congr rfl
  intro j hj
  apply min_eq_left
  calc x.val j ≤ _ := Finset.single_le_sum (fun _ _ => bot_le) hj
       _ = T.val i := hs
       _ ≤ B := bound i

private theorem edist_cap_le {n : ℕ} (B : ℝ≥0) (x y : WeightedTree n) :
    edist (fun j => min (x.val j) B) (fun j => min (y.val j) B) ≤ treeEDist x y := by
  apply (edist_pi_le_iff.mpr ?_).trans (chord_le_treeEDist x y)
  intro j
  have hl := (LipschitzWith.id.min_const (B : ℝ)) (x.val j : ℝ) (y.val j : ℝ)
  calc edist (min (x.val j) B) (min (y.val j) B) ≤ edist (x.val j) (y.val j) := by
         change edist ((min (x.val j) B : ℝ≥0) : ℝ) ((min (y.val j) B : ℝ≥0) : ℝ) ≤
           edist (x.val j : ℝ) (y.val j : ℝ)
         simpa only [NNReal.coe_min, id_eq, ENNReal.coe_one, one_mul] using hl
       _ ≤ _ := PiLp.edist_apply_le (WithLp.toLp 2 x.val) (WithLp.toLp 2 y.val) j

/-- For two targets on possibly different subsets of a common leaf set, their extension-space
separation is the infimum of the ambient BHV distances between all pairs of extensions.
The infimum is taken in the extended nonnegative reals.

Sources: Grindstaff and Owen, arXiv:1807.04235, §3.4, Remark 3.16 and Lemma 3.17. -/
noncomputable def extensionEDist {n m k : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (g : Fin (k + 1) ↪ Fin (n + 1)) (T : WeightedTree m) (U : WeightedTree k) : ℝ≥0∞ :=
  ⨅ x : extensionSpace f T, ⨅ y : extensionSpace g U, treeEDist x.val y.val

/-- The infimal BHV separation between two extension spaces on a common finite ambient leaf
set is finite, even if the targets are incompatible and the extension spaces unbounded.

Sources: Grindstaff and Owen, arXiv:1807.04235, §§2.2 and 3.4; derived here. -/
theorem extensionEDist_lt_top {n m k : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (g : Fin (k + 1) ↪ Fin (n + 1)) (T : WeightedTree m) (U : WeightedTree k) :
    extensionEDist f g T U < ⊤ := by
  obtain ⟨x, hx⟩ := restrictTree_surjective f T
  obtain ⟨y, hy⟩ := restrictTree_surjective g U
  have hx' : x ∈ extensionSpace f T := by rwa [extensionSpace_eq_preimage]
  have hy' : y ∈ extensionSpace g U := by rwa [extensionSpace_eq_preimage]
  exact (iInf_le_of_le (⟨x, hx'⟩ : extensionSpace f T)
    (iInf_le_of_le (⟨y, hy'⟩ : extensionSpace g U) le_rfl)).trans_lt (treeEDist_lt_top x y)

/-- For two leaf inclusions into the same ambient label set and any two nonnegatively weighted
target trees, their extension spaces have zero BHV separation if and only if a single ambient
tree restricts to both targets. No boundedness of the original extension spaces is assumed.

Sources: Grindstaff and Owen, arXiv:1807.04235, Lemma 3.17 and Theorem 3.12; compact
truncation argument derived here. -/
theorem extensionEDist_eq_zero_iff {n m k : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (g : Fin (k + 1) ↪ Fin (n + 1)) (T : WeightedTree m) (U : WeightedTree k) :
    extensionEDist f g T U = 0 ↔ ∃ x, restrictTree f x = T ∧ restrictTree g x = U := by
  classical
  constructor
  · intro hz
    by_contra hn
    let B := (∑ i, T.val i) + ∑ j, U.val j
    have hT (i) : T.val i ≤ B := (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right bot_le)
    have hU (j) : U.val j ≤ B := (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left bot_le)
    have hd : Disjoint (boundedFiber f T B) (boundedFiber g U B) := by
      apply Set.disjoint_left.mpr
      intro w hw hv
      exact hn ⟨⟨w, hw.1.2⟩, Subtype.ext hw.2, Subtype.ext hv.2⟩
    obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist (compact_boundedFiber f T B)
      (compact_boundedFiber g U B).isClosed hd
    have hlow : (r : ℝ≥0∞) ≤ extensionEDist f g T U := by
      apply le_iInf
      intro x
      apply le_iInf
      intro y
      have eqOfMem {l : ℕ} (e : Fin (l + 1) ↪ Fin (n + 1)) (V : WeightedTree l)
          (z : WeightedTree n) (hz' : z ∈ extensionSpace e V) : restrictTree e z = V := by
        rwa [extensionSpace_eq_preimage] at hz'
      have hx := eqOfMem f T x.val x.property
      have hy := eqOfMem g U y.val y.property
      exact (hsep _ (cap_mem_boundedFiber f T hT hx) _ (cap_mem_boundedFiber g U hU hy)).le.trans
        (edist_cap_le B x.val y.val)
    exact (not_lt_of_ge (hz ▸ hlow)) (ENNReal.coe_pos.mpr hr)
  · rintro ⟨x, hx, hy⟩
    have hx' : x ∈ extensionSpace f T := by rwa [extensionSpace_eq_preimage]
    have hy' : x ∈ extensionSpace g U := by rwa [extensionSpace_eq_preimage]
    apply le_antisymm _ bot_le
    refine (iInf_le_of_le (⟨x, hx'⟩ : extensionSpace f T)
      (iInf_le_of_le (⟨x, hy'⟩ : extensionSpace g U) ?_))
    have hxx : inCommonOrthant x x := fun a b ha hb =>
      x.property a b (ha.elim id id) (hb.elim id id)
    simp [treeEDist_eq_chord hxx]

/-- Under the identity inclusion on any nonempty finite label set, every split survives with
its original orientation.

Sources: Grindstaff and Owen, arXiv:1807.04235, Definition 2.4; derived here. -/
@[simp] theorem splitProjection_refl {n : ℕ} (q : EdgeSplit n) :
    splitProjection (Function.Embedding.refl _) q = some q := by
  have hs : orientedSide (Function.Embedding.refl _) q.val = q.val := by
    ext a
    simp [orientedSide, q.property.1]
  unfold splitProjection
  split
  · exact congrArg some (Subtype.ext hs)
  · rename_i hn
    exact (hn (by rw [hs]; exact q.property.2)).elim

/-- Restricting a nonnegatively weighted tree to all its labels with the identity inclusion
preserves every edge length and hence the tree itself.

Sources: Grindstaff and Owen, arXiv:1807.04235, Definition 2.4 and Remark 3.16. -/
@[simp] theorem restrictTree_refl {n : ℕ} (x : WeightedTree n) :
    restrictTree (Function.Embedding.refl _) x = x := by
  apply Subtype.ext
  funext p
  simp [restrictTree, Matrix.partialIncidence_mulVec_apply, Finset.sum_filter]

/-- If two distinct trees on the full label set restrict to the same tree on a smaller set,
their singleton extension spaces have strictly greater separation than the sum of the two
separations through the common restriction's extension space: the triangle inequality fails.

Sources: Grindstaff and Owen, arXiv:1807.04235, Remark 3.16. -/
theorem extensionEDist_triangle_failure {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    {T : WeightedTree m} {x y : WeightedTree n} (hx : restrictTree f x = T)
    (hy : restrictTree f y = T) (hne : x ≠ y) :
    extensionEDist (Function.Embedding.refl _) f x T + extensionEDist f (Function.Embedding.refl _)
      T y < extensionEDist (Function.Embedding.refl _) (Function.Embedding.refl _) x y := by
  rw [(extensionEDist_eq_zero_iff _ _ _ _).mpr ⟨x, restrictTree_refl x, hx⟩,
    (extensionEDist_eq_zero_iff _ _ _ _).mpr ⟨y, hy, restrictTree_refl y⟩, zero_add]
  simpa [pos_iff_ne_zero, extensionEDist_eq_zero_iff] using hne

end Phylogenetics.BHV

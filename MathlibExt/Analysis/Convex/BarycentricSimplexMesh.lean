/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import MathlibExt.AlgebraicTopology.LinearSimplexFaceChain
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Mesh of permutation-indexed barycentric cells

Each ordering of the parent vertices gives one child. Its vertices are the centroids of the
successive nonempty prefixes. We treat the cells as closed geometric simplices and iterate
this construction; no orientation or chain coefficients are involved.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Lemma 5.4.5 and proof, pp. 109–111. For a geometric $n$-simplex of diameter $D$ the
proof bounds the mesh after $m$ subdivisions by $(n/(n+1))^mD$. The permutation-indexed
closed-cell cover and diameter estimate in a real normed space are proved here; the full
face-intersection property is not asserted.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.BarycentricSimplexMesh

open Set Affine

section AffineConstruction

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private abbrev Idx (n : ℕ) := Fin (n + 1)

private noncomputable def prefixCenter (v : Idx n → E) (j : Idx n) : E :=
  (Finset.Iic j).centroid ℝ v

private theorem prefix_eq (v : Idx n → E) (j : Idx n) :
    prefixCenter v j = (j.val + 1 : ℝ)⁻¹ • ∑ i ∈ Finset.Iic j, v i := by
  rw [prefixCenter, Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    ((Finset.Iic j).sum_centroidWeights_eq_one_of_nonempty ℝ Finset.nonempty_Iic)]
  simp [Finset.centroidWeights_apply, Fin.card_Iic, Finset.smul_sum]

-- Consecutive differences of ordered barycentric coordinates, with a zero after the last.
private def dropAt (w : Idx n → ℝ) (j : Idx n) : ℝ :=
  w j - if h : j.val + 1 < n + 1 then w ⟨j.val + 1, h⟩ else 0

private def coeff (w : Idx n → ℝ) (j : Idx n) : ℝ := (j.val + 1 : ℝ) * dropAt w j

private theorem tail_drop (w : Idx n → ℝ) (i : Idx n) :
    ∑ j ∈ Finset.Ici i, dropAt w j = w i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [show Finset.Ici (Fin.last n) = {Fin.last n} from Finset.Ici_top]
    simp [dropAt]
  | cast i ih =>
    have hset : Finset.Ici i.castSucc = insert i.castSucc (Finset.Ici i.succ) := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
        Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), ih]
    simp [dropAt, Nat.succ_lt_succ i.isLt, Fin.succ]

private theorem change_weights (w : Idx n → ℝ) (v : Idx n → E) :
    ∑ j, coeff w j • prefixCenter v j = ∑ i, w i • v i := by
  calc
    _ = ∑ j, ∑ i ∈ Finset.Iic j, dropAt w j • v i := by
      apply Finset.sum_congr rfl; intro j _
      rw [prefix_eq, coeff, smul_smul, mul_right_comm, mul_inv_cancel₀ (by positivity),
        one_mul, Finset.smul_sum]
    _ = ∑ i, ∑ j ∈ Finset.Ici i, dropAt w j • v i := Finset.sum_comm' (by simp)
    _ = _ := by simp_rw [← Finset.sum_smul, tail_drop]

private theorem sum_coeff (w : Idx n → ℝ) : ∑ j, coeff w j = ∑ i, w i := by
  have hc (j : Idx n) : prefixCenter (fun _ : Idx n => (1 : ℝ)) j = 1 := by
    rw [prefix_eq]
    simp [Fin.card_Iic, smul_eq_mul, inv_mul_cancel₀ (show (j.val + 1 : ℝ) ≠ 0 by positivity)]
  simpa only [hc, smul_eq_mul, mul_one] using change_weights w (fun _ => (1 : ℝ))

/-- **Prefix centroids preserve affine independence.** If the ordered vertices $v_0,\ldots,v_n$
are affinely independent, so are the means of the first $1,\ldots,n+1$ of them.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Exercise 5.c(1), p. 110, asks the reader to verify affine independence of the prefix
barycenters in a geometric subdivision. The independence proof for an affinely independent
family in a real vector space is supplied here. -/
theorem affineIndependent_prefix_centroids {v : Fin (n + 1) → E} (hv : AffineIndependent ℝ v) :
    AffineIndependent ℝ (fun j => (Finset.Iic j).centroid ℝ v) := by
  change AffineIndependent ℝ (prefixCenter v)
  have hspan : affineSpan ℝ (range v) ≤ affineSpan ℝ (range (prefixCenter v)) := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    let w : Idx n → ℝ := Pi.single i 1
    have hw : ∑ j, coeff w j = 1 := by simp [sum_coeff, w]
    have hmem := affineCombination_mem_affineSpan hw (prefixCenter v)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, change_weights] at hmem
    simpa [w, Pi.single_apply] using hmem
  have hdir := AffineSubspace.direction_le hspan
  rw [direction_affineSpan, direction_affineSpan] at hdir
  apply (affineIndependent_iff_le_finrank_vectorSpan ℝ _ (Fintype.card_fin _)).mpr
  exact ((affineIndependent_iff_le_finrank_vectorSpan ℝ _ (Fintype.card_fin _)).mp hv).trans
    (Submodule.finrank_mono hdir)

/-- **One permutation determines a barycentric child simplex.** For a permutation $p$ of the
vertex indices of $S$, child vertex $j$ is the centroid of the face on indices
$p(0),\ldots,p(j)$. The child has the same dimension as its parent.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, construction for Lemma 5.4.5, p. 109, indexes Euclidean child cells by permutations.
Exercise 5.c, p. 110, asks for the independence and convex-hull verifications. The child
simplex with its independence witness in a real vector space is constructed here. -/
noncomputable def child (S : Simplex ℝ E n) (p : Equiv.Perm (Fin (n + 1))) : Simplex ℝ E n where
  points j := (Finset.Iic j).centroid ℝ (S.points ∘ p)
  independent := affineIndependent_prefix_centroids ((affineIndependent_equiv p).mpr S.independent)

private theorem child_subset (S : Simplex ℝ E n) (p : Equiv.Perm (Idx n)) :
    (child S p).closedInterior ⊆ S.closedInterior := by
  rw [← Simplex.convexHull_eq_closedInterior, ← Simplex.convexHull_eq_closedInterior]
  apply convexHull_min _ (convex_convexHull ..)
  rintro _ ⟨j, rfl⟩
  change (Finset.Iic j).centroid ℝ (S.points ∘ p) ∈ _
  rw [Finset.centroid_eq_centerMass _ Finset.nonempty_Iic]
  apply Finset.centerMass_mem_convexHull
  · intro i hi
    simp only [Finset.centroidWeights_apply, Fin.card_Iic, Nat.cast_add, Nat.cast_one, inv_nonneg]
    positivity
  · rw [Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.nonempty_Iic]; norm_num
  · exact fun i _ => mem_range_self (p i)

private theorem exists_child_of_mem (S : Simplex ℝ E n) {x : E} (hx : x ∈ S.closedInterior) :
    ∃ p, x ∈ (child S p).closedInterior := by
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (S.closedInterior_subset_affineSpan hx)
  have hw0 := (S.affineCombination_mem_closedInterior_iff hw).mp hx
  let p := Tuple.sort (fun i => -w i)
  let a := w ∘ p
  have ha : Antitone a := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w i) hij)
  refine ⟨p, ?_⟩
  rw [← Simplex.convexHull_eq_closedInterior]
  apply mem_convexHull_of_exists_fintype (coeff a) ((child S p).points)
  · intro j
    refine mul_nonneg (by positivity) ?_
    unfold dropAt
    split
    · exact sub_nonneg.mpr (ha (by exact Nat.le_succ _))
    · simpa [a] using (hw0 (p j)).1
  · rw [sum_coeff, show ∑ i, a i = ∑ i, w i from Equiv.sum_comp p w, hw]
  · exact mem_range_self
  · change ∑ i, coeff a i • prefixCenter (S.points ∘ p) i = _
    rw [change_weights, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact Equiv.sum_comp p (fun i => w i • S.points i)

/-- **A sequence of permutations specifies an iterated barycentric cell.** Starting with $S$,
use the permutations in order, each time retaining the corresponding prefix-centroid simplex.
The empty sequence leaves $S$ unchanged.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Lemma 5.4.5, pp. 109–111 (repeated subdivision); the path indexing is used here. -/
noncomputable def descendant (S : Simplex ℝ E n) :
    (m : ℕ) → (Fin m → Equiv.Perm (Fin (n + 1))) → Simplex ℝ E n
  | 0, _ => S
  | m + 1, p => descendant (child S (p 0)) m (Fin.tail p)

end AffineConstruction

section MetricEstimates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem child_diam (S : Simplex ℝ E n) (p : Equiv.Perm (Idx n)) :
    Metric.diam (child S p).closedInterior ≤ (n : ℝ) / (n + 1) * Metric.diam S.closedInterior := by
  have h := AlgebraicTopology.diam_faceBarycenters_chain_le_of_card_le (N := n)
    (fun j : Idx n => Finset.Iic j) (fun _ => Finset.nonempty_Iic)
    (fun _ _ hij => Finset.Iic_subset_Iic.mpr hij) (by simp [Fin.card_Iic]) (S.points ∘ p)
  have hlast : Finset.Iic (Fin.last n) = Finset.univ := Finset.Iic_top
  simpa only [← Simplex.convexHull_eq_closedInterior, convexHull_diam, child, hlast,
    Finset.coe_univ, image_univ, p.surjective.range_comp] using h

private theorem level_spec (m : ℕ) (S : Simplex ℝ E n) :
    (∀ p, (descendant S m p).closedInterior ⊆ S.closedInterior ∧
      Metric.diam (descendant S m p).closedInterior ≤
        ((n : ℝ) / (n + 1)) ^ m * Metric.diam S.closedInterior) ∧
    ∀ x ∈ S.closedInterior, ∃ p, x ∈ (descendant S m p).closedInterior := by
  induction m generalizing S with
  | zero => exact ⟨fun _ => ⟨Subset.rfl, by simp [descendant]⟩, fun x hx => ⟨Fin.elim0, hx⟩⟩
  | succ m ih =>
    constructor
    · intro p
      obtain ⟨hsub, hdiam⟩ := (ih (child S (p 0))).1 (Fin.tail p)
      refine ⟨hsub.trans (child_subset S _), hdiam.trans ?_⟩
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (child_diam S _) (by positivity)
    · intro x hx
      obtain ⟨q, hq⟩ := exists_child_of_mem S hx
      obtain ⟨p, hp⟩ := (ih (child S q)).2 x hq
      exact ⟨Fin.cons q p, by simpa [descendant] using hp⟩

/-- **Iterated barycentric cells cover the simplex with geometrically decreasing mesh.**
For a real normed-space $n$-simplex $S$ of diameter $D$, the closed cells at depth $m$ cover
exactly $S$. Every such cell has diameter at most $(n/(n+1))^m D$. Thus for each positive
mesh tolerance, a single finite depth suffices for all cells. No face-intersection axiom is
part of this assertion.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Lemma 5.4.5 and proof, pp. 109–111, give arbitrarily fine geometric subdivisions and the
explicit mesh bound $(n/(n+1))^mD$. Exact coverage by these permutation-indexed closed cells
at each depth, together with the estimate in a real normed space, is proved here without a
face-intersection conclusion. -/
theorem barycentric_mesh (S : Simplex ℝ E n) :
    (∀ m, (⋃ p, (descendant S m p).closedInterior) = S.closedInterior ∧
      ∀ p, Metric.diam (descendant S m p).closedInterior ≤
        ((n : ℝ) / (n + 1)) ^ m * Metric.diam S.closedInterior) ∧
    ∀ ε > 0, ∃ m, ∀ p, Metric.diam (descendant S m p).closedInterior < ε := by
  constructor
  · intro m
    obtain ⟨hi, hc⟩ := level_spec m S
    exact ⟨Subset.antisymm (iUnion_subset fun p => (hi p).1)
      (fun x hx => mem_iUnion.mpr (hc x hx)), fun p => (hi p).2⟩
  · intro ε hε
    have hq : (n : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).mul_const
      (Metric.diam S.closedInterior)
    rw [zero_mul] at hlim
    obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
    exact ⟨m, fun p => ((level_spec m S).1 p).2.trans_lt hm⟩

end MetricEstimates

end MathlibExt.Analysis.Convex.BarycentricSimplexMesh

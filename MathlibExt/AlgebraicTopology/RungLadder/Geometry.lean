/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.OrderedTwoSetCover
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Instances.RatLemmas

/-!
# The two-rail cover of the rational-rung ladder

The topology is inherited from the square. In particular the transverse space of
rungs is a rational interval with its usual topology, not a discrete indexing space.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.1, Exercise 19, printed p. 132.
-/

public noncomputable section

open Set Function Topology ContinuousMap
open scoped unitInterval
namespace AlgebraicTopology.RationalLadder

@[expose] def abscissa (q : Set.Icc (0 : ℚ) 1) :
    I := ⟨q.val, by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩
private lemma embed : IsEmbedding abscissa := by
  have h : IsEmbedding (Subtype.val ∘ abscissa : Set.Icc (0 : ℚ) 1 → ℝ) :=
    Rat.isEmbedding_coe_real.comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp (by fun_prop [abscissa]) continuous_subtype_val h

/-- **The rational-rung ladder has two full rails and a segment at each rational abscissa.**
Take the subspace of the closed unit square consisting of its two horizontal sides and
all vertical unit segments at rational first coordinates in $[0,1]$. In particular the
left and right sides are included. At an irrational abscissa only the endpoints occur.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, p. 132, for the homology of this subspace. -/
abbrev Space := {v : I × I // v.2 = 0 ∨ v.2 = 1 ∨ v.1 ∈ range abscissa}

private abbrev lower : Set Space := {z | z.val.2 ≠ 1}
private abbrev upper : Set Space := {z | z.val.2 ≠ 0}
private lemma lower_open : IsOpen lower :=
  isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
private lemma upper_open : IsOpen upper :=
  isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
private lemma covers : lower ∪ upper = univ := by
  apply eq_univ_of_forall; intro z; by_cases h : z.val.2 = 1
  · exact Or.inr (fun e => one_ne_zero (h.symm.trans e))
  · exact Or.inl h

@[expose] def cover : OrderedTwoSetCover where
  X := TopCat.of Space
  left := {z | z.val.2 ≠ 1}
  right := {z | z.val.2 ≠ 0}
  interior_cover := by rw [lower_open.interior_eq, upper_open.interior_eq, covers]

private def shrink (z : lower) (t : I) : lower := by
  let v := z.val.val
  let y := t * v.2
  have hle : y ≤ v.2 := by change (t : ℝ) * (v.2 : ℝ) ≤ v.2; nlinarith [t.2.2, v.2.2.1]
  have hn : y ≠ 1 := ne_of_lt (hle.trans_lt (lt_of_le_of_ne (unitInterval.le_one v.2) z.2))
  refine ⟨⟨(v.1, y), ?_⟩, hn⟩
  rcases z.val.2 with h | h | h
  · exact Or.inl (by change t * z.val.val.2 = 0; rw [h, mul_zero])
  · exact (z.2 h).elim
  · exact Or.inr (Or.inr h)

private def railEquiv : lower ≃ₕ I where
  toFun := ⟨fun z => z.val.val.1, continuous_subtype_val.subtype_val.fst⟩
  invFun := ⟨fun x => ⟨⟨(x, 0), Or.inl rfl⟩, zero_ne_one⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _ |>.subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun p => shrink p.2 p.1
    continuous_toFun := by
      apply Continuous.subtype_mk; apply Continuous.subtype_mk
      exact (continuous_snd.subtype_val.subtype_val.fst).prodMk
        ((continuous_fst.subtype_val.mul
          continuous_snd.subtype_val.subtype_val.snd.subtype_val).subtype_mk _)
    map_zero_left := fun z => Subtype.ext <| Subtype.ext <| Prod.ext rfl (zero_mul _)
    map_one_left := fun z => Subtype.ext <| Subtype.ext <| Prod.ext rfl (one_mul _) }⟩
  right_inv := .refl _

private def reverse (z : Space) : Space := ⟨(z.val.1, σ z.val.2), by
  rcases z.2 with h | h | h
  · exact Or.inr (Or.inl (unitInterval.symm_eq_one.mpr h))
  · exact Or.inl (unitInterval.symm_eq_zero.mpr h)
  · exact Or.inr (Or.inr h)⟩
private lemma continuous_reverse : Continuous reverse :=
  ((continuous_subtype_val.fst).prodMk (unitInterval.continuous_symm.comp
    continuous_subtype_val.snd)).subtype_mk _
private def swapRails : upper ≃ₜ lower where
  toFun z := ⟨reverse z.val, fun e => z.2 (unitInterval.symm_eq_one.mp e)⟩
  invFun z := ⟨reverse z.val, fun e => z.2 (unitInterval.symm_eq_zero.mp e)⟩
  left_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (unitInterval.symm_symm _)))
  right_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (unitInterval.symm_symm _)))
  continuous_toFun := (continuous_reverse.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_reverse.comp continuous_subtype_val).subtype_mk _

/- The rail-neighborhood model specializes the arbitrary rung set in
`MathlibExt/Topology/Covering/ReciprocalLadder.lean` (PR #43190). -/
/-- **Removing either horizontal rail from the rational-rung ladder gives a contractible space.**
The two subspaces obtained by omitting respectively the top and the bottom rail of the
unit-square ladder with all rational rungs are each contractible.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, p. 132, for ladder homology. Contractibility of the pieces is derived here. -/
lemma halves : ContractibleSpace cover.left ∧ ContractibleSpace cover.right := by
  let : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let : ContractibleSpace lower := railEquiv.contractibleSpace
  exact ⟨‹ContractibleSpace lower›, swapRails.contractibleSpace⟩

abbrev Overlap := {z : Space // z.val.2 ≠ 1 ∧ z.val.2 ≠ 0}
private lemma rung_mem (z : Overlap) : z.val.val.1 ∈ range abscissa :=
  (z.val.2.resolve_left z.2.2).resolve_left z.2.1

/-- **The open overlap of the two rail neighborhoods separates abscissa and height.**
Remove both horizontal rails from the rational-rung ladder. The resulting space is
homeomorphic to the rational interval $[0,1]\cap\mathbb Q$ times the open real interval
$(0,1)$. Its coordinates are the rational abscissa and the unchanged height.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, p. 132, for the ladder homology. The overlap coordinates are derived here. -/
def overlapChart : Overlap ≃ₜ Set.Icc (0 : ℚ) 1 × Ioo (0 : ℝ) 1 where
  toFun z := (embed.toHomeomorph.symm ⟨z.val.val.1, rung_mem z⟩,
    ⟨z.val.val.2, lt_of_le_of_ne z.val.val.2.2.1 (fun h => z.2.2 (Subtype.ext h.symm)),
      lt_of_le_of_ne z.val.val.2.2.2 (fun h => z.2.1 (Subtype.ext h))⟩)
  invFun p := ⟨⟨(abscissa p.1, ⟨p.2.val, p.2.2.1.le, p.2.2.2.le⟩), Or.inr (Or.inr
    (mem_range_self _))⟩, fun h => p.2.2.2.ne (congrArg Subtype.val h),
    fun h => p.2.2.1.ne' (congrArg Subtype.val h)⟩
  left_inv z := Subtype.ext <| Subtype.ext <| Prod.ext
    (congrArg Subtype.val (embed.toHomeomorph.apply_symm_apply ⟨_, rung_mem z⟩)) rfl
  right_inv _ := Prod.ext (embed.toHomeomorph.symm_apply_apply _) (Subtype.ext rfl)
  continuous_toFun := (embed.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_val.fst.subtype_mk _)).prodMk
      (continuous_subtype_val.subtype_val.snd.subtype_val.subtype_mk _)
  continuous_invFun := ((embed.continuous.comp continuous_fst).prodMk
    (continuous_snd.subtype_val.subtype_mk _)).subtype_mk _ |>.subtype_mk _

def overlapEquiv : Overlap ≃ₕ Set.Icc (0 : ℚ) 1 := by
  let : ContractibleSpace (Set.Ioo (0 : ℝ) 1) := (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace
    (nonempty_Ioo.mpr zero_lt_one)
  exact overlapChart.toHomotopyEquiv.trans <|
    ((HomotopyEquiv.refl (Set.Icc (0 : ℚ) 1)).prodCongr
      (ContractibleSpace.hequiv (Set.Ioo (0 : ℝ) 1) Unit).some).trans
      (Homeomorph.prodUnique ..).toHomotopyEquiv

theorem overlap_abscissa (z : Overlap) : abscissa (overlapEquiv z) = z.val.val.1 := by
  change abscissa (embed.toHomeomorph.symm ⟨z.val.val.1, rung_mem z⟩) = _
  exact congrArg Subtype.val (embed.toHomeomorph.apply_symm_apply ⟨_, rung_mem z⟩)

lemma pathConnected : PathConnectedSpace Space := by
  let : ContractibleSpace lower := halves.1
  let : ContractibleSpace upper := halves.2
  rw [pathConnectedSpace_iff_univ, ← covers]
  have lo := isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace lower)
  apply lo.union
    (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace upper))
  let q : Set.Icc (0 : ℚ) 1 := ⟨0, by norm_num⟩
  let y : I := ⟨1/2, by norm_num⟩
  exact ⟨⟨(abscissa q, y), Or.inr (Or.inr (mem_range_self _))⟩,
    fun e => by have := congrArg Subtype.val e; norm_num [y] at this,
    fun e => by have := congrArg Subtype.val e; norm_num [y] at this⟩

end AlgebraicTopology.RationalLadder

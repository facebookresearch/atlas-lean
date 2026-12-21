/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Cylinder
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-!
# A two-ended neighborhood basis at infinity
-/

public noncomputable section
open Set Topology Filter OnePoint
namespace PinchedSuspension
variable (K : Type*) [TopologicalSpace K]

-- The puncture is excluded in a branch, included in the collar.
def branch (R : ℝ) (positive : Bool) : Set (OnePoint (K × ℝ)) :=
  OnePoint.some '' ((univ : Set K) ×ˢ (if positive then Ioi R else Iio (-R)))
def collar (R : ℝ) : Set (OnePoint (K × ℝ)) :=
  OnePoint.some '' ((univ : Set K) ×ˢ Icc (-R) R)ᶜ ∪ {∞}

omit [TopologicalSpace K] in
lemma mem_branch (R : ℝ) (b : Bool) (k : K) (y : ℝ) :
    OnePoint.some (k,y) ∈ branch K R b ↔ if b then R < y else y < -R := by
  cases b <;> simp [branch, OnePoint.coe_injective.mem_set_image]
omit [TopologicalSpace K] in
lemma mem_collar (R : ℝ) (k : K) (y : ℝ) : OnePoint.some (k,y) ∈ collar K R ↔ R < |y| := by
  simp [collar, OnePoint.coe_injective.mem_set_image, ← abs_le]
lemma open_branch (R : ℝ) (b : Bool) : IsOpen (branch K R b) := by
  cases b <;> apply OnePoint.isOpenMap_coe _
  · exact isOpen_univ.prod isOpen_Iio
  · exact isOpen_univ.prod isOpen_Ioi

/-- **Two-ended collars are a neighborhood basis at infinity for a compact cylinder factor.**
If $K$ is compact, the neighborhoods of infinity in the one-point compactification of
$K\times\mathbb R$ have a basis consisting of infinity together with the finite points
$(x,y)$ satisfying $|y|>R$, for $R>0$.

Source: Derived here for the compactifications posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1, 3), printed p. 102. -/
lemma collar_basis [CompactSpace K] :
    (𝓝 (∞ : OnePoint (K × ℝ))).HasBasis (fun R : ℝ => 0 < R) (collar K) := by
  constructor; intro U; constructor
  · intro h; obtain ⟨A,⟨_,hc⟩,hA⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp h
    obtain ⟨B,hB⟩ := hc.bddAbove_image (continuous_abs.comp continuous_snd).continuousOn
    refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
    rintro z (⟨⟨k,y⟩,hy,rfl⟩ | hz)
    · apply hA; left; refine ⟨(k,y),?_,rfl⟩; intro ha
      have hb : |y| ≤ B := hB (mem_image_of_mem _ ha); apply hy
      exact ⟨mem_univ _,abs_le.mp (hb.trans (le_max_right ..))⟩
    · exact hA (.inr hz)
  · rintro ⟨R,_,hR⟩; apply OnePoint.hasBasis_nhds_infty.mem_iff.mpr
    exact ⟨_,⟨isClosed_univ.prod isClosed_Icc,isCompact_univ.prod isCompact_Icc⟩,hR⟩

omit [TopologicalSpace K] in
lemma punctured (R : ℝ) : collar K R \ {∞} = branch K R true ∪ branch K R false := by
  ext z; induction z using OnePoint.rec with
  | infty => simp [branch]
  | coe x => rcases x with ⟨k,y⟩; simp [mem_collar, mem_branch, lt_abs]; grind

omit [TopologicalSpace K] in
private lemma separate (R : ℝ) (hR : 0 ≤ R) : Disjoint (branch K R true) (branch K R false) := by
  rw [Set.disjoint_left]; rintro z ⟨⟨k,y⟩,_,rfl⟩ hl
  have := (mem_branch K R false k y).mp hl; simp only [Bool.false_eq_true, ite_false] at this
  rename_i hu; have h : R < y := hu.2; linarith

private lemma connected_branch [PathConnectedSpace K] (R : ℝ) (b : Bool) :
    IsPathConnected (branch K R b) := by
  cases b
  · exact (isPathConnected_univ.prod ((convex_Iio (-R)).isPathConnected ⟨-R-1, by simp⟩)).image
      OnePoint.continuous_coe
  · exact (isPathConnected_univ.prod ((convex_Ioi R).isPathConnected ⟨R+1, by simp⟩)).image
      OnePoint.continuous_coe

/-- **Each side of a punctured cylinder collar is an entire path component.**
If $K$ is path connected and $R\ge0$, the path component of any point of the upper (respectively
lower) side of the punctured collar in the one-point compactification of $K\times\mathbb R$ is
precisely the upper (respectively lower) side.

Source: Derived here for the compactifications posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1, 3), printed p. 102. -/
lemma component [PathConnectedSpace K] (R : ℝ) (hR : 0 ≤ R) (b : Bool)
    {x : OnePoint (K × ℝ)} (hx : x ∈ branch K R b) :
    pathComponentIn (collar K R \ {∞}) x = branch K R b := by
  rw [punctured]; let U := branch K R true ∪ branch K R false
  have hsub : branch K R b ⊆ U := by
    cases b <;> first | exact subset_union_left | exact subset_union_right
  have h := (isPathConnected_pathComponentIn (hsub hx)).isConnected.isPreconnected
  have hxn := mem_pathComponentIn_self (hsub hx)
  refine subset_antisymm ?_ ((connected_branch K R b).subset_pathComponentIn hx hsub)
  cases b
  · exact h.subset_right_of_subset_union (open_branch ..) (open_branch ..) (separate K R hR)
      (pathComponentIn_subset ..) ⟨x,hxn,hx⟩
  · exact h.subset_left_of_subset_union (open_branch ..) (open_branch ..) (separate K R hR)
      (pathComponentIn_subset ..) ⟨x,hxn,hx⟩

lemma both_components [PathConnectedSpace K] (R : ℝ) (hR : 0 ≤ R) :
    pathComponentIn (collar K R \ {∞}) '' (collar K R \ {∞}) =
      {branch K R false, branch K R true} ∧ branch K R false ≠ branch K R true := by
  have low := (connected_branch K R false).nonempty
  have high := (connected_branch K R true).nonempty
  constructor
  · ext C; constructor
    · rintro ⟨x,hx,rfl⟩; rw [punctured] at hx; rcases hx with h | h
      · exact Or.inr ((component K R hR true h) : _ = _)
      · exact Or.inl (component K R hR false h)
    · rintro (h | h)
      · obtain ⟨x,hx⟩ := low; exact ⟨x, (punctured K R) ▸ Or.inr hx,
          (component K R hR false hx).trans h.symm⟩
      · obtain ⟨x,hx⟩ := high; exact ⟨x, (punctured K R) ▸ Or.inl hx,
          (component K R hR true hx).trans h.symm⟩
  · intro h; obtain ⟨x,hx⟩ := low; exact Set.disjoint_left.mp (separate K R hR) (h ▸ hx) hx

end PinchedSuspension

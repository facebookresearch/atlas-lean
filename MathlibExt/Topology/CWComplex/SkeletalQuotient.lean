/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Successive skeleta and the wedge of disk-boundary quotients

For a nonempty classical CW complex in a Hausdorff space and $d>0$, the quotient of its
$d$-skeleton by the previous skeleton is a wedge of $d$-spheres, in the model obtained from
a disjoint union of characteristic disks by collapsing all their boundaries to a single point.
When there are no $d$-cells the skeletal quotient is a single point, not an empty space.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  “Quotients”, p. 8, and §2.2, proof of Lemma 2.34(a), p. 137. Page numbers here are those
  of that edition.
-/

@[expose] public noncomputable section

open Set Metric

namespace Topology.CWComplex.SkeletalQuotient

/-- **Collapsing a subset.** For a subset $S$ of a set $T$, two elements of $T$ are equivalent
if they are equal or both belong to $S$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8 (collapse of a subcomplex). -/
def collapseSetoid {T : Type*} (S : Set T) : Setoid T where
  r x y := x = y ∨ x ∈ S ∧ y ∈ S
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun b ↦ Or.inr b.symm),
    fun h k ↦ by
      rcases h with rfl | ⟨hx, hy⟩
      · exact k
      · rcases k with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

local notation:max "Disk " n:max => Subtype (Membership.mem (closedBall (0 : Fin n → ℝ) 1))

/-- **Common boundary quotient of disks.** Given a set of labels $J$ and an integer $d\ge0$,
take one closed unit disk in the maximum norm on $\mathbb R^d$ per label. In their disjoint
union identify any two boundary points, including points of different disks. Give the result
the quotient topology. If $J$ is empty, so is this quotient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8 and §2.2, proof of Lemma 2.34(a), p. 137 (the disk-boundary
model for the skeletal wedge in positive dimension). -/
abbrev DiskBoundaryQuotient (ι : Type*) (d : ℕ) :=
  Quotient (collapseSetoid {z : (Σ _ : ι, Disk d) | z.2.val ∈ sphere 0 1})

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

local notation:max "Sk " n:max => (skeleton C ((n : ℕ) : ℕ∞) : Set X)

/-- **Quotient of successive skeleta.** For a classical CW complex in a Hausdorff space and
$n\ge0$, collapse its $n$-skeleton inside its $(n+1)$-skeleton, taking the quotient topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Lemma 2.34(a), p. 137. -/
abbrev SuccQuotient (n : ℕ) := Quotient (collapseSetoid {x : Sk (n + 1) | x.val ∈ Sk n})

/-- **Characteristic disk in a skeleton.** For a $d$-cell of a classical CW complex in a
Hausdorff space, restrict its characteristic map to the closed unit $d$-disk and take its
values in the $d$-skeleton, with the subspace topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Cell Complexes”, pp. 5–7. -/
def diskMap {d : ℕ} (j : cell C d) : C(Disk d, Sk d) where
  toFun z := ⟨map d j z, closedCell_subset_skeleton d j ⟨z, z.2, rfl⟩⟩
  continuous_toFun := (continuousOn d j).domRestrict.subtype_mk _

private def imageMap (n : ℕ) : (Σ _ : cell C (n + 1), Disk (n + 1)) → SuccQuotient C n :=
  fun z ↦ Quotient.mk _ (diskMap C z.1 z.2)

private theorem old_iff (n : ℕ) (j : cell C (n + 1)) (z : Disk (n + 1)) :
    (diskMap C j z).val ∈ Sk n ↔ z.val ∈ sphere 0 1 := by
  constructor
  · intro hz; by_contra hn
    have hb : z.val ∈ ball 0 1 := by
      exact lt_of_le_of_ne z.property hn
    have hd := disjoint_skeleton_openCell (n := (n : ℕ∞)) (j := j)
      (by exact_mod_cast Nat.lt_succ_self n)
    exact hd.notMem_of_mem_left hz (mem_image_of_mem _ hb)
  · intro hz; exact cellFrontier_subset_skeleton n j ⟨z, hz, rfl⟩

private theorem imageMap_ker (n : ℕ) (a b : Σ _ : cell C (n + 1), Disk (n + 1)) :
    imageMap C n a = imageMap C n b ↔ a = b ∨ a.2.val ∈ sphere 0 1 ∧ b.2.val ∈ sphere 0 1 := by
  obtain ⟨i, a⟩ := a; obtain ⟨j, b⟩ := b
  change Quotient.mk _ (diskMap C i a) = Quotient.mk _ (diskMap C j b) ↔ _
  rw [Quotient.eq]
  change (diskMap C i a = diskMap C j b ∨ _ ∧ _) ↔ _
  constructor
  · rintro (he | ⟨ha, hb⟩)
    · by_cases ha : a.val ∈ sphere 0 1
      · exact Or.inr ⟨ha, (old_iff C n j b).mp (he ▸ (old_iff C n i a).mpr ha)⟩
      have hb : b.val ∉ sphere 0 1 := fun h ↦
        ha ((old_iff C n i a).mp (he ▸ (old_iff C n j b).mpr h))
      have interior {z : Disk (n + 1)} (h : z.val ∉ sphere 0 1) : z.val ∈ ball 0 1 := by
        exact lt_of_le_of_ne z.property h
      have he' : map _ i a = map _ j b := congrArg Subtype.val he
      have hi : map _ i a ∈ openCell _ i := mem_image_of_mem _ (interior ha)
      have hj : map _ i a ∈ openCell _ j := he' ▸ mem_image_of_mem _ (interior hb)
      have hij : i = j := by
        by_contra h
        exact (disjoint_openCell_of_ne (fun e ↦ h (sigma_mk_injective e))).notMem_of_mem_left hi hj
      subst j
      have hi' : a.val = b.val := (map _ i).injOn (by rw [source_eq]; exact interior ha)
        (by rw [source_eq]; exact interior hb) he'
      exact Or.inl (congrArg (Sigma.mk i) (Subtype.ext hi'))
    · exact Or.inr ⟨(old_iff C n i a).mp ha, (old_iff C n j b).mp hb⟩
  · rintro (he | ⟨ha, hb⟩)
    · cases he; exact Or.inl rfl
    · exact Or.inr ⟨(old_iff C n i a).mpr ha, (old_iff C n j b).mpr hb⟩

private theorem imageMap_quotient (n : ℕ) [Nonempty (cell C (n + 1))] :
    IsQuotientMap (imageMap C n) := by
  classical
  let d := n + 1
  let S := Sk d
  let q : S → SuccQuotient C n := Quotient.mk _
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hc : Continuous (imageMap C n) := continuous_sigma fun i ↦ hq.continuous.comp
    (diskMap C i).continuous
  let i : cell C d := Classical.arbitrary _
  obtain ⟨_, z, hz, rfl⟩ := RelCWComplex.nonempty_cellFrontier (C := C) (Nat.succ_ne_zero n) i
  let z₀ : Disk d := ⟨z, sphere_subset_closedBall hz⟩
  let b := diskMap C i z₀
  have hb := (old_iff C n i z₀).mpr hz
  have old (v : S) (hv : v.val ∈ Sk n) : q v = q b := Quotient.sound (Or.inr ⟨hv, hb⟩)
  refine ⟨.of_isClosed_preimage_iff_isClosed (fun t ↦ ⟨?_, fun ht ↦ ht.preimage hc⟩), ?_⟩
  · intro ht
    apply hq.isCoinducing.isClosed_preimage.mp
    let A : Set X := Subtype.val '' (q ⁻¹' t)
    have hAC : A ⊆ S := fun _ ⟨v, _, he⟩ ↦ he ▸ v.2
    have hA : IsClosed A := by
      apply (CWComplex.closed S A hAC).mpr
      intro m k
      rw [RelCWComplex.Subcomplex.closedCell_eq]
      obtain ⟨k, hk⟩ := k
      have hm : m ≤ d := by
        have hm' : (m : ℕ∞) < (d : ℕ∞) + 1 := by
          simpa [skeleton, RelCWComplex.skeletonLT_I] using hk
        exact_mod_cast (Order.lt_add_one_iff.mp (show m < d + 1 by exact_mod_cast hm'))
      rcases lt_or_eq_of_le hm with hl | rfl
      · have hsk : closedCell m k ⊆ Sk n := (closedCell_subset_skeleton m k).trans
          (skeleton_mono (by exact_mod_cast (Nat.le_of_lt_succ hl)))
        have he (x : X) (hx : x ∈ closedCell m k) : x ∈ A ↔ q b ∈ t := by
          have hs : x ∈ S := (skeleton_mono (C := C) (by exact_mod_cast Nat.le_succ n)
            (hsk hx))
          change (∃ v ∈ q ⁻¹' t, (v : X) = x) ↔ _
          constructor
          · rintro ⟨v, hv, rfl⟩; exact old v (hsk hx) ▸ hv
          · intro ht; exact ⟨⟨x, hs⟩, show q ⟨x, hs⟩ ∈ t by rwa [old _ (hsk hx)], rfl⟩
        by_cases hbt : q b ∈ t
        · rw [inter_eq_right.mpr (fun x hx ↦ (he x hx).mpr hbt)]
          exact isClosed_closedCell
        · rw [show A ∩ closedCell m k = ∅ from eq_empty_iff_forall_notMem.mpr
            (fun x h ↦ hbt ((he x h.2).mp h.1))]; exact isClosed_empty
      · let F := diskMap C k
        let K := (fun z ↦ imageMap C n ⟨k, z⟩) ⁻¹' t
        have hK : IsClosed K := isClosed_sigma_iff.mp ht k
        have he : (fun z ↦ (F z : X)) '' K = A ∩ closedCell _ k := by
          ext x; constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨⟨_, hz, rfl⟩, ⟨z, z.2, rfl⟩⟩
          · rintro ⟨⟨v, hv, rfl⟩, z, hz, he⟩
            refine ⟨⟨z, hz⟩, ?_, he⟩
            change q (F ⟨z, hz⟩) ∈ t
            rwa [show F ⟨z, hz⟩ = v from Subtype.ext he]
        exact he ▸ (hK.isCompact.image (continuous_subtype_val.comp F.continuous)).isClosed
    simpa [A] using hA.preimage (continuous_subtype_val (p := (· ∈ S)))
  · intro w; obtain ⟨v, rfl⟩ := hq.surjective w
    have hv : v.val ∈ (Sk n) ∪ ⋃ j : cell C d, closedCell d j :=
      skeleton_union_iUnion_closedCell_eq_skeleton_succ (C := C) n ▸ v.2
    rcases hv with hold | hcell
    · exact ⟨⟨i, z₀⟩, (old v hold).symm⟩
    · obtain ⟨j, z, hz, he⟩ := mem_iUnion.mp hcell
      exact ⟨⟨j, ⟨z, hz⟩⟩, congrArg q (Subtype.ext he)⟩


private theorem exists_diskBoundaryQuotient_homeomorph (n : ℕ) [Nonempty (cell C (n + 1))] :
    ∃ e : DiskBoundaryQuotient (cell C (n + 1)) (n + 1) ≃ₜ SuccQuotient C n,
      ∀ (j : cell C (n + 1)) (z : Disk (n + 1)),
        e (Quotient.mk _ ⟨j, z⟩) = Quotient.mk _ (diskMap C j z) := by
  let hq := imageMap_quotient C n
  let F : C((Σ _ : cell C (n + 1), Disk (n + 1)), SuccQuotient C n) := ⟨_, hq.continuous⟩
  let e : DiskBoundaryQuotient (cell C (n + 1)) (n + 1) ≃ₜ
      Quotient (Setoid.ker (imageMap C n)) :=
    Homeomorph.Quotient.congrRight fun a b ↦ (imageMap_ker C n a b).symm
  exact ⟨e.trans (IsQuotientMap.homeomorph (f := F) hq), fun _ _ ↦ rfl⟩

omit [T2Space X] in
private theorem exists_vertex (hC : C.Nonempty) : Nonempty (cell C 0) := by
  have lower (m : ℕ) (j : cell C m) : Nonempty (cell C 0) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m = 0
      · exact ⟨hm ▸ j⟩
      obtain ⟨x, hx⟩ := RelCWComplex.nonempty_cellFrontier hm j
      obtain ⟨S, hS⟩ := cellFrontier_subset_finite_closedCell m j
      have h := hS hx
      simp only [mem_iUnion, exists_prop] at h
      obtain ⟨l, hl, k, _⟩ := h
      exact ih l hl k
  obtain ⟨x, hx⟩ := hC
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨j, _⟩ := mem_iUnion.mp hm
  exact lower m j

private theorem empty_cell_skeleton_quotient (hC : C.Nonempty) (n : ℕ) [IsEmpty (cell C (n + 1))] :
    Sk (n + 1) = Sk n ∧ Nonempty (SuccQuotient C n ≃ₜ Unit) := by
  have he : Sk (n + 1) = Sk n := by
    simpa using (skeleton_union_iUnion_closedCell_eq_skeleton_succ (C := C) n).symm
  refine ⟨he, ?_⟩
  obtain ⟨i⟩ := exists_vertex C hC
  have h₀ : map 0 i 0 ∈ Sk (n + 1) :=
    skeleton_mono (C := C) (by exact_mod_cast Nat.zero_le (n + 1))
      (openCell_subset_skeleton 0 i (map_zero_mem_openCell 0 i))
  let z : SuccQuotient C n := Quotient.mk _ ⟨_, h₀⟩
  have all (v : Sk (n + 1)) : v.val ∈ Sk n := he ▸ v.2
  let : Unique (SuccQuotient C n) := ⟨⟨z⟩, by
    rintro ⟨v⟩; exact Quotient.sound (Or.inr ⟨all v, all ⟨_, h₀⟩⟩)⟩
  exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

/-- **Successive skeletal quotient as a wedge of spheres.** Let $X$ be a nonempty classical CW
complex in a Hausdorff space, let $d\ge1$, and give the skeleta their subspace topologies. If
there are $d$-cells, collapsing all the boundaries in the disjoint union of their characteristic
disks gives a space homeomorphic to $X^d/X^{d-1}$. The homeomorphism sends the class of $z$ in
the $j$th disk to the class of its characteristic image $\Phi_j(z)$. This uses the wedge model
with one quotient sphere $D^d/\partial D^d$ per cell. If there are no $d$-cells the two skeleta
are equal and their quotient is homeomorphic to a point, the empty wedge.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8 (CW quotients and the disk modulo its boundary), and §2.2,
proof of Lemma 2.34(a), p. 137 (the skeletal wedge). -/
theorem skeletal_quotient_wedge (hC : C.Nonempty) (n : ℕ) :
    (Nonempty (cell C (n + 1)) →
      ∃ e : DiskBoundaryQuotient (cell C (n + 1)) (n + 1) ≃ₜ SuccQuotient C n,
        ∀ (j : cell C (n + 1)) (z : Disk (n + 1)),
          e (Quotient.mk _ ⟨j, z⟩) = Quotient.mk _ (diskMap C j z)) ∧
    (IsEmpty (cell C (n + 1)) → Sk (n + 1) = Sk n ∧ Nonempty (SuccQuotient C n ≃ₜ Unit)) :=
  ⟨fun _ ↦ exists_diskBoundaryQuotient_homeomorph C n, fun _ ↦ empty_cell_skeleton_quotient C hC n⟩

end Topology.CWComplex.SkeletalQuotient

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.CWComplex.CellularCompactHomotopies
public import MathlibExt.Topology.CWComplex.CompactSubset
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-! # Finite witnesses for CW contractions

The private finite-cell compactness argument specializes ATLAS #31290,
`Topology/CWComplex/FiniteCompact.lean`; the stage bound adapts `compactStage` in #39760,
`AlgebraicTopology/SingularCohomology/FieldExhaustion.lean`, to an arbitrary CW carrier.
-/
noncomputable section
open Set Function Metric Topology unitInterval ContinuousMap

namespace CWContraction
open RelCWComplex
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

private lemma compact_part (K : Subcomplex C) (h : RelCWComplex.Finite (K : Set X)) :
    IsCompact (K : Set X) := by
  have : _root_.Finite (Σ n, cell (K : Set X) n) := finite_cells_of_finite (C := (K : Set X))
  have hc : IsCompact (⋃ p : Σ n, cell (K : Set X) n, closedCell p.1 p.2) :=
    isCompact_iUnion fun _ ↦ isCompact_closedCell
  rw [iUnion_sigma] at hc
  simpa only [← RelCWComplex.union (C := (K : Set X)), empty_union] using hc
omit [T2Space X] [CWComplex C] in
private lemma toward [ContractibleSpace C] (z : C) : (.id C : C(C, C)).Homotopic (.const C z) := by
  obtain ⟨b, h⟩ := id_nullhomotopic C
  exact h.trans ⟨(PathConnectedSpace.somePath b z).toHomotopyConst⟩

/-- **One finite subcomplex contains the entire track of a finite part.**
Fix an actual contraction of a classical CW complex in a Hausdorff space to a specified
point. For every finite subcomplex, some finite enlargement contains the point and all
intermediate values of that contraction on the subcomplex.

Source: Derived from A. Hatcher, *Algebraic Topology*, author's online edition, Appendix,
Proposition A.1, p. 520, applied to the compact image of the parameter cylinder
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem finite_track (z : C) (H : (.id C : C(C, C)).Homotopy (.const C z))
    (K : Subcomplex C) (hK : RelCWComplex.Finite (K : Set X)) :
    ∃ L : Subcomplex C, RelCWComplex.Finite (L : Set X) ∧ K ≤ L ∧ z.val ∈ L ∧
      ∀ t (x : K), (H (t, Set.inclusion K.subset_complex x)).val ∈ L := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_part K hK)
  let f : C(I × K, C) :=
    H.toContinuousMap.comp (ContinuousMap.id I |>.prodMap (.inclusion K.subset_complex))
  let tr : C(I × K, X) := (subtypeVal C).comp f
  have hsub : insert z.val (range tr) ⊆ C := by
    rintro v (rfl | ⟨w, rfl⟩)
    · exact z.2
    · exact (f w).2
  obtain ⟨L, hL, h⟩ := exists_finite_subcomplex_superset (C := C)
    ((isCompact_range tr.continuous).insert z.val) hsub
  have ht (t) (x : K) : (H (t, Set.inclusion K.subset_complex x)).val ∈ L :=
    h (Or.inr (mem_range_self (t, x)))
  refine ⟨L, hL, ?_, h (Or.inl rfl), ht⟩
  intro v hv; simpa using ht 0 ⟨v, hv⟩

/-- **Contracting a finite subcomplex to a prescribed point in a finite enlargement.**
In a contractible classical CW complex in a Hausdorff space, the inclusion of any finite
subcomplex into a suitable finite enlargement is homotopic there to the constant map at
any prescribed point of the whole complex. Neither finite subcomplex has to be contractible.

Source: Derived here in connection with A. Hatcher, *Algebraic Topology*, author's online
edition, §4.1, Exercise 11, pp. 358–359
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem centered [ContractibleSpace C] (z : C) (K : Subcomplex C)
    (hK : RelCWComplex.Finite (K : Set X)) :
    ∃ (L : Subcomplex C) (_ : RelCWComplex.Finite (L : Set X)) (i : K ≤ L) (hz : z.val ∈ L),
      (ContinuousMap.inclusion i).Homotopic (.const K (⟨z.val, hz⟩ : L)) := by
  obtain ⟨H⟩ := toward z; obtain ⟨L, hL, i, hz, ht⟩ := finite_track z H K hK
  refine ⟨L, hL, i, hz, ⟨{
    toFun := fun v ↦ ⟨(H (v.1, Set.inclusion K.subset_complex v.2)).val, ht v.1 v.2⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk
      ((continuous_inclusion K.subset_complex).comp continuous_snd)))
  · intro x; apply Subtype.ext
    exact congrArg (fun w : C ↦ w.val) (H.apply_zero (Set.inclusion K.subset_complex x))
  · intro x; apply Subtype.ext
    exact congrArg (fun w : C ↦ w.val) (H.apply_one (Set.inclusion K.subset_complex x))

/-- **Contractibility is detected by inclusions between finite subcomplexes.**
A classical CW complex in a Hausdorff space is contractible if and only if each finite
subcomplex lies in a finite subcomplex in which its inclusion is nullhomotopic. There is
no countability or dimension restriction.

Source: Derived here in connection with A. Hatcher, *Algebraic Topology*, author's online
edition, §4.1, Exercise 11, pp. 358–359
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem finite_criterion : ContractibleSpace C ↔
    ∀ K : Subcomplex C, RelCWComplex.Finite (K : Set X) →
      ∃ (L : Subcomplex C) (_ : RelCWComplex.Finite (L : Set X)) (i : K ≤ L),
        (ContinuousMap.inclusion i).Nullhomotopic := by
  constructor
  · intro h K hK; let z := Classical.arbitrary C
    obtain ⟨L, hL, i, hz, hom⟩ := centered z K hK; exact ⟨L, hL, i, _, hom⟩
  · intro test
    have null (S : Set C) (hc : IsCompact S) : (subtypeVal S).Nullhomotopic := by
      obtain ⟨K, hK, h⟩ := exists_finite_subcomplex_superset (C := C)
        (hc.image continuous_subtype_val) (by rintro v ⟨x, _, rfl⟩; exact x.2)
      let a : C(S, K) :=
        ⟨fun s ↦ ⟨s.val.val, h (mem_image_of_mem _ s.2)⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      obtain ⟨L, _, i, hi⟩ := test K hK
      exact (hi.comp_left a).comp_right (ContinuousMap.inclusion L.subset_complex)
    obtain ⟨z, _⟩ := null ∅ isCompact_empty
    exact (contractible_iff_id_nullhomotopic C).mpr ⟨z, homotopic_of_compact_null (.id C)
      (.const C z) null⟩

private lemma captured (B : ℕ → Subcomplex C) (mono : Monotone B) (cover : (⋃ j, (B j : Set X)) = C)
    (K : Set X) (hK : IsCompact K) (hsub : K ⊆ C) : ∃ i, K ⊆ B i := by
  classical
  let Cell := Σ n, cell C n
  have pick (c : Cell) : ∃ j, openCell c.1 c.2 ⊆ B j := by
    obtain ⟨z, hz⟩ := openCell_nonempty c.1 c.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover ▸ openCell_subset_complex c.1 c.2 hz)
    refine ⟨j, (B j).openCell_subset_of_mem ?_⟩
    by_contra hn; exact ((B j).disjoint_openCell_subcomplex_of_notMem hn).notMem_of_mem_left hz hj
  choose stage hs using pick
  let T : Set Cell := {c | (K ∩ openCell c.1 c.2).Nonempty}
  have fin : T.Finite := finite_setOf_inter_openCell_nonempty (C := C) hK
  obtain ⟨N, hN⟩ := (fin.image stage).bddAbove
  refine ⟨N, fun z hz ↦ ?_⟩
  have h := hsub hz; rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at h
  obtain ⟨n, j, hj⟩ := mem_iUnion₂.mp h
  let c : Cell := ⟨n, j⟩; have hc : c ∈ T := ⟨z, hz, hj⟩
  exact mono (hN (mem_image_of_mem stage hc)) (hs c hj)

/-- **A CW complex contracted one stage later is contractible.**
Suppose a classical CW complex is the union of an increasing sequence of subcomplexes,
and the inclusion of each subcomplex into its successor is nullhomotopic. Then the whole
CW complex is contractible. The nullhomotopies need not agree on overlaps.

Source: Posed as an exercise in A. Hatcher, *Algebraic Topology*, author's online edition,
§4.1, Exercise 11, p. 358 (continued on p. 359)
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem sequential (B : ℕ → Subcomplex C) (mono : Monotone B)
    (cover : (⋃ j, (B j : Set X)) = C)
    (kill : ∀ j, (ContinuousMap.inclusion (show (B j : Set X) ⊆ B (j + 1) from mono
      (Nat.le_succ j))).Nullhomotopic) :
    ContractibleSpace C := by
  have null (S : Set C) (hc : IsCompact S) : (subtypeVal S).Nullhomotopic := by
    have incl : Subtype.val '' S ⊆ C := by rintro _ ⟨x, _, rfl⟩; exact x.2
    obtain ⟨j, hj⟩ := captured B mono cover _ (hc.image continuous_subtype_val) incl
    let a : C(S, B j) :=
      ⟨fun s ↦ ⟨s.val.val, hj (mem_image_of_mem _ s.2)⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    exact ((kill j).comp_left a).comp_right (ContinuousMap.inclusion (B (j + 1)).subset_complex)
  obtain ⟨z, _⟩ := null ∅ isCompact_empty
  exact (contractible_iff_id_nullhomotopic C).mpr ⟨z, homotopic_of_compact_null (.id C)
    (.const C z) null⟩

end CWContraction
end

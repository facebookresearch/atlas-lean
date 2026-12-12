/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import MathlibExt.Combinatorics.Matroid.ChowRing

/-!
# Flats of restrictions, contractions and deletions

For a matroid `M` and a flat `F` of `M`, the flats of the restriction `M ↾ F` are the flats of
`M` contained in `F`, and the flats of the contraction `M ／ F` are the sets `G \ F` for the
flats `G ⊇ F` of `M`; both minors are loopless when `M` is, and
`(M ／ F).eRank + M.eRk F = M.eRank`. The flats of a single-element deletion `M ＼ {i}` are the
sets `G ⊆ M.E \ {i}` such that `G` or `insert i G` is a flat of `M`, and `i` is a coloop
exactly when deleting it lowers the rank. These are the facts on minors used by the
semi-small decomposition of the Chow ring of a matroid (T. Braden, J. Huh, J. Matherne,
N. Proudfoot and B. Wang, *A semi-small decomposition of the Chow ring of a matroid*,
Adv. Math. 409 (2022), arXiv:2002.03341, Sections 1–3).

The file also records ranks along chains of flats, the free (Boolean) matroid as the matroid
all of whose elements are coloops, and the rank-zero and rank-one cases.

## Main declarations

* `Matroid.IsFlat.isFlat_restrict_iff`, `Matroid.isFlat_contract_iff`,
  `Matroid.isFlat_deleteElem_iff`: flats of the three minors.
* `Matroid.eRank_contract_add_eRk`, `Matroid.isColoop_iff_eRank_deleteElem_lt`: ranks.
* `Matroid.eRk_add_le_eRk_of_strictMono`, `Matroid.eRk_eq_add_of_strictMono_of_covBy`: ranks
  along strictly increasing and along saturated chains of flats.
* `MathlibExt.Combinatorics.Matroid.Chow.properFlatRestrictEquiv`,
  `MathlibExt.Combinatorics.Matroid.Chow.properFlatContractEquiv`: the nonempty proper flats of
  `M ↾ F` and of `M ／ F` as the nonempty proper flats of `M` below and above `F`.
* `MathlibExt.Combinatorics.Matroid.Chow.properFlatDeleteElemLift`: the injection sending a
  nonempty proper flat `G` of `M ＼ {i}` to `G` or `insert i G`, whichever is a flat of `M`.
-/

@[expose] public section

open Set Matroid

namespace Matroid

variable {α : Type*} {M : Matroid α} {C F G R : Set α} {i : α}

/-! ### Restriction to a flat -/

/-- The flats of the restriction of `M` to a flat `F` of `M` are the flats of `M` contained
in `F`. -/
theorem IsFlat.isFlat_restrict_iff (hF : M.IsFlat F) :
    (M ↾ F).IsFlat G ↔ M.IsFlat G ∧ G ⊆ F := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hGF⟩ ↦ ?_⟩
  · have hGF : G ⊆ F := h.subset_ground
    have hcl := h.closure
    rw [restrict_closure_eq _ hGF hF.subset_ground] at hcl
    have hsub : M.closure G ⊆ F := (M.closure_subset_closure hGF).trans hF.closure.subset
    rw [inter_eq_self_of_subset_left hsub] at hcl
    exact ⟨isFlat_iff_closure_eq.2 hcl, hGF⟩
  · rw [isFlat_iff_closure_eq, restrict_closure_eq _ hGF hF.subset_ground, hG.closure,
      inter_eq_self_of_subset_left hGF]

/-- The restriction of a loopless matroid to a subset of its ground set is loopless. -/
theorem restrict_loopless [M.Loopless] (hR : R ⊆ M.E) : (M ↾ R).Loopless := by
  rw [loopless_iff, restrict_loops_eq hR, M.loops_eq_empty, empty_inter]

/-! ### Contraction of a set -/

/-- For `C ⊆ M.E`, a set `G` is a flat of the contraction `M ／ C` if and only if `G ∪ C` is a
flat of `M` and `G ⊆ M.E \ C`. -/
theorem isFlat_contract_iff (hC : C ⊆ M.E) :
    (M ／ C).IsFlat G ↔ M.IsFlat (G ∪ C) ∧ G ⊆ M.E \ C := by
  rw [isFlat_iff_closure_eq, contract_closure_eq]
  refine ⟨fun h ↦ ⟨?_, h ▸ sdiff_subset_sdiff_left (M.closure_subset_ground _)⟩,
    fun ⟨hG, hGC⟩ ↦ ?_⟩
  · have hCcl : C ⊆ M.closure (G ∪ C) := M.subset_closure_of_subset' subset_union_right hC
    rw [← h, sdiff_union_of_subset hCcl]
    exact Matroid.isFlat_closure _
  · rw [hG.closure, union_sdiff_right, sdiff_eq_left]
    exact (subset_sdiff.1 hGC).2

/-- For `C ⊆ G` with `C ⊆ M.E`, the set `G \ C` is a flat of the contraction `M ／ C` if and
only if `G` is a flat of `M`. -/
theorem isFlat_contract_sdiff_iff (hC : C ⊆ M.E) (hCG : C ⊆ G) :
    (M ／ C).IsFlat (G \ C) ↔ M.IsFlat G := by
  rw [isFlat_contract_iff hC, sdiff_union_of_subset hCG]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, sdiff_subset_sdiff_left h.subset_ground⟩⟩

/-- The contraction of a matroid by one of its flats is loopless. -/
theorem IsFlat.contract_loopless (hF : M.IsFlat F) : (M ／ F).Loopless := by
  rw [loopless_iff, contract_loops_eq, hF.closure, sdiff_self]

/-- For `C ⊆ M.E`, the rank of the contraction `M ／ C` plus the rank of `C` in `M` is the
rank of `M`. -/
theorem eRank_contract_add_eRk (hC : C ⊆ M.E) : (M ／ C).eRank + M.eRk C = M.eRank := by
  obtain ⟨I, hI⟩ := M.exists_isBasis C hC
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hBI : (M ／ I).IsBase (B \ I) := by
    rw [hI.indep.contract_isBase_iff, sdiff_union_of_subset hIB]
    exact ⟨hB, disjoint_sdiff_left⟩
  have hloops : C \ I ⊆ (M ／ I).loops := hI.sdiff_subset_loops_contract
  have h1 : (M ／ C).eRank = (M ／ I).eRank := by
    rw [hI.contract_eq_contract_delete, delete_eq_restrict, eRank_restrict, eRank_def]
    exact eRk_eq_eRk_sdiff_eRk_le_zero _ (eRk_eq_zero_iff'.2 (inter_subset_left.trans hloops)).le
  rw [h1, ← hBI.encard_eq_eRank, ← hI.encard_eq_eRk, ← hB.encard_eq_eRank,
    encard_sdiff_add_encard_of_subset hIB]

/-! ### Deletion of an element -/

/-- A set `G` is a flat of the deletion `M ＼ {i}` if and only if `G ⊆ M.E \ {i}` and one of
`G`, `insert i G` is a flat of `M`. -/
theorem isFlat_deleteElem_iff :
    (M ＼ {i}).IsFlat G ↔ G ⊆ M.E \ {i} ∧ (M.IsFlat G ∨ M.IsFlat (insert i G)) := by
  rw [isFlat_iff_closure_eq, delete_closure_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hGE, hG⟩ ↦ ?_⟩
  · have hGE : G ⊆ M.E \ {i} := h ▸ sdiff_subset_sdiff_left (M.closure_subset_ground _)
    rw [sdiff_eq_left.2 (subset_sdiff.1 hGE).2] at h
    refine ⟨hGE, ?_⟩
    by_cases hi : i ∈ M.closure G
    · right
      rw [isFlat_iff_closure_eq, closure_insert_eq_of_mem_closure hi]
      nth_rw 2 [← h]
      rw [insert_sdiff_singleton, insert_eq_of_mem hi]
    · left
      rwa [isFlat_iff_closure_eq, ← sdiff_singleton_eq_self hi]
  · have hGi : G \ {i} = G := sdiff_eq_left.2 (subset_sdiff.1 hGE).2
    rw [hGi]
    obtain hG | hG := hG
    · rw [hG.closure, hGi]
    · refine subset_antisymm (fun x hx ↦ ?_) ?_
      · have hcl : M.closure G ⊆ insert i G :=
          (M.closure_subset_closure (subset_insert _ _)).trans hG.closure.subset
        exact (hcl hx.1).resolve_left hx.2
      · exact subset_sdiff.2 ⟨M.subset_closure G (hGE.trans sdiff_subset), (subset_sdiff.1 hGE).2⟩

/-- A deletion of a loopless matroid is loopless. -/
instance delete_loopless [M.Loopless] (D : Set α) : (M ＼ D).Loopless := by
  rw [loopless_iff, delete_loops_eq, M.loops_eq_empty, empty_sdiff]

/-- The rank of the deletion `M ＼ {i}` is the rank of `M.E \ {i}` in `M`. -/
theorem eRank_deleteElem (M : Matroid α) (i : α) : (M ＼ {i}).eRank = M.eRk (M.E \ {i}) := by
  rw [delete_eq_restrict, eRank_restrict]

/-- In a matroid of finite rank, `i` is a coloop if and only if deleting `i` lowers the
rank. -/
theorem isColoop_iff_eRank_deleteElem_lt [M.RankFinite] :
    M.IsColoop i ↔ (M ＼ {i}).eRank < M.eRank := by
  rw [isColoop_iff_sdiff_not_spanning, eRank_deleteElem, spanning_iff_eRk_le sdiff_subset,
    not_le]

/-- In a matroid of finite rank, `i` is not a coloop if and only if deleting `i` keeps the
rank. -/
theorem not_isColoop_iff_eRank_deleteElem_eq [M.RankFinite] :
    ¬ M.IsColoop i ↔ (M ＼ {i}).eRank = M.eRank := by
  rw [isColoop_iff_eRank_deleteElem_lt, not_lt, eRank_deleteElem]
  exact ⟨fun h ↦ (M.eRk_le_eRank _).antisymm h, fun h ↦ h.ge⟩

/-- An element `i` of the ground set is not a coloop if and only if it lies in the closure of
the other elements. -/
theorem not_isColoop_iff_mem_closure (hi : i ∈ M.E) :
    ¬ M.IsColoop i ↔ i ∈ M.closure (M.E \ {i}) := by
  rw [isColoop_iff_notMem_closure_compl hi, not_not]

/-- If `i` is a coloop of `M`, then `M.E \ {i}` is a flat of `M`. -/
theorem IsColoop.isFlat_ground_sdiff (hi : M.IsColoop i) : M.IsFlat (M.E \ {i}) := by
  rw [isFlat_iff_closure_eq]
  refine subset_antisymm (fun x hx ↦ ?_) (M.subset_closure _)
  refine ⟨M.closure_subset_ground _ hx, fun hxi ↦ ?_⟩
  rw [mem_singleton_iff] at hxi
  subst hxi
  exact hi.notMem_closure_of_notMem (by simp) hx

/-- If `i` is a coloop of `M`, then `insert i G` is a flat of `M` for every flat `G` of the
deletion `M ＼ {i}`. -/
theorem IsColoop.isFlat_insert (hi : M.IsColoop i) (hG : (M ＼ {i}).IsFlat G) :
    M.IsFlat (insert i G) := by
  obtain ⟨-, hG | hG⟩ := isFlat_deleteElem_iff.1 hG
  · rw [isFlat_iff_closure_eq, closure_insert_isColoop_eq _ hi, hG.closure]
  · exact hG

/-- For `i ∈ M.E` and `G ⊆ M.E \ {i}`, the set `insert i G` is the whole ground set if and only
if `G = M.E \ {i}`. -/
theorem insert_eq_ground_iff_eq_sdiff (hi : i ∈ M.E) (hG : G ⊆ M.E \ {i}) :
    insert i G = M.E ↔ G = M.E \ {i} := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, insert_sdiff_singleton, insert_eq_of_mem hi]⟩
  rw [← h, insert_sdiff_of_mem _ (mem_singleton i)]
  exact (sdiff_eq_left.2 (subset_sdiff.1 hG).2).symm

/-! ### Free matroids -/

/-- Every element of the ground set of `M` is a coloop if and only if `M` is the free matroid
on its ground set. -/
theorem forall_isColoop_iff_eq_freeOn : (∀ e ∈ M.E, M.IsColoop e) ↔ M = freeOn M.E := by
  rw [← ground_indep_iff_eq_freeOn]
  refine ⟨fun h ↦ M.coloops_indep.subset fun e he ↦ h e he, fun h e he ↦ ?_⟩
  rw [ground_indep_iff_eq_freeOn] at h
  rw [IsColoop, h, freeOn_dual_eq]
  exact loopyOn_isLoop_iff.2 he

/-- The flats of the free matroid on `E` are exactly the subsets of `E`. -/
theorem isFlat_freeOn_iff {E X : Set α} : (freeOn E).IsFlat X ↔ X ⊆ E := by
  rw [isFlat_iff_closure_eq, freeOn_closure_eq, inter_eq_left]

/-! ### Ranks along chains of flats -/

/-- If `F` is a flat of `M` and `F ⊂ G ⊆ M.E`, then `M.eRk F + 1 ≤ M.eRk G`. -/
theorem IsFlat.eRk_add_one_le_eRk_of_ssubset (hF : M.IsFlat F) (hFG : F ⊂ G) (hG : G ⊆ M.E) :
    M.eRk F + 1 ≤ M.eRk G := by
  obtain ⟨e, heG, heF⟩ := exists_of_ssubset hFG
  have he : e ∈ M.E \ M.closure F := ⟨hG heG, by rwa [hF.closure]⟩
  rw [← eRk_insert_eq_add_one he]
  exact M.eRk_mono (insert_subset heG hFG.subset)

/-- In a matroid of finite rank, if `F` is a flat and `F ⊂ G ⊆ M.E`, then
`M.eRk F < M.eRk G`. -/
theorem IsFlat.eRk_lt_eRk_of_ssubset [M.RankFinite] (hF : M.IsFlat F) (hFG : F ⊂ G)
    (hG : G ⊆ M.E) : M.eRk F < M.eRk G :=
  ((ENat.lt_add_one_iff (M.isRkFinite_set F).eRk_lt_top.ne).2 le_rfl).trans_le
    (hF.eRk_add_one_le_eRk_of_ssubset hFG hG)

/-- If `F ⊂ G` are flats of `M` and every flat `H` with `F ⊆ H ⊆ G` is `F` or `G`, then
`M.eRk G = M.eRk F + 1`. -/
theorem IsFlat.eRk_eq_add_one_of_covBy (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G)
    (hcov : ∀ H, M.IsFlat H → F ⊆ H → H ⊆ G → H = F ∨ H = G) :
    M.eRk G = M.eRk F + 1 := by
  obtain ⟨e, heG, heF⟩ := exists_of_ssubset hFG
  have he : e ∈ M.E \ M.closure F := ⟨hG.subset_ground heG, by rwa [hF.closure]⟩
  have hFH : F ⊆ M.closure (insert e F) :=
    M.subset_closure_of_subset' (subset_insert _ _) hF.subset_ground
  have hHG : M.closure (insert e F) ⊆ G :=
    (M.closure_subset_closure (insert_subset heG hFG.subset)).trans hG.closure.subset
  obtain h | h := hcov _ (Matroid.isFlat_closure _) hFH hHG
  · exact absurd (h ▸ M.mem_closure_of_mem' (mem_insert e F) he.1) heF
  · rw [← h, eRk_closure_eq, eRk_insert_eq_add_one he]

/-- Along a strictly increasing chain `f 0 ⊂ f 1 ⊂ ⋯ ⊂ f n` of flats of `M`, the rank grows
by at least one at each step: `M.eRk (f 0) + j ≤ M.eRk (f j)`. -/
theorem eRk_add_le_eRk_of_strictMono {n : ℕ} {f : Fin (n + 1) → Set α} (hf : StrictMono f)
    (hflat : ∀ j, M.IsFlat (f j)) (j : Fin (n + 1)) : M.eRk (f 0) + j ≤ M.eRk (f j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have h := (hflat j.castSucc).eRk_add_one_le_eRk_of_ssubset (hf Fin.castSucc_lt_succ)
      (hflat j.succ).subset_ground
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (add_le_add ih le_rfl).trans h

/-- Along a saturated chain `f 0 ⊂ f 1 ⊂ ⋯ ⊂ f n` of flats of `M` (no flat lies strictly
between consecutive members), the rank grows by exactly one at each step:
`M.eRk (f j) = M.eRk (f 0) + j`. -/
theorem eRk_eq_add_of_strictMono_of_covBy {n : ℕ} {f : Fin (n + 1) → Set α}
    (hf : StrictMono f) (hflat : ∀ j, M.IsFlat (f j))
    (hcov : ∀ j : Fin n, ∀ H, M.IsFlat H → f j.castSucc ⊆ H → H ⊆ f j.succ →
      H = f j.castSucc ∨ H = f j.succ) (j : Fin (n + 1)) :
    M.eRk (f j) = M.eRk (f 0) + j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [(hflat j.castSucc).eRk_eq_add_one_of_covBy (hflat j.succ) (hf Fin.castSucc_lt_succ)
      (hcov j), ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]

/-- A strictly increasing chain `f 0 ⊂ f 1 ⊂ ⋯ ⊂ f n` of flats of `M` has `n ≤ M.eRank`. -/
theorem length_le_eRank_of_strictMono {n : ℕ} {f : Fin (n + 1) → Set α} (hf : StrictMono f)
    (hflat : ∀ j, M.IsFlat (f j)) : (n : ℕ∞) ≤ M.eRank := by
  have h := eRk_add_le_eRk_of_strictMono hf hflat (Fin.last n)
  rw [Fin.val_last] at h
  exact le_add_self.trans (h.trans (M.eRk_le_eRank _))

/-- In a loopless matroid, every nonempty subset of the ground set has rank at least one. -/
theorem one_le_eRk_of_nonempty [M.Loopless] (hF : F.Nonempty) (hFE : F ⊆ M.E) :
    1 ≤ M.eRk F := by
  obtain ⟨e, he⟩ := hF
  rw [← eRk_singleton_eq (hFE he)]
  exact M.eRk_mono (singleton_subset_iff.2 he)

/-- In a loopless matroid, a strictly increasing chain `f 0 ⊂ ⋯ ⊂ f n` of `n + 1` nonempty
proper flats has `n + 2 ≤ M.eRank`; that is, a chain of `k` nonempty proper flats has
`k ≤ M.eRank - 1`. -/
theorem add_two_le_eRank_of_strictMono [M.Loopless] {n : ℕ} {f : Fin (n + 1) → Set α}
    (hf : StrictMono f) (hflat : ∀ j, M.IsFlat (f j)) (hne : ∀ j, (f j).Nonempty)
    (hproper : ∀ j, f j ≠ M.E) : (n : ℕ∞) + 2 ≤ M.eRank := by
  have h := eRk_add_le_eRk_of_strictMono hf hflat (Fin.last n)
  rw [Fin.val_last] at h
  have h0 := one_le_eRk_of_nonempty (hne 0) (hflat 0).subset_ground
  have hl := (hflat (Fin.last n)).eRk_add_one_le_eRk_of_ssubset
    ((hflat _).subset_ground.ssubset_of_ne (hproper _)) M.ground_isFlat.subset_ground
  rw [eRk_ground] at hl
  calc (n : ℕ∞) + 2 = 1 + n + 1 := by rw [add_comm (1 : ℕ∞) n, add_assoc, one_add_one_eq_two]
    _ ≤ M.eRk (f 0) + n + 1 := add_le_add (add_le_add h0 le_rfl) le_rfl
    _ ≤ M.eRk (f (Fin.last n)) + 1 := add_le_add h le_rfl
    _ ≤ M.eRank := hl

/-! ### Small ranks -/

/-- A loopless matroid of rank zero has empty ground set. -/
theorem ground_eq_empty_of_eRank_eq_zero [M.Loopless] (h : M.eRank = 0) : M.E = ∅ := by
  rwa [← eRk_ground, eRk_eq_zero_iff, loops_eq_empty, subset_empty_iff] at h

/-- A loopless matroid of rank one has no nonempty flat other than its ground set. -/
theorem not_isFlat_of_eRank_eq_one [M.Loopless] (h : M.eRank = 1) (hF : F.Nonempty)
    (hFE : F ≠ M.E) : ¬ M.IsFlat F := by
  intro hflat
  have h1 := one_le_eRk_of_nonempty hF hflat.subset_ground
  have h2 := hflat.eRk_add_one_le_eRk_of_ssubset (hflat.subset_ground.ssubset_of_ne hFE)
    M.ground_isFlat.subset_ground
  rw [eRk_ground, h] at h2
  exact lt_irrefl _ ((ENat.add_one_le_iff ENat.one_ne_top).1 ((add_le_add h1 le_rfl).trans h2))

end Matroid

namespace MathlibExt.Combinatorics.Matroid.Chow

variable {α : Type*} {M : _root_.Matroid α} {F : Set α} {i : α}

/-- A loopless matroid of rank one has no nonempty proper flats. -/
theorem isEmpty_properFlat_of_eRank_eq_one [M.Loopless] (h : M.eRank = 1) :
    IsEmpty (ProperFlat M) :=
  ⟨fun G ↦ not_isFlat_of_eRank_eq_one h G.2.2.1 G.2.2.2 G.2.1⟩

/-! ### Proper flats of a restriction to a flat -/

/-- For a flat `F` of `M`, the nonempty proper flats of the restriction `M ↾ F` are the
nonempty proper flats of `M` strictly contained in `F`; the bijection keeps the underlying
set. -/
def properFlatRestrictEquiv (hF : M.IsFlat F) :
    ProperFlat (M ↾ F) ≃ {G : ProperFlat M // G.1 ⊂ F} where
  toFun G :=
    have hss : G.1 ⊂ F := G.2.1.subset_ground.ssubset_of_ne G.2.2.2
    ⟨⟨G.1, (hF.isFlat_restrict_iff.1 G.2.1).1, G.2.2.1,
      fun h ↦ hss.not_subset (h ▸ hF.subset_ground)⟩, hss⟩
  invFun G := ⟨G.1.1, hF.isFlat_restrict_iff.2 ⟨G.1.2.1, G.2.subset⟩, G.1.2.2.1, G.2.ne⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `properFlatRestrictEquiv` keeps the underlying set of a flat. -/
@[simp]
theorem properFlatRestrictEquiv_apply_val (hF : M.IsFlat F) (G : ProperFlat (M ↾ F)) :
    (properFlatRestrictEquiv hF G).1.1 = G.1 :=
  rfl

/-- The inverse of `properFlatRestrictEquiv` keeps the underlying set of a flat. -/
@[simp]
theorem properFlatRestrictEquiv_symm_apply_val (hF : M.IsFlat F)
    (G : {G : ProperFlat M // G.1 ⊂ F}) : ((properFlatRestrictEquiv hF).symm G).1 = G.1.1 :=
  rfl

/-! ### Proper flats of a contraction by a flat -/

/-- For a flat `F` of `M`, the nonempty proper flats of the contraction `M ／ F` correspond to
the nonempty proper flats of `M` strictly containing `F`, by `G ↦ G ∪ F` with inverse
`G' ↦ G' \ F`. -/
def properFlatContractEquiv (hF : M.IsFlat F) :
    ProperFlat (M ／ F) ≃ {G : ProperFlat M // F ⊂ G.1} where
  toFun G :=
    have hG := (isFlat_contract_iff hF.subset_ground).1 G.2.1
    have hdj : G.1 \ F = G.1 := sdiff_eq_left.2 (subset_sdiff.1 hG.2).2
    ⟨⟨G.1 ∪ F, hG.1, G.2.2.1.mono subset_union_left, fun h ↦ G.2.2.2 (by
      change G.1 = M.E \ F
      rw [← h, union_sdiff_right, hdj])⟩,
      subset_union_right.ssubset_of_not_subset fun h ↦ by
        obtain ⟨x, hx⟩ := G.2.2.1
        exact (subset_sdiff.1 hG.2).2.ne_of_mem hx (h (mem_union_left F hx)) rfl⟩
  invFun G :=
    ⟨G.1.1 \ F, (isFlat_contract_sdiff_iff hF.subset_ground G.2.subset).2 G.1.2.1,
      nonempty_of_ssubset G.2, fun h ↦ G.1.2.2.2 (by
        change G.1.1 \ F = M.E \ F at h
        rw [← sdiff_union_of_subset G.2.subset, h, sdiff_union_of_subset hF.subset_ground])⟩
  left_inv G := Subtype.ext <| by
    change (G.1 ∪ F) \ F = G.1
    rw [union_sdiff_right]
    exact sdiff_eq_left.2 (subset_sdiff.1 ((isFlat_contract_iff hF.subset_ground).1 G.2.1).2).2
  right_inv G := Subtype.ext <| Subtype.ext <| sdiff_union_of_subset G.2.subset

/-- `properFlatContractEquiv` sends a flat `G` of `M ／ F` to `G ∪ F`. -/
@[simp]
theorem properFlatContractEquiv_apply_val (hF : M.IsFlat F) (G : ProperFlat (M ／ F)) :
    (properFlatContractEquiv hF G).1.1 = G.1 ∪ F :=
  rfl

/-- The inverse of `properFlatContractEquiv` sends a flat `G` of `M` to `G \ F`. -/
@[simp]
theorem properFlatContractEquiv_symm_apply_val (hF : M.IsFlat F)
    (G : {G : ProperFlat M // F ⊂ G.1}) :
    ((properFlatContractEquiv hF).symm G).1 = G.1.1 \ F :=
  rfl

/-! ### Proper flats of a single-element deletion -/

/-- A nonempty proper flat `G` of `M ＼ {i}` is not the ground set of `M`. -/
theorem ProperFlat.ne_ground_of_deleteElem (G : ProperFlat (M ＼ {i})) : G.1 ≠ M.E := by
  intro h
  have hGE : G.1 ⊆ M.E \ {i} := G.2.1.subset_ground
  refine G.2.2.2 (subset_antisymm hGE ?_)
  rw [h]
  exact sdiff_subset

/-- For a nonempty proper flat `G` of `M ＼ {i}`, the set `insert i G` is not the ground set of
`M`. -/
theorem ProperFlat.insert_ne_ground_of_deleteElem (G : ProperFlat (M ＼ {i})) :
    insert i G.1 ≠ M.E := by
  intro h
  have hGE : G.1 ⊆ M.E \ {i} := G.2.1.subset_ground
  have hi : i ∈ M.E := h ▸ mem_insert i G.1
  exact G.2.2.2 ((insert_eq_ground_iff_eq_sdiff hi hGE).1 h)

/-- For a nonempty proper flat `G` of `M ＼ {i}`, at least one of `G`, `insert i G` is a flat
of `M`. -/
theorem ProperFlat.isFlat_or_isFlat_insert_of_deleteElem (G : ProperFlat (M ＼ {i})) :
    M.IsFlat G.1 ∨ M.IsFlat (insert i G.1) :=
  (isFlat_deleteElem_iff.1 G.2.1).2

/-- A nonempty proper flat `G` of `M ＼ {i}` is (the underlying set of) a nonempty proper flat
of `M` if and only if it is a flat of `M`. -/
theorem ProperFlat.exists_val_eq_iff_isFlat_of_deleteElem (G : ProperFlat (M ＼ {i})) :
    (∃ H : ProperFlat M, H.1 = G.1) ↔ M.IsFlat G.1 :=
  ⟨fun ⟨H, hH⟩ ↦ hH ▸ H.2.1, fun h ↦ ⟨⟨G.1, h, G.2.2.1, G.ne_ground_of_deleteElem⟩, rfl⟩⟩

/-- For a nonempty proper flat `G` of `M ＼ {i}`, the set `insert i G` is (the underlying set
of) a nonempty proper flat of `M` if and only if it is a flat of `M`. -/
theorem ProperFlat.exists_val_eq_insert_iff_isFlat_of_deleteElem (G : ProperFlat (M ＼ {i})) :
    (∃ H : ProperFlat M, H.1 = insert i G.1) ↔ M.IsFlat (insert i G.1) :=
  ⟨fun ⟨H, hH⟩ ↦ hH ▸ H.2.1,
    fun h ↦ ⟨⟨insert i G.1, h, insert_nonempty i G.1, G.insert_ne_ground_of_deleteElem⟩, rfl⟩⟩

open Classical in
/-- The nonempty proper flat of `M` attached to a nonempty proper flat `G` of `M ＼ {i}`: the
set `G` itself if it is a flat of `M`, and `insert i G` otherwise. -/
noncomputable def properFlatDeleteElemLift (G : ProperFlat (M ＼ {i})) : ProperFlat M :=
  if h : M.IsFlat G.1 then ⟨G.1, h, G.2.2.1, G.ne_ground_of_deleteElem⟩
  else ⟨insert i G.1, G.isFlat_or_isFlat_insert_of_deleteElem.resolve_left h,
    insert_nonempty i G.1, G.insert_ne_ground_of_deleteElem⟩

open Classical in
/-- The underlying set of `properFlatDeleteElemLift G` is `G` if `G` is a flat of `M`, and
`insert i G` otherwise. -/
theorem properFlatDeleteElemLift_val (G : ProperFlat (M ＼ {i})) :
    (properFlatDeleteElemLift G).1 = if M.IsFlat G.1 then G.1 else insert i G.1 := by
  unfold properFlatDeleteElemLift
  split_ifs <;> rfl

/-- Removing `i` from `properFlatDeleteElemLift G` recovers `G`. -/
@[simp]
theorem properFlatDeleteElemLift_val_sdiff (G : ProperFlat (M ＼ {i})) :
    (properFlatDeleteElemLift G).1 \ {i} = G.1 := by
  have hiG : i ∉ G.1 := fun h ↦ ((G.2.1.subset_ground : G.1 ⊆ M.E \ {i}) h).2 rfl
  rw [properFlatDeleteElemLift_val]
  split_ifs
  · exact sdiff_singleton_eq_self hiG
  · rw [insert_sdiff_of_mem _ (mem_singleton i), sdiff_singleton_eq_self hiG]

/-- The map `properFlatDeleteElemLift` from the nonempty proper flats of `M ＼ {i}` to those of
`M` is injective. -/
theorem properFlatDeleteElemLift_injective :
    Function.Injective (properFlatDeleteElemLift (M := M) (i := i)) := by
  intro G G' h
  apply Subtype.ext
  rw [← properFlatDeleteElemLift_val_sdiff G, ← properFlatDeleteElemLift_val_sdiff G', h]

end MathlibExt.Combinatorics.Matroid.Chow

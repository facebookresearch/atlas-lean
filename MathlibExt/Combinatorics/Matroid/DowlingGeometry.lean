/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-! # Generalized Dowling geometry of a group presentation -/

public section

namespace Matroid.DowlingGeometry

open Set

/-- The points in the triangle construction on generators `S`: three vertices and three
side copies of each formal label. On each side, `none` is the identity label and
`some (s, false)` and `some (s, true)` are the generator `s` and its formal inverse.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3, p. 8)][kuhne2020arrangements]. -/
abbrev Point (S : Type*) := Fin 3 ⊕ (Fin 3 × Option (S × Bool))

variable {S : Type*}

/-- The three triangle vertices, numbered from zero.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definitions 4.1 and 4.3, p. 8)][kuhne2020arrangements]. -/
def vertices : Set (Point S) := range Sum.inl

/-- The proposed dependent lines of the generalized Dowling geometry for length-three
relators `R`. The family consists of the three sides, the inverse triples on all
permutations of the three sides, the identity triple, and one triple per relator. A
relator `xyz` puts `x`, `y` and `z` on sides 2, 1 and 3 of the paper (indices 1, 0 and 2
here). The signs describe letters in a presentation, not equality in its quotient group.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 3.9, p. 7, and Definition 4.3, p. 8)][kuhne2020arrangements]. -/
@[expose] def lines (R : Set ((S × Bool) × (S × Bool) × (S × Bool))) : Set (Set (Point S)) :=
  {L | (∃ i : Fin 3, L = {p | p = .inl i ∨ p = .inl (i + 1) ∨ ∃ a, p = .inr (i, a)}) ∨
    (∃ (s : S) (i j k : Fin 3), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      L = {.inr (i, some (s, false)), .inr (j, some (s, true)), .inr (k, none)}) ∨
    L = {.inr (0, none), .inr (1, none), .inr (2, none)} ∨
    ∃ x y z, (x, y, z) ∈ R ∧ L = {.inr (1, some x), .inr (0, some y), .inr (2, some z)}}

private lemma vertices_not_subset {R : Set ((S × Bool) × (S × Bool) × (S × Bool))}
    {L : Set (Point S)} (hL : L ∈ lines R) : ¬vertices ⊆ L := by
  intro h
  rcases hL with ⟨i, rfl⟩ | ⟨s, i, j, k, _, _, _, rfl⟩ | rfl | ⟨x, y, z, _, rfl⟩
  · have hi := h (mem_range_self (f := Sum.inl) (i + 2))
    change Sum.inl (i + 2) = Sum.inl i ∨ Sum.inl (i + 2) = Sum.inl (i + 1) ∨ _ at hi
    fin_cases i <;> simp at hi
  all_goals simpa using h (mem_range_self (f := Sum.inl) (0 : Fin 3))

private def IsLineBase {α : Type*} (ls : Set (Set α)) (B : Set α) : Prop :=
  B.ncard = 3 ∧ ∀ L ∈ ls, ¬B ⊆ L

private lemma eq_of_two_subset {α : Type*} [Finite α] {ls : Set (Set α)}
    (hls : ls.Pairwise fun L K => (L ∩ K).ncard ≤ 1)
    {I L K : Set α} (hI : I.ncard = 2) (hL : L ∈ ls) (hK : K ∈ ls)
    (hIL : I ⊆ L) (hIK : I ⊆ K) : L = K := by
  by_contra hne
  have hle := ncard_le_ncard (subset_inter hIL hIK)
  rw [hI] at hle
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) (hle.trans (hls hL hK hne))

private lemma exists_insert_isLineBase {α : Type*} [Finite α] {ls : Set (Set α)}
    (hls : ls.Pairwise fun L K => (L ∩ K).ncard ≤ 1)
    {I B : Set α} (hI : I.ncard = 2) (hB : IsLineBase ls B) :
    ∃ b ∈ B \ I, IsLineBase ls (insert b I) := by
  classical
  have hsmall : I.ncard < B.ncard := by rw [hI, hB.1]; decide
  by_contra! hn
  have hbad (b : α) (hb : b ∈ B \ I) : ∃ L ∈ ls, insert b I ⊆ L := by
    have hc : (insert b I).ncard = 3 := by rw [ncard_insert_of_notMem hb.2, hI]
    simpa only [IsLineBase, hc, true_and, not_forall, not_not, exists_prop] using hn b hb
  obtain ⟨b, hb⟩ := sdiff_nonempty_of_ncard_lt_ncard hsmall
  obtain ⟨L, hL, hIL⟩ := hbad b hb
  refine hB.2 L hL fun a ha => ?_
  by_cases haI : a ∈ I
  · exact hIL (mem_insert_of_mem _ haI)
  obtain ⟨K, hK, hIK⟩ := hbad a ⟨ha, haI⟩
  have hLK := eq_of_two_subset hls hI hL hK
    (subset_insert _ _ |>.trans hIL) (subset_insert _ _ |>.trans hIK)
  exact hLK.symm ▸ hIK (mem_insert _ _)

private lemma isLineBase_exchange {α : Type*} [Finite α] {ls : Set (Set α)}
    (hls : ls.Pairwise fun L K => (L ∩ K).ncard ≤ 1) :
    ExchangeProperty (IsLineBase ls) := by
  intro B C hB hC a ha
  have hcard : (B \ {a}).ncard = 2 := by rw [ncard_sdiff_singleton_of_mem ha.1, hB.1]
  obtain ⟨b, hb, hbase⟩ := exists_insert_isLineBase hls hcard hC
  have hbne : b ≠ a := fun hab => ha.2 (hab ▸ hb.1)
  exact ⟨b, ⟨hb.1, fun hbB => hb.2 ⟨hbB, hbne⟩⟩, hbase⟩

private lemma vertices_isLineBase (R : Set ((S × Bool) × (S × Bool) × (S × Bool))) :
    IsLineBase (lines R) vertices :=
  ⟨by simp [vertices, ncard_range_of_injective Sum.inl_injective],
    fun _ hL => vertices_not_subset hL⟩

/-- The generalized Dowling geometry determined by the finite generator type `S` and
length-three relators `R`. When distinct listed lines intersect in at most one point,
the bases are the three-point sets not contained in any listed line.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3, p. 8)][kuhne2020arrangements]. -/
noncomputable def matroid [Finite S] (R : Set ((S × Bool) × (S × Bool) × (S × Bool)))
    (hR : (lines R).Pairwise fun L K => (L ∩ K).ncard ≤ 1) : Matroid (Point S) :=
  Matroid.ofExistsFiniteIsBase univ (IsLineBase (lines R))
    ⟨vertices, vertices_isLineBase R, toFinite _⟩ (isLineBase_exchange hR)
    (fun B _ => subset_univ B)

variable [Finite S] {R : Set ((S × Bool) × (S × Bool) × (S × Bool))}
  (hR : (lines R).Pairwise fun L K => (L ∩ K).ncard ≤ 1)

@[simp] lemma matroid_ground : (matroid R hR).E = univ := by
  simp [matroid]

lemma isBase_iff {B : Set (Point S)} :
    (matroid R hR).IsBase B ↔ B.ncard = 3 ∧ ∀ L ∈ lines R, ¬B ⊆ L := Iff.rfl

lemma isBase_vertices : (matroid R hR).IsBase vertices := vertices_isLineBase R

private lemma triple_indep_iff {T : Set (Point S)} (hT : T.ncard = 3) :
    (matroid R hR).Indep T ↔ ∀ L ∈ lines R, ¬T ⊆ L := by
  refine ⟨fun hI => ?_, fun h => ((isBase_iff hR).mpr ⟨hT, h⟩).indep⟩
  obtain ⟨B, hB, hTB⟩ := hI.exists_isBase_superset
  have hB' := (isBase_iff hR).mp hB
  have heq : T = B := eq_of_subset_of_ncard_le hTB (hB'.1.trans hT.symm).le
  exact heq ▸ hB'.2

lemma indep_of_ncard_two {I : Set (Point S)} (hI : I.ncard = 2) :
    (matroid R hR).Indep I := by
  obtain ⟨b, -, hB⟩ := exists_insert_isLineBase hR hI (vertices_isLineBase R)
  exact ((isBase_iff hR).mpr hB).indep.subset (subset_insert b I)

private lemma mem_closure_iff_exists_line {I : Set (Point S)} (hI : I.ncard = 2)
    {e : Point S} (he : e ∉ I) :
    e ∈ (matroid R hR).closure I ↔ ∃ L ∈ lines R, insert e I ⊆ L := by
  have hc : (insert e I).ncard = 3 := by rw [ncard_insert_of_notMem he, hI]
  rw [(indep_of_ncard_two hR hI).mem_closure_iff_of_notMem he, Matroid.dep_iff,
    triple_indep_iff hR hc]
  simp

lemma closure_eq_of_two_subset_line {I L : Set (Point S)} (hI : I.ncard = 2)
    (hL : L ∈ lines R) (hIL : I ⊆ L) : (matroid R hR).closure I = L := by
  ext e
  by_cases he : e ∈ I
  · exact iff_of_true ((matroid R hR).subset_closure I (by simp) he) (hIL he)
  rw [mem_closure_iff_exists_line hR hI he]
  constructor
  · rintro ⟨K, hK, heK⟩
    have heq := eq_of_two_subset hR hI hL hK hIL ((subset_insert _ _).trans heK)
    exact heq.symm ▸ heK (mem_insert _ _)
  · intro heL
    exact ⟨L, hL, insert_subset heL hIL⟩

private lemma three_le_ncard_line {L : Set (Point S)} (hL : L ∈ lines R) : 3 ≤ L.ncard := by
  have bound (a b c : Point S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hs : {a, b, c} ⊆ L) : 3 ≤ L.ncard := by
    have hc : ({a, b, c} : Set (Point S)).ncard = 3 :=
      ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact hc ▸ ncard_le_ncard hs
  rcases hL with ⟨i, rfl⟩ | ⟨s, i, j, k, hij, hik, hjk, rfl⟩ | rfl | ⟨x, y, z, _, rfl⟩
  · refine bound (.inl i) (.inl (i + 1)) (.inr (i, none)) ?_ (by simp) (by simp) ?_
    · fin_cases i <;> simp
    · simp [insert_subset]
  · exact bound _ _ _ (by simp) (by simp) (by simp) Subset.rfl
  · exact bound _ _ _ (by simp) (by simp) (by simp) Subset.rfl
  · exact bound _ _ _ (by simp) (by simp) (by simp) Subset.rfl

/-- The listed lines of the generalized Dowling geometry are exactly its dependent
rank-two flats. Every pair is independent, and a third point is in the closure of that
pair precisely when the three points lie on a listed line.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3, p. 8)][kuhne2020arrangements]. -/
theorem mem_lines_iff {L : Set (Point S)} :
    L ∈ lines R ↔ (matroid R hR).IsFlat L ∧ (matroid R hR).eRk L = 2 ∧
      ¬(matroid R hR).Indep L := by
  classical
  constructor
  · intro hL
    have hLcard := three_le_ncard_line hL
    obtain ⟨I, hIL, -, hI⟩ := exists_subset_ncard_eq (by omega : 2 ≤ L.ncard)
    have hcl := closure_eq_of_two_subset_line hR hI hL hIL
    have hr : (matroid R hR).eRk L = 2 := by
      rw [← hcl, Matroid.eRk_closure_eq, (indep_of_ncard_two hR hI).eRk_eq_encard,
        ← (toFinite I).cast_ncard_eq, hI]
      rfl
    refine ⟨hcl ▸ (matroid R hR).isFlat_closure I, hr, fun hInd => ?_⟩
    have hc : L.encard = 2 := hInd.eRk_eq_encard.symm.trans hr
    have hnc : L.ncard = 2 := by simp [ncard_def, hc]
    omega
  · rintro ⟨hflat, hr, hdep⟩
    obtain ⟨I, hI⟩ := (matroid R hR).exists_isBasis L (by simp)
    have hi : I.ncard = 2 := by rw [ncard_def, hI.encard_eq_eRk, hr]; rfl
    have hCL : (matroid R hR).closure I = L := hI.closure_eq_closure.trans hflat.closure
    obtain ⟨e, heL, heI⟩ := not_subset.1 (fun hLI => hdep (hI.indep.subset hLI))
    have he : e ∈ (matroid R hR).closure I := hCL.symm ▸ heL
    obtain ⟨K, hK, hIK⟩ := (mem_closure_iff_exists_line hR hi heI).mp he
    have hCK := closure_eq_of_two_subset_line hR hi hK ((subset_insert _ _).trans hIK)
    exact (hCL.symm.trans hCK).symm ▸ hK

lemma eRank_eq : (matroid R hR).eRank = 3 := by
  rw [← (isBase_vertices hR).eRk_eq_eRank, (isBase_vertices hR).indep.eRk_eq_encard,
    ← (toFinite (vertices : Set (Point S))).cast_ncard_eq, (vertices_isLineBase R).1]
  rfl

lemma mem_closure_side (p : Point S) :
    ∃ i : Fin 3, p ∈ (matroid R hR).closure {.inl i, .inl (i + 1)} := by
  rcases p with i | ⟨i, a⟩
  · exact ⟨i, (matroid R hR).subset_closure _ (by simp) (mem_insert _ _)⟩
  let L : Set (Point S) := {p | p = .inl i ∨ p = .inl (i + 1) ∨ ∃ a, p = .inr (i, a)}
  have hI : ({.inl i, .inl (i + 1)} : Set (Point S)).ncard = 2 := by
    refine ncard_eq_two.mpr ⟨_, _, ?_, rfl⟩
    fin_cases i <;> simp
  have hCL := closure_eq_of_two_subset_line hR hI (L := L) (Or.inl ⟨i, rfl⟩)
    (by simp [L, insert_subset])
  exact ⟨i, hCL.symm ▸ (show Sum.inr (i, a) ∈ L from Or.inr (Or.inr ⟨a, rfl⟩))⟩

/-- On the full set of labelled points, the three vertices and the listed dependent
rank-two flats determine the generalized Dowling geometry among matroids with every
pair independent.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3 and the following sentence, p. 8)][kuhne2020arrangements]. -/
theorem eq_matroid_of_lines {M : Matroid (Point S)} (hE : M.E = univ)
    (hV : M.IsBase vertices) (hPair : ∀ I : Set (Point S), I.ncard = 2 → M.Indep I)
    (hLines : ∀ L, L ∈ lines R ↔ M.IsFlat L ∧ M.eRk L = 2 ∧ ¬M.Indep L) :
    M = matroid R hR := by
  classical
  have hRank : M.eRank = 3 := (hV.eRk_eq_eRank.symm.trans hV.indep.eRk_eq_encard).trans (by
    rw [← (toFinite (vertices : Set (Point S))).cast_ncard_eq, (vertices_isLineBase R).1]
    rfl)
  apply Matroid.ext_isBase (hE.trans (matroid_ground hR).symm)
  intro T _
  rw [isBase_iff]
  constructor
  · intro hT
    have hTc : T.encard = 3 := (hT.indep.eRk_eq_encard.symm.trans hT.eRk_eq_eRank).trans hRank
    refine ⟨by simp [ncard_def, hTc], fun L hL hTL => ?_⟩
    have hle := (M.eRk_mono hTL)
    rw [hT.eRk_eq_eRank, hRank, ((hLines L).mp hL).2.1] at hle
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle
  · rintro ⟨hT, hAvoid⟩
    by_contra hNotBase
    have hDep : ¬M.Indep T := by
      intro hI
      obtain ⟨B, hB, hTB⟩ := hI.exists_isBase_superset
      have heq : T = B := eq_of_subset_of_ncard_le hTB (by rw [hB.ncard_eq_ncard_of_isBase hV,
        (vertices_isLineBase R).1, hT])
      exact hNotBase (heq ▸ hB)
    obtain ⟨I, hIT, -, hI⟩ := exists_subset_ncard_eq (by omega : 2 ≤ T.ncard)
    have hInd := hPair I hI
    have hTC : T ⊆ M.closure I := by
      intro e he
      by_cases heI : e ∈ I
      · exact M.subset_closure I (by simp [hE]) heI
      have hTI : insert e I = T := eq_of_subset_of_ncard_le (insert_subset he hIT) (by
        rw [ncard_insert_of_notMem heI, hI, hT])
      rw [hInd.mem_closure_iff_of_notMem heI, Matroid.dep_iff, hTI]
      exact ⟨hDep, by simp [hE]⟩
    refine hAvoid (M.closure I) ((hLines _).mpr ⟨M.isFlat_closure _, ?_, ?_⟩) hTC
    · rw [Matroid.eRk_closure_eq, hInd.eRk_eq_encard, ← (toFinite I).cast_ncard_eq, hI]
      rfl
    · exact fun hC => hDep (hC.subset hTC)

end Matroid.DowlingGeometry

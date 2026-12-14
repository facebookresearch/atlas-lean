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
side copies of each formal label. On each side, `none` is the identity label, and
`some (s, true)` and `some (s, false)` are the generator `s` and its formal inverse, the
letters of Mathlib's `FreeGroup`.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3, p. 8)][kuhne2020arrangements]. -/
abbrev Point (S : Type*) := Fin 3 ⊕ (Fin 3 × Option (S × Bool))

variable {S : Type*}

/-- The three triangle vertices, numbered from zero.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definitions 4.1 and 4.3, p. 8)][kuhne2020arrangements]. -/
def vertices : Set (Point S) := range Sum.inl

/-- The proposed dependent lines of the generalized Dowling geometry for length-three
relators `R`. The family consists of the three sides (side `i` holds the vertices `i` and
`i + 1` and every label on side `i`), the inverse triples on all permutations of the three
sides, the identity triple, and one triple per relator. A relator `xyz` puts `x`, `y` and
`z` on sides 2, 1 and 3 of the paper (indices 1, 0 and 2 here). The signs describe letters
in a presentation, not equality in its quotient group.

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
(arXiv v2, Definition 4.3 and the sentence after it, p. 8)][kuhne2020arrangements], which
specifies the matroid by its dependent flats of rank two and asserts the intersection
condition for every presentation with relators of length three. Here the intersection
condition is a hypothesis, and the description by bases is introduced here. -/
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

/-- Let `S` be a finite set of generators and `R` a set of relators of length three such
that distinct listed lines of their generalized Dowling geometry meet in at most one point.
Then a set of points is a listed line if and only if it is a flat of rank two of the
geometry that is not independent: the listed lines are exactly its dependent flats of rank
two.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3 and the sentence after it, p. 8)][kuhne2020arrangements]. -/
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

private abbrev side (i : Fin 3) : Set (Point S) :=
  {p | p = .inl i ∨ p = .inl (i + 1) ∨ ∃ a, p = .inr (i, a)}

omit [Finite S] in
private lemma side_mem_lines (i : Fin 3) : side i ∈ lines R :=
  Or.inl ⟨i, rfl⟩

omit [Finite S] in
private lemma inl_mem_side {k i : Fin 3} :
    (Sum.inl k : Point S) ∈ side i ↔ k = i ∨ k = i + 1 := by
  simp [side]

omit [Finite S] in
private lemma inr_mem_side {j i : Fin 3} {a : Option (S × Bool)} :
    (Sum.inr (j, a) : Point S) ∈ side i ↔ j = i := by
  simp [side]

omit [Finite S] in
private lemma eq_side_of_inl_mem {L : Set (Point S)} (hL : L ∈ lines R) {v : Fin 3}
    (hv : (Sum.inl v : Point S) ∈ L) : ∃ i, L = side i := by
  rcases hL with ⟨i, rfl⟩ | ⟨s, i, j, k, -, -, -, rfl⟩ | rfl | ⟨x, y, z, -, rfl⟩
  · exact ⟨i, rfl⟩
  all_goals simp at hv

/- In a matroid on all the points whose dependent flats of rank two are exactly the listed
lines, there are no loops (every point misses a side) and no parallel pairs (a pair `p, q`
with `q` in the closure of `p` would put `q` on every listed line through `p`). -/
omit [Finite S] in
private lemma indep_of_ncard_two_of_lines {M : Matroid (Point S)} (hE : M.E = univ)
    (hLines : ∀ L, L ∈ lines R ↔ M.IsFlat L ∧ M.eRk L = 2 ∧ ¬M.Indep L)
    {I : Set (Point S)} (hI : I.ncard = 2) : M.Indep I := by
  classical
  obtain ⟨p, q, hpq, rfl⟩ := ncard_eq_two.mp hI
  by_contra hdep
  have hflat : ∀ L ∈ lines R, M.IsFlat L := fun L hL => ((hLines L).mp hL).1
  have hsub : ∀ {X L : Set (Point S)}, L ∈ lines R → X ⊆ L → M.closure X ⊆ L :=
    fun hL hXL => (M.closure_mono hXL).trans (hflat _ hL).closure.subset
  have avoid : ∀ x : Point S, ∃ i, x ∉ side i := by
    rintro (k | ⟨k, a⟩)
    · exact ⟨k + 1, by rw [inl_mem_side]; fin_cases k <;> decide⟩
    · exact ⟨k + 1, by rw [inr_mem_side]; fin_cases k <;> decide⟩
  have nonloop : ∀ x, M.IsNonloop x := by
    intro x
    by_contra hx
    have hl : M.IsLoop x := (Matroid.not_isNonloop_iff (by simp [hE])).mp hx
    obtain ⟨i, hi⟩ := avoid x
    exact hi (hsub (side_mem_lines i) (empty_subset _) (hl.mem_closure ∅))
  have par : ∀ x y : Point S, x ≠ y → ¬M.Indep {x, y} → y ∈ M.closure {x} := by
    intro x y hxy hd
    rw [(nonloop x).indep.mem_closure_iff_of_notMem (by simpa using hxy.symm),
      Matroid.dep_iff, pair_comm]
    exact ⟨hd, by simp [hE]⟩
  have hq := par p q hpq hdep
  have hon : ∀ L ∈ lines R, p ∈ L → q ∈ L := fun L hL hp =>
    hsub hL (singleton_subset_iff.mpr hp) hq
  rcases p with j | ⟨j, a⟩
  · have h1 := hon _ (side_mem_lines j) (by rw [inl_mem_side]; exact Or.inl rfl)
    have h2 := hon _ (side_mem_lines (j + 2)) (by rw [inl_mem_side]; fin_cases j <;> decide)
    rcases q with k | ⟨k, b⟩
    · rw [inl_mem_side] at h1 h2
      apply hpq
      fin_cases j <;> fin_cases k <;> simp_all
    · rw [inr_mem_side] at h1 h2
      subst h1
      fin_cases k <;> simp at h2
  · have hvne : (Sum.inl (j + 2) : Point S) ≠ Sum.inr (j, a) := by simp
    have hvp : M.Indep {Sum.inl (j + 2), Sum.inr (j, a)} := by
      by_contra hd
      have hp' := par _ _ hvne hd
      have := hsub (side_mem_lines (j + 1))
        (singleton_subset_iff.mpr (by rw [inl_mem_side]; fin_cases j <;> decide)) hp'
      rw [inr_mem_side] at this
      fin_cases j <;> simp at this
    have hpq_sub : ({Sum.inr (j, a), q} : Set (Point S)) ⊆
        M.closure {Sum.inl (j + 2), Sum.inr (j, a)} := by
      refine insert_subset (M.subset_closure _ (by simp [hE]) (by simp)) ?_
      exact singleton_subset_iff.mpr
        (M.closure_mono (singleton_subset_iff.mpr (by simp)) hq)
    have hmem : M.closure {Sum.inl (j + 2), Sum.inr (j, a)} ∈ lines R := by
      refine (hLines _).mpr ⟨M.isFlat_closure _, ?_, fun hind => hdep (hind.subset hpq_sub)⟩
      rw [Matroid.eRk_closure_eq, hvp.eRk_eq_encard, encard_pair hvne]
    obtain ⟨i, hi⟩ := eq_side_of_inl_mem hmem
      (M.subset_closure _ (by simp [hE]) (mem_insert _ _))
    have hpL : (Sum.inr (j, a) : Point S) ∈ side i :=
      hi ▸ M.subset_closure _ (by simp [hE]) (by simp)
    have hvL : (Sum.inl (j + 2) : Point S) ∈ side i :=
      hi ▸ M.subset_closure _ (by simp [hE]) (by simp)
    rw [inr_mem_side] at hpL
    subst hpL
    rw [inl_mem_side] at hvL
    fin_cases j <;> simp at hvL

/-- Let `S` be a finite set of generators and `R` a set of relators of length three such
that distinct listed lines of their generalized Dowling geometry meet in at most one point.
A matroid on all the points of the geometry in which the three vertices form a basis and
whose dependent flats of rank two are exactly the listed lines is the generalized Dowling
geometry.

Source: [Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*
(arXiv v2, Definition 4.3 and the sentence after it, p. 8)][kuhne2020arrangements]. -/
theorem eq_matroid_of_lines {M : Matroid (Point S)} (hE : M.E = univ)
    (hV : M.IsBase vertices)
    (hLines : ∀ L, L ∈ lines R ↔ M.IsFlat L ∧ M.eRk L = 2 ∧ ¬M.Indep L) :
    M = matroid R hR := by
  classical
  have hPair : ∀ I : Set (Point S), I.ncard = 2 → M.Indep I :=
    fun _ hI => indep_of_ncard_two_of_lines hE hLines hI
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

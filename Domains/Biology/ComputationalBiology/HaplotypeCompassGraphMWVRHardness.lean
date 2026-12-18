/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphProblems
public import CSLibExt.Computability.Complexity.Karp.VertexCoverFragments
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete
public import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-!
# SAT reduces to minimum weighted vertex removal on compass graphs

D. Aguiar and S. Istrail, *Haplotype assembly in polyploid genomes and identical by descent
shared tracts*, Bioinformatics 29 (2013), i352–i360,
<https://doi.org/10.1093/bioinformatics/btt213>, Section 3.1, Theorem 1, state that MWVR is
NP-hard and prove it in their supplementary appendix. The reduction proved here is a different
one, from VERTEX COVER:

* A graph `G` on `n` vertices with bound `k ≤ n` becomes the SNP–fragment matrix
  `fragInstance k n b` of `CSLibExt.Computability.Complexity.Karp.VertexCoverFragments`: one SNP
  per vertex, of weight `1`, and for each edge `{i, j}` two fragments that cover exactly `i` and
  `j`, reading `0, 0` and `0, 1`.
* Its compass graph is `G` (`compassGraph_fragMatrix`), and every compass edge has weight
  `1 - 1 = 0` (`weight_fragMatrix`), so no compass edge has a majority-rule phasing.
* Hence a set `L` of SNPs satisfies the MWVR conditions exactly when no compass edge avoids `L`,
  that is, when `L` is a vertex cover of `G` (`isMWVRFeasible_fragMatrix_iff`), and the cost of
  `L` is its size.

So `fragMap` is a polynomial-time many-one reduction from VERTEX COVER to MWVR
(`vertexCoverDec_eq_mwvrDec_fragMap`), and composing it with Karp's reductions
SAT ≤ CLIQUE ≤ INDEPENDENT-SET ≤ VERTEX-COVER gives `satDec_polyManyOneRed_mwvr`.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open Cslib.Complexity.Karp Cslib.Complexity.Karp.VertexCoverFragments
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-! ### Entries of the fragment rows -/

theorem entry_fragRow {n i j : ℕ} (hij : i < j) (hj : j < n) (b : Bool) (p : ℕ) :
    entryOfCode ((fragRow n i j b).getD p 2) =
      if p = i then some false else if p = j then some b else none := by
  rw [fragRow, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hp : p < n
  · rw [List.getElem?_range hp]
    by_cases hpi : p = i
    · simp [hpi, entryOfCode]
    · by_cases hpj : p = j
      · cases b <;> simp [hpj, hij.ne', entryOfCode]
      · simp [hpi, hpj, entryOfCode]
  · have hnone : (List.range n)[p]? = none := List.getElem?_eq_none (by simp; omega)
    rw [hnone]
    simp [entryOfCode, show p ≠ i by omega, show p ≠ j by omega]

/-! ### Compass weights -/

-- The contribution of one row to the compass weight of SNPs `t` and `u`.
@[nolint docBlame]
def rowWeight (ρ : List ℕ) (t u : ℕ) : ℤ :=
  match entryOfCode (ρ.getD t 2), entryOfCode (ρ.getD u 2) with
  | some a, some b => if a = b then 1 else -1
  | _, _ => 0

theorem weight_matrixOf (m K : ℕ) (rows : List (List ℕ)) (t u : Fin m) :
    weight (matrixOf (m, rows, K)) t u = (rows.map fun ρ => rowWeight ρ t u).sum := by
  have hcount : ∀ a b, (pairCount (matrixOf (m, rows, K)) t u a b : ℤ) =
      ∑ r : Fin rows.length,
        if entryOfCode ((rows.get r).getD t 2) = some a ∧
          entryOfCode ((rows.get r).getD u 2) = some b then 1 else 0 := by
    intro a b
    rw [pairCount, Finset.card_filter]
    push_cast
    rfl
  rw [weight, hcount, hcount, hcount, hcount, ← Fin.sum_univ_fun_getElem]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [List.get_eq_getElem, rowWeight]
  rcases entryOfCode (rows[r].getD t 2) with _ | _ | _ <;>
    rcases entryOfCode (rows[r].getD u 2) with _ | _ | _ <;> simp

theorem rowWeight_pair {n i j : ℕ} (hij : i < j) (hj : j < n) {t u : ℕ} (htu : t ≠ u) :
    rowWeight (fragRow n i j false) t u + rowWeight (fragRow n i j true) t u = 0 := by
  have hne : i ≠ j := hij.ne
  simp only [rowWeight, entry_fragRow hij hj]
  by_cases hti : t = i <;> by_cases htj : t = j <;> by_cases hui : u = i <;>
    by_cases huj : u = j <;> simp_all

theorem sum_rowWeight_fragRows (n : ℕ) (bits : List Bool) {t u : ℕ} (htu : t ≠ u) :
    ((fragRows n bits).map fun ρ => rowWeight ρ t u).sum = 0 := by
  have key : ∀ l : List ((ℕ × ℕ) × Bool), (∀ pc ∈ l, pc.1.1 < pc.1.2 ∧ pc.1.2 < n) →
      ((l.flatMap fun pc => if pc.2 then [fragRow n pc.1.1 pc.1.2 false,
        fragRow n pc.1.1 pc.1.2 true] else []).map fun ρ => rowWeight ρ t u).sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons pc l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      obtain ⟨h1, h2⟩ := hl pc List.mem_cons_self
      cases pc.2
      · simp
      · simpa using rowWeight_pair h1 h2 htu
  exact key _ fun pc hpc => (mem_pairs).1 (List.of_mem_zip hpc).1

theorem weight_fragMatrix (k n : ℕ) (bits : List Bool) {t u : Fin n} (htu : t ≠ u) :
    weight (matrixOf (n, fragRows n bits, k)) t u = 0 := by
  rw [weight_matrixOf, sum_rowWeight_fragRows n bits (Fin.val_ne_of_ne htu)]

theorem majorityPhase_fragMatrix (k n : ℕ) (bits : List Bool) {t u : Fin n} (htu : t ≠ u) :
    majorityPhase (matrixOf (n, fragRows n bits, k)) t u = none := by
  simp [majorityPhase, weight_fragMatrix k n bits htu]

/-! ### The compass graph -/

theorem mem_fragRows {n : ℕ} {bits : List Bool} {ρ : List ℕ} :
    ρ ∈ fragRows n bits ↔ ∃ i j, ((i, j), true) ∈ (pairs n).zip bits ∧
      (ρ = fragRow n i j false ∨ ρ = fragRow n i j true) := by
  simp only [fragRows, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨i, j⟩, c⟩, hm, hρ⟩
    cases c
    · simp at hρ
    · exact ⟨i, j, hm, by simpa using hρ⟩
  · rintro ⟨i, j, hm, hρ⟩
    exact ⟨((i, j), true), hm, by simpa using hρ⟩

theorem mem_zip_pairs_iff {n : ℕ} {bits : List Bool} (h : bits.length = (pairs n).length)
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    ((i, j), true) ∈ (pairs n).zip bits ↔ adjBits n bits i j = true := by
  have hmem : (i, j) ∈ pairs n := (mem_pairs).2 ⟨hij, hj⟩
  rw [adjBits_eq_getElem h hij hj]
  constructor
  · intro hm
    obtain ⟨idx, hidx, he⟩ := List.getElem_of_mem hm
    rw [List.getElem_zip] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hp, hb⟩ := he
    have hi : idx < (pairs n).length := by simp at hidx; omega
    have : (pairs n).idxOf (i, j) = idx := by
      rw [← hp]; exact List.Nodup.idxOf_getElem (pairs_nodup n) idx hi
    simp only [this]
    exact hb
  · intro hb
    have hi := List.idxOf_lt_length_of_mem hmem
    have hz : ((pairs n).zip bits)[(pairs n).idxOf (i, j)]'(by simp; omega) = ((i, j), true) := by
      rw [List.getElem_zip]
      simp only [Prod.mk.injEq]
      exact ⟨List.getElem_idxOf hi, hb⟩
    rw [← hz]
    exact List.getElem_mem _

theorem compassGraph_fragMatrix (k n : ℕ) (bits : List Bool) (h : bits.length = (pairs n).length)
    {t u : Fin n} :
    (compassGraph (matrixOf (n, fragRows n bits, k))).Adj t u ↔ (toGraph n bits).Adj t u := by
  have cover : ∀ {i j : ℕ}, i < j → j < n → ∀ (b : Bool) (p : Fin n),
      entryOfCode ((fragRow n i j b).getD p 2) ≠ none ↔ (p : ℕ) = i ∨ (p : ℕ) = j := by
    intro i j hij hj b p
    rw [entry_fragRow hij hj]
    by_cases hpi : (p : ℕ) = i <;> by_cases hpj : (p : ℕ) = j <;> simp [hpi, hpj, hij.ne']
  constructor
  · rintro ⟨htu, r, hrt, hru⟩
    have hmem : (fragRows n bits).get r ∈ fragRows n bits := List.get_mem _ _
    obtain ⟨i, j, hm, hρ⟩ := mem_fragRows.1 hmem
    obtain ⟨hij, hj⟩ := (mem_pairs).1 (List.of_mem_zip hm).1
    have hadj := (mem_zip_pairs_iff h hij hj).1 hm
    change entryOfCode (((fragRows n bits).get r).getD t 2) ≠ none at hrt
    change entryOfCode (((fragRows n bits).get r).getD u 2) ≠ none at hru
    have ht : (t : ℕ) = i ∨ (t : ℕ) = j := by
      rcases hρ with hρ | hρ <;> rw [hρ] at hrt <;> exact (cover hij hj _ t).1 hrt
    have hu : (u : ℕ) = i ∨ (u : ℕ) = j := by
      rcases hρ with hρ | hρ <;> rw [hρ] at hru <;> exact (cover hij hj _ u).1 hru
    have htu' : (t : ℕ) ≠ u := Fin.val_ne_of_ne htu
    refine ⟨htu, ?_⟩
    rcases ht with ht | ht <;> rcases hu with hu | hu
    · omega
    · rw [ht, hu]; exact hadj
    · rw [ht, hu, adjBits_comm]; exact hadj
    · omega
  · rintro ⟨htu, hadj⟩
    have htu' : (t : ℕ) ≠ u := Fin.val_ne_of_ne htu
    refine ⟨htu, ?_⟩
    -- the row `fragRow n i j false` of the pair `{t, u}` covers both
    obtain ⟨i, j, hij, hset⟩ : ∃ i j : ℕ, i < j ∧ (((t : ℕ) = i ∧ (u : ℕ) = j) ∨
        ((t : ℕ) = j ∧ (u : ℕ) = i)) := by
      rcases Nat.lt_or_gt_of_ne htu' with hlt | hgt
      · exact ⟨t, u, hlt, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨u, t, hgt, Or.inr ⟨rfl, rfl⟩⟩
    have hj : j < n := by rcases hset with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    have hadj' : adjBits n bits i j = true := by
      rcases hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hadj
      · rw [← h1, ← h2, adjBits_comm]; exact hadj
    have hm := (mem_zip_pairs_iff h hij hj).2 hadj'
    have hρ : fragRow n i j false ∈ fragRows n bits := mem_fragRows.2 ⟨i, j, hm, Or.inl rfl⟩
    obtain ⟨r, hr⟩ := List.get_of_mem hρ
    refine ⟨r, ?_, ?_⟩
    · change entryOfCode (((fragRows n bits).get r).getD t 2) ≠ none
      rw [hr, cover hij hj]
      rcases hset with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    · change entryOfCode (((fragRows n bits).get r).getD u 2) ≠ none
      rw [hr, cover hij hj]
      rcases hset with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]

/-! ### Feasibility is a vertex cover -/

theorem isMWVRFeasible_fragMatrix_iff (k n : ℕ) (bits : List Bool)
    (h : bits.length = (pairs n).length) :
    IsMWVRFeasible (matrixOf (n, fragRows n bits, k))
        (fun t : Fin n => (List.replicate n 1).getD t 0) k ↔
      ∃ s : Finset (Fin n), s.card ≤ k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  have hw : ∀ L : Finset (Fin n), ∑ t ∈ L, (List.replicate n 1).getD (t : ℕ) 0 = L.card := by
    intro L
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [List.getD_eq_getElem?_getD, t.2]
  constructor
  · rintro ⟨L, hL, ph, hph⟩
    refine ⟨L, (hw L).symm.trans_le hL |>.trans' le_rfl, fun t u hadj => ?_⟩
    by_contra hc
    simp only [Finset.mem_coe, not_or] at hc
    have hA := (compassGraph_fragMatrix k n bits h).2 hadj
    have := hph hc.1 hc.2 hA
    rw [majorityPhase_fragMatrix k n bits hadj.ne] at this
    simp at this
  · rintro ⟨s, hs, hcov⟩
    refine ⟨s, by rw [hw]; exact hs, fun _ => false, fun t u ht hu hA => ?_⟩
    have hG := (compassGraph_fragMatrix k n bits h).1 hA
    rcases hcov hG with hc | hc
    · exact absurd hc ht
    · exact absurd hc hu

/-! ### The reduction from VERTEX COVER -/

theorem mwvrDec_nil : mwvrDec [] = false := rfl

theorem vertexCoverDec_eq_mwvrDec_fragMap (x : List Bool) :
    vertexCoverDec x = mwvrDec (fragMap x) := by
  rcases hd : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hd]
    simp [fragMap, hd, mwvrDec_nil]
  have hx := (decodeKG_eq_some_iff).1 hd
  by_cases hv : k ≤ n ∧ bits.length = (pairs n).length
  · have hf : fragMap x = bitEncode (fragInstance k n bits) := by simp [fragMap, hd, hv]
    have hwf : MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed
        (n, fragRows n bits, k) := by
      intro r hr
      obtain ⟨i, j, -, hρ⟩ := mem_fragRows.1 hr
      rcases hρ with rfl | rfl <;>
      · refine ⟨by simp [fragRow], fun e he => ?_⟩
        simp only [fragRow, List.mem_map, List.mem_range] at he
        obtain ⟨t, -, rfl⟩ := he
        split_ifs <;> omega
    rw [hf, hx, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    have hm : mwvrDec (bitEncode (fragInstance k n bits)) = true ↔
        IsMWVRFeasible (matrixOf (n, fragRows n bits, k))
          (fun t : Fin n => (List.replicate n 1).getD t 0) k := by
      simp only [mwvrDec, bitDecode_bitEncode, decide_eq_true_eq, fragInstance,
        List.length_replicate, true_and, hwf]
    rw [hm, isMWVRFeasible_fragMatrix_iff k n bits hv.2]
    constructor
    · rintro ⟨-, s, hs, hcov⟩
      exact ⟨s, hs.le, hcov⟩
    · rintro ⟨s, hs, hcov⟩
      obtain ⟨s', hss', hcard⟩ := Finset.exists_superset_card_eq hs (by simpa using hv.1)
      exact ⟨hv.2, s', hcard, hcov.subset (by exact_mod_cast hss')⟩
  · have hf : fragMap x = [] := by simp [fragMap, hd, hv]
    rw [hf, mwvrDec_nil, hx]
    rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    rintro ⟨hlen, s, hs, -⟩
    apply hv
    refine ⟨?_, hlen⟩
    have := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    omega

/-- **SAT reduces to MWVR.** The reduction is polynomial-time and preserves the decision on every
bitstring.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 1. -/
theorem satDec_polyManyOneRed_mwvr :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwvrDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
    ⟨fragMap, isPolyTime_fragMap, vertexCoverDec_eq_mwvrDec_fragMap⟩

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

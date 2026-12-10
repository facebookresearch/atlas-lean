/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Combinatorics.Words.DumontThomasRepresentationOrder
import MathlibExt.Combinatorics.Words.DumontThomasRepresentationRange
import MathlibExt.Combinatorics.Words.DumontThomasRightNumeration

/-!
# Characterization of Dumont–Thomas complement representations

For a substitution `η` and a two-sided periodic point `u` of least period `p` whose seed letters
`u (-1)` and `u 0` are growing, a map `f` from `ℤ` to finite words over `ℕ` sends every
integer to its Dumont–Thomas complement representation if and only if `f` is strictly
increasing for the complement radix order, its image is the Dumont–Thomas image language,
and `f 0 = [0]`.
The reverse direction goes through existence and uniqueness of negative representations
(left Dumont–Thomas numeration), whose depth is forced by a length crossing.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, Theorem 8.4 (via Proposition 8.2, Lemma 8.3,
  and Theorems 4.1 and 4.2).
-/

namespace MetaMathlibExt

@[expose] public section

namespace dumontThomasRepIffStrictMonoRangeProof

/-- The complement radix order is irreflexive. -/
private theorem complementRadixLT_irrefl (w : List ℕ) : ¬ ComplementRadixLT w w := by
  simp only [ComplementRadixLT]
  rintro (⟨h1, h0⟩ | ⟨_, _, hlt | ⟨_, hlex⟩⟩ | ⟨_, _, hlt | ⟨_, hlex⟩⟩)
  · rw [h1] at h0; simp at h0
  · omega
  · exact List.lex_irrefl (fun x => lt_irrefl x) w hlex
  · omega
  · exact List.lex_irrefl (fun x => lt_irrefl x) w hlex

/-- The complement radix order is asymmetric. -/
private theorem complementRadixLT_asymm (a b : List ℕ) :
    ComplementRadixLT a b → ComplementRadixLT b a → False := by
  simp only [ComplementRadixLT]
  rintro (⟨ha1, hb0⟩ | ⟨ha0, hb0, hab⟩ | ⟨ha1, hb1, hab⟩)
    (⟨hb1, ha0⟩ | ⟨hb0', ha0', hba⟩ | ⟨hb1', ha1', hba⟩)
  · rw [hb1] at hb0; simp at hb0
  · rw [ha0'] at ha1; simp at ha1
  · rw [hb1'] at hb0; simp at hb0
  · rw [hb1] at hb0; simp at hb0
  · rcases hab with hlt | ⟨_, hlex⟩
    · rcases hba with hlt' | ⟨_, hlex'⟩
      · omega
      · omega
    · rcases hba with hlt' | ⟨_, hlex'⟩
      · omega
      · exact List.lex_asymm (fun h => lt_asymm h) hlex hlex'
  · rw [ha1'] at ha0; simp at ha0
  · rw [ha0] at ha1; simp at ha1
  · rw [ha0'] at ha1; simp at ha1
  · rcases hab with hlt | ⟨_, hlex⟩
    · rcases hba with hlt' | ⟨_, hlex'⟩
      · omega
      · omega
    · rcases hba with hlt' | ⟨_, hlex'⟩
      · omega
      · exact List.lex_asymm (fun h => lt_asymm h) hlex hlex'

/-- Zero has the unique representation `[0]`. -/
private theorem isDumontThomasRep_zero_unique {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (w : List ℕ) (h : IsDumontThomasRep η u p 0 w) : w = [0] := by
  rcases h with (⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨N, _, _, hN, hn, _⟩ | ⟨N, _, _, hN, hn, _⟩)
  · rfl
  · simp at h0
  · exfalso; omega
  · exfalso; omega

/-- Minus one has the unique representation `[1]`. -/
private theorem isDumontThomasRep_neg_one_unique {A : Type*} (η : A → List A)
    (u : ℤ → A) (p : ℕ) (w : List ℕ) (h : IsDumontThomasRep η u p (-1) w) :
    w = [1] := by
  rcases h with (⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨N, _, _, hN, hn, _⟩ | ⟨N, _, _, hN, hn, _⟩)
  · simp at h0
  · rfl
  · exfalso; omega
  · exfalso; omega

/-- A representation word `[0]` determines the integer `0`. -/
private theorem isDumontThomasRep_of_singleton_zero {A : Type*} (η : A → List A)
    (u : ℤ → A) (p : ℕ) (m : ℤ) (h : IsDumontThomasRep η u p m [0]) : m = 0 := by
  rcases h with (⟨hm, _⟩ | ⟨_, hcon⟩ | ⟨N, k, s, _, hn, _, _, _, hpre, hw⟩ |
    ⟨N, k, s, _, _, _, _, _, _, _, hw'⟩)
  · exact hm
  · simp at hcon
  · have hnil : (List.range k).reverse.map (fun j => (s j).1.length) = [] :=
      (congrArg List.tail hw).symm
    have hk0 : k = 0 := by simpa using congrArg List.length hnil
    rw [hk0] at hpre
    have hN0 : N = 0 := by simpa using congrArg List.length hpre
    omega
  · simp at hw'

/-- Every positive integer has a representation. -/
private theorem exists_dumontThomasRep_pos {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N : ℕ) (hN : 1 ≤ N) :
    ∃ w, IsDumontThomasRep η u p N w := by
  obtain ⟨k, s, hprop, -⟩ := dumontThomas_numeration_rightPeriodic η hu.1 (u 0)
    hu.2.2.1 (fun j : ℕ => u j) (by simp) p hu.isTwoSidedPeriodicPoint.one_le
    hu.isTwoSidedPeriodicPoint.2.1 N hN
  obtain ⟨hk, hs, htop, hpre⟩ := hprop
  exact ⟨_, IsDumontThomasRep.of_pos hN hk hs htop hpre⟩

/-- Positive representations are unique. -/
private theorem dumontThomasRep_pos_unique {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N : ℕ) (hN : 1 ≤ N)
    (w w' : List ℕ) (hw : IsDumontThomasRep η u p N w)
    (hw' : IsDumontThomasRep η u p N w') : w = w' := by
  rcases hw with (⟨hn0, _⟩ | ⟨hn1, _⟩ | hpos | hneg)
  · exfalso; omega
  · exfalso; omega
  · rcases hw' with (⟨hn0', _⟩ | ⟨hn1', _⟩ | hpos' | hneg')
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨M, k, s, _, hn, hk, hs, htop, hpre, rfl⟩ := hpos
      obtain ⟨M', k', s', _, hn', hk', hs', htop', hpre', rfl⟩ := hpos'
      have hMN : M = N := by omega
      have hMN' : M' = N := by omega
      rw [hMN] at hpre
      rw [hMN'] at hpre'
      obtain ⟨k₀, s₀, -, huniq⟩ := dumontThomas_numeration_rightPeriodic η hu.1
        (u 0) hu.2.2.1 (fun j : ℕ => u j) (by simp) p
        hu.isTwoSidedPeriodicPoint.one_le hu.isTwoSidedPeriodicPoint.2.1 N hN
      obtain ⟨hkk, hss⟩ := huniq k s ⟨hk, hs, htop, hpre⟩
      obtain ⟨hkk', hss'⟩ := huniq k' s' ⟨hk', hs', htop', hpre'⟩
      rw [hkk, hkk']
      congr 1
      apply List.map_congr_left
      intro j hj
      have hjlt : j < k₀ := List.mem_range.mp (List.mem_reverse.mp hj)
      rw [hss j hjlt, hss' j hjlt]
    · obtain ⟨M', _, _, hM', hn', _⟩ := hneg'
      exfalso; omega
  · obtain ⟨M, _, _, hM, hn, _⟩ := hneg
    exfalso; omega

/-- Non-erasing extensions do not shorten words. -/
private theorem morphExtend_length_ge {A : Type*} (η : A → List A)
    (hη : IsNonErasing η) (w : List A) : w.length ≤ (morphExtend η w).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons c w ih =>
    have hc_len : 0 < (η c).length :=
      List.length_pos_iff.mpr (isNonErasing_iff.mp hη c)
    simp only [show c :: w = [c] ++ w from rfl, morphExtend_append,
      morphExtend_singleton, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Iterates fix the empty word. -/
private theorem morphIterate_nil {A : Type*} (η : A → List A) (j : ℕ) :
    morphIterate η j [] = [] :=
  List.append_right_eq_self.mp (morphIterate_append η j [] []).symm

/-- Length of an iterated flattened image, as a sum. -/
private theorem morphIterate_flatten_length {A : Type*} (η : A → List A) (j : ℕ)
    (L : List (List A)) :
    (morphIterate η j L.flatten).length =
      (L.map fun w => (morphIterate η j w).length).sum := by
  induction L with
  | nil =>
    rw [show ([] : List (List A)).flatten = [] from rfl, morphIterate_nil,
      List.map_nil, List.sum_nil, List.length_nil]
  | cons l L ih =>
    simp only [List.flatten_cons, morphIterate_append, List.length_append,
      List.map_cons, List.sum_cons, ih]

/-- Length of an admissible expansion, as a weighted sum. -/
private theorem expansion_length {A : Type*} (η : A → List A) (k : ℕ)
    (v : ℕ → List A) :
    (((List.range k).reverse.map fun j => morphIterate η j (v j)).flatten).length =
      ∑ j ∈ Finset.range k, (morphIterate η j (v j)).length := by
  rw [List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse_nat,
    ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext i
  simp

/-- Left seed image lengths are monotone. -/
private theorem leftLength_mono {A : Type*} (η : A → List A) (hη : IsNonErasing η)
    (b : A) : Monotone fun j => (morphIterate η j [b]).length := by
  apply monotone_nat_of_le_succ
  intro k
  simpa [morphIterate_succ] using morphExtend_length_ge η hη (morphIterate η k [b])

/-- The left seed image ends with the seed. -/
private theorem leftImage_last {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) :
    (morphIterate η p [u (-1)]).getLast? = some (u (-1)) := by
  have hper := hu.isTwoSidedPeriodicPoint
  have hlen : 0 < (morphIterate η p [u (-1)]).length :=
    List.length_pos_iff.mpr
      (morphIterate_singleton_ne_nil hu.1.isNonErasing p (u (-1)))
  have hword : (List.range 1).reverse.map (fun j : ℕ => u (-1 - (j : ℤ))) =
      [u (-1)] := by simp
  have h0lt : (0 : ℕ) < (morphIterate η p
      ((List.range 1).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length := by
    rw [hword]
    exact hlen
  have h0 := hper.2.2 1 0 h0lt
  have hidxW : (morphIterate η p
      ((List.range 1).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length - 1 - 0 <
      (morphIterate η p
        ((List.range 1).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length := by
    rw [hword]
    omega
  have h0q : (morphIterate η p
      ((List.range 1).reverse.map fun j : ℕ => u (-1 - (j : ℤ))))[(morphIterate η p
        ((List.range 1).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length - 1 - 0]? =
      some (u (-1 - ((0 : ℕ) : ℤ))) := by
    rw [List.getElem?_eq_getElem hidxW]
    exact congrArg some h0
  rw [hword] at h0q
  simp only [Nat.sub_zero] at h0q
  rw [List.getLast?_eq_getElem?, h0q]
  simp

/-- The depth crossing for negative positions. -/
private theorem exists_crossing {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (N : ℕ) (hN : 2 ≤ N) :
    ∃ ℓ, 1 ≤ ℓ ∧ (morphIterate η (p * (ℓ - 1)) [u (-1)]).length < N ∧
      N ≤ (morphIterate η (p * ℓ) [u (-1)]).length := by
  have hgrow := hu.2.2.2
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hgrow N
  have hp : 1 ≤ p := hu.isTwoSidedPeriodicPoint.one_le
  have hmem : ∃ ℓ, N ≤ (morphIterate η (p * ℓ) [u (-1)]).length := by
    refine ⟨K, hK (p * K) ?_⟩
    have hle : 1 * K ≤ p * K := Nat.mul_le_mul_right K hp
    simpa using hle
  have hpos : 1 ≤ Nat.find hmem := by
    by_contra! hcon
    have h0 : Nat.find hmem = 0 := by omega
    have hspec := Nat.find_spec hmem
    rw [h0] at hspec
    simp [morphIterate_zero] at hspec
    omega
  refine ⟨Nat.find hmem, hpos, ?_, Nat.find_spec hmem⟩
  have hlt : Nat.find hmem - 1 < Nat.find hmem := by omega
  have hnot := Nat.find_min hmem hlt
  omega

/-- Splitting a negative expansion into top period and bottom. -/
private theorem neg_expansion_split {A : Type*} (η : A → List A)
    (s : ℕ → List A × A) (k p : ℕ) (hkp : p ≤ k) :
    (((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten).length =
      (morphIterate η (k - p) (((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten)).length +
      (((List.range (k - p)).reverse.map fun j =>
        morphIterate η j (s j).1).flatten).length := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j => (morphIterate η j (s j).1).length) (by omega : k - p ≤ k)
  have hIco : ∑ j ∈ Finset.Ico (k - p) k, (morphIterate η j (s j).1).length =
      (morphIterate η (k - p) (((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten)).length := by
    rw [morphIterate_flatten_length, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range, Finset.sum_Ico_eq_sum_range _ (k - p) k]
    have hsub : k - (k - p) = p := by omega
    rw [hsub, ← Finset.sum_range_reflect
      (fun i => (morphIterate η (k - p + i) (s (k - p + i)).1).length) p]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' : t < p := Finset.mem_range.mp ht
    change (morphIterate η (k - p + (p - 1 - t)) (s (k - p + (p - 1 - t))).1).length =
      (morphIterate η (k - p) (morphIterate η (p - 1 - t) (s (k - 1 - t)).1)).length
    have e1 : k - p + (p - 1 - t) = k - 1 - t := by omega
    rw [e1, ← morphIterate_add, show (p - 1 - t) + (k - p) = k - 1 - t by omega]
  simp only [expansion_length]
  omega

/-- The top period block is a prefix of the period image. -/
private theorem neg_top_prefix {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (k : ℕ) (hkp : p ≤ k) (hp : 1 ≤ p) (s : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1)) :
    ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
        [(s (k - p)).2] <+: morphIterate η p [u (-1)] := by
  have ht : IsLetterAdmissibleSequence η (u (-1)) (fun i => s (k - p + i)) (p - 1) := by
    constructor
    · intro i hi
      change (s (k - p + i)).1 ++ [(s (k - p + i)).2] <+:
        η (s (k - p + (i + 1))).2
      have e : k - p + (i + 1) = (k - p + i) + 1 := by omega
      rw [e]
      exact hs.1 _ (by omega)
    · have e : k - p + (p - 1) = k - 1 := by omega
      change (s (k - p + (p - 1))).1 ++ [(s (k - p + (p - 1))).2] <+:
        η (u (-1))
      rw [e]
      exact hs.2
  have hexp := IsLetterAdmissibleSequence.expansion_prefix η (fun i => s (k - p + i))
    (p - 1) (u (-1)) ht
  have hpp : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rw [hpp] at hexp
  have hord : ((List.range p).reverse.map fun j =>
        morphIterate η j ((fun i => s (k - p + i)) j).1).flatten =
      ((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten := by
    congr 1
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp only [List.getElem_map, List.getElem_reverse, List.length_range,
        List.getElem_range]
      have hip : i < p := by simpa using hi
      have e : k - p + (p - 1 - i) = k - 1 - i := by omega
      rw [e]
  have ht0 : ((fun i => s (k - p + i)) 0).2 = (s (k - p)).2 := rfl
  rw [hord, ht0] at hexp
  exact hexp

/-- Left prefixes of left seed images. (Cf. the private `left_prefix` in
`MathlibExt/Combinatorics/Words/DumontThomasNegativeOffset.lean`; the left seed image
equation it needs is proved inline below.) -/
private theorem left_prefix {A : Type*} {η : A → List A} {u : ℤ → A} {p k : ℕ}
    {m : List A} (hu : IsTwoSidedPeriodicPoint η u p) (hk : p ∣ k)
    (hm : m <+: morphIterate η k [u (-1)]) :
    (List.range m.length).map (fun i : ℕ => u ((i : ℤ) - (morphIterate η k [u (-1)]).length)) =
      m := by
  have himage : morphIterate η k [u (-1)] =
      (List.range (morphIterate η k [u (-1)]).length).reverse.map
        (fun j : ℕ => u (-1 - (j : ℤ))) := by
    clear hm
    obtain ⟨t, rfl⟩ := hk
    induction t with
    | zero => simp [morphIterate_zero, List.range_one]
    | succ t ih =>
      rw [Nat.mul_succ, morphIterate_add, ih]
      apply List.ext_getElem
      · simp
      · intro i hi hj
        let l := morphIterate η p
          ((List.range (morphIterate η (p * t) [u (-1)]).length).reverse.map
            (fun j : ℕ => u (-1 - (j : ℤ))))
        have hidx : l.length - 1 - i < l.length := by dsimp only [l]; omega
        have hback : l.length - 1 - (l.length - 1 - i) = i := by dsimp only [l]; omega
        simpa only [l, hback, List.getElem_map, List.getElem_reverse, List.length_range,
          List.getElem_range] using hu.2.2 _ (l.length - 1 - i) hidx
  have hlen := hm.length_le
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have he := hm.getElem hi
    rw [List.getElem_of_eq himage] at he
    simp only [List.getElem_map, List.getElem_reverse, List.length_range,
      List.getElem_range] at he
    simp only [List.getElem_map, List.getElem_range]
    rw [he]
    congr 1
    omega

/-- The negative head word is a taken prefix. -/
private theorem left_prefix_take {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (k N : ℕ) (hk : p ∣ k) :
    (List.range ((morphIterate η k [u (-1)]).length - N)).map
        (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length)) =
      (morphIterate η k [u (-1)]).take
        ((morphIterate η k [u (-1)]).length - N) := by
  have htake : (morphIterate η k [u (-1)]).take
      ((morphIterate η k [u (-1)]).length - N) <+:
      morphIterate η k [u (-1)] :=
    List.take_prefix _ _
  have h := left_prefix hu.isTwoSidedPeriodicPoint hk htake
  have hlen : ((morphIterate η k [u (-1)]).take
      ((morphIterate η k [u (-1)]).length - N)).length =
      (morphIterate η k [u (-1)]).length - N := by
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
  rw [hlen] at h
  exact h

/-- Every negative integer below `-1` has a representation. -/
private theorem exists_neg_rep {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (N : ℕ) (hN : 2 ≤ N) :
    ∃ w, IsDumontThomasRep η u p (-N : ℤ) w := by
  obtain ⟨ℓ, hℓ1, hcross_lo, hcross_hi⟩ := exists_crossing η u p hu N hN
  set k := p * ℓ with hk_def
  have hp1 : 1 ≤ p := hu.isTwoSidedPeriodicPoint.one_le
  have eℓ : ℓ = (ℓ - 1) + 1 := by omega
  have e2 : p * ℓ = p * (ℓ - 1) + p := by
    nth_rewrite 1 [eℓ]
    rw [Nat.mul_succ]
  have hksub : k - p = p * (ℓ - 1) := by
    rw [hk_def, e2, Nat.add_sub_cancel]
  have hkp : p ≤ k := by
    rw [hk_def, e2]
    omega
  have hNk : N ≤ (morphIterate η k [u (-1)]).length := by
    rw [hk_def]
    exact hcross_hi
  have hcross_lo' : (morphIterate η (k - p) [u (-1)]).length < N := by
    rw [hksub]
    exact hcross_lo
  have hkdvd : p ∣ k := ⟨ℓ, hk_def⟩
  have hk1 : 1 ≤ k := by omega
  have htake := left_prefix_take η u p hu k N hkdvd
  have hproper : (List.range ((morphIterate η k [u (-1)]).length - N)).map
        (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length)) <+:
        morphIterate η k [u (-1)] := by
    rw [htake]
    exact List.take_prefix _ _
  have hlenlt : ((List.range ((morphIterate η k [u (-1)]).length - N)).map
        (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length))).length <
        (morphIterate η k [u (-1)]).length := by
    rw [List.length_map, List.length_range]
    omega
  obtain ⟨s, hsadm, -, hexp⟩ :=
    existsUnique_letterAdmissibleSequence_of_properPrefix η hu.1 k hk1 _ (u (-1))
      hproper hlenlt
  have htop : ((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++ [(s (k - p)).2] ≠
      morphIterate η p [u (-1)] := by
    intro hcon
    have hlast := leftImage_last η u p hu
    have hcon' := congrArg List.getLast? hcon
    rw [hlast] at hcon'
    have hsingle : ((((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten) ++
        [(s (k - p)).2]).getLast? = some ((s (k - p)).2) :=
      List.getLast?_concat
    rw [hsingle] at hcon'
    have hab : (s (k - p)).2 = u (-1) := by simpa using hcon'
    have hsplit := neg_expansion_split η s k p hkp
    have htopimg : (morphIterate η (k - p) (((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten)).length =
        (morphIterate η k [u (-1)]).length -
          (morphIterate η (k - p) [u (-1)]).length := by
      have hcon2 : ((List.range p).map fun t =>
          morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++ [(s (k - p)).2] =
          morphIterate η p [u (-1)] := hcon
      rw [hab] at hcon2
      have himg := congrArg (morphIterate η (k - p)) hcon2
      rw [morphIterate_append] at himg
      have hlen2 := congrArg List.length himg
      simp only [List.length_append] at hlen2
      have hadd : morphIterate η (k - p) (morphIterate η p [u (-1)]) =
          morphIterate η k [u (-1)] := by
        have e : p + (k - p) = k := by omega
        have h := (morphIterate_add η p (k - p) [u (-1)]).symm
        rw [e] at h
        exact h
      rw [hadd] at hlen2
      omega
    have hmLen : (((List.range k).reverse.map fun j =>
        morphIterate η j (s j).1).flatten).length =
        (morphIterate η k [u (-1)]).length - N := by
      rw [← hexp, List.length_map, List.length_range]
    have hmono := leftLength_mono η hu.1.isNonErasing (u (-1)) (by omega : k - p ≤ k)
    omega
  refine ⟨1 :: (List.range k).reverse.map (fun j => (s j).1.length),
    Or.inr (Or.inr (Or.inr ⟨N, k, s, hN, rfl, hkdvd, hNk, hsadm.1, htop, hexp, rfl⟩))⟩

/-- Valid negative depths satisfy the crossing inequality. -/
private theorem neg_valid_crossing {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N k : ℕ)
    (s : ℕ → List A × A) (hN : 2 ≤ N) (hk : p ∣ k)
    (hNk : N ≤ (morphIterate η k [u (-1)]).length)
    (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1))
    (htop : ((List.range p).map fun t =>
      morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++ [(s (k - p)).2] ≠
      morphIterate η p [u (-1)])
    (hpre : (List.range ((morphIterate η k [u (-1)]).length - N)).map
        (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length)) =
      ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) :
    (morphIterate η (k - p) [u (-1)]).length < N := by
  have hp1 : 1 ≤ p := hu.isTwoSidedPeriodicPoint.one_le
  have hkpos : 0 < k := by
    by_contra! hcon
    have hk0 : k = 0 := by omega
    rw [hk0] at hNk
    simp [morphIterate_zero] at hNk
    omega
  have hkp : p ≤ k := Nat.le_of_dvd hkpos hk
  have hprefix := neg_top_prefix η u p k hkp hp1 s hs
  obtain ⟨rest, hrest⟩ := hprefix
  have hrest_ne : rest ≠ [] := by
    intro hnil
    apply htop
    rw [hnil] at hrest
    simpa using hrest
  have hrest_last : rest.getLast? = some (u (-1)) := by
    have hlast := leftImage_last η u p hu
    have happ : (((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++ [(s (k - p)).2] ++
        rest).getLast? = rest.getLast? := by
      rw [List.getLast?_append]
      have hne : rest.getLast? ≠ none := by
        intro hcon2
        exact hrest_ne (List.getLast?_eq_none_iff.mp hcon2)
      cases hget : rest.getLast? with
      | none => exact absurd hget hne
      | some b' => rfl
    have harg := congrArg List.getLast? hrest
    rw [hlast, happ] at harg
    exact harg
  obtain ⟨pre, hpre_eq⟩ := List.getLast?_eq_some_iff.mp hrest_last
  have hrest_ge : (morphIterate η (k - p) [u (-1)]).length ≤
      (morphIterate η (k - p) rest).length := by
    rw [hpre_eq, morphIterate_append]
    simp only [List.length_append]
    omega
  by_contra! hcon
  have hsplit := neg_expansion_split η s k p hkp
  have hmLen : (((List.range k).reverse.map fun j =>
      morphIterate η j (s j).1).flatten).length =
      (morphIterate η k [u (-1)]).length - N := by
    rw [← hpre, List.length_map, List.length_range]
  have hrestLen2 : (morphIterate η (k - p) (((List.range p).map fun t =>
      morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten)).length +
      (morphIterate η (k - p) [(s (k - p)).2]).length +
      (morphIterate η (k - p) rest).length =
      (morphIterate η k [u (-1)]).length := by
    have hlen : (morphIterate η (k - p) (((List.range p).map fun t =>
        morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++ [(s (k - p)).2] ++
        rest)).length = (morphIterate η k [u (-1)]).length := by
      have e : p + (k - p) = k := by omega
      have hadd : morphIterate η (k - p) (morphIterate η p [u (-1)]) =
          morphIterate η k [u (-1)] := by
        have h := (morphIterate_add η p (k - p) [u (-1)]).symm
        rw [e] at h
        exact h
      have h2 : ((List.range p).map fun t =>
          morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++ [(s (k - p)).2] ++
          rest = morphIterate η p [u (-1)] := hrest
      rw [h2, hadd]
    rw [morphIterate_append, morphIterate_append, List.length_append,
      List.length_append] at hlen
    exact hlen
  by_cases hkp_eq : k = p
  · have hk0 : k - p = 0 := by omega
    rw [hk0, morphIterate_zero] at hcon
    simp at hcon
    omega
  · have hkp_lt : p < k := by omega
    have hbot_adm : IsAdmissibleSequence η s (k - p - 1) :=
      fun i hi => hs.1 i (by omega)
    have h33 := admissibleSequence_weightedLength_lt η hu.1 s (k - p - 1) hbot_adm
    have hsub1 : k - p - 1 + 1 = k - p := by omega
    rw [hsub1] at h33
    have hEbot : (((List.range (k - p)).reverse.map fun j =>
        morphIterate η j (s j).1).flatten).length =
        ∑ j ∈ Finset.range (k - p), (morphIterate η j (s j).1).length := by
      simpa using expansion_length η (k - p) (fun j => (s j).1)
    have htop_bot : (s (k - p - 1)).1 ++ [(s (k - p - 1)).2] <+:
        η ((s (k - p)).2) := by
      have h := hs.1 (k - p - 1) (by omega)
      rwa [hsub1] at h
    have hle := (morphIterate_prefix htop_bot η (k - p - 1)).length_le
    have hstep : (morphIterate η (k - p - 1) (η ((s (k - p)).2))).length =
        (morphIterate η (k - p) [(s (k - p)).2]).length := by
      have h := congrArg List.length
        (morphIterate_succ_right η (k - p - 1) [(s (k - p)).2])
      simp only [morphExtend_singleton] at h
      rw [hsub1] at h
      exact h.symm
    omega

/-- The crossing determines the depth. -/
private theorem leftDepth_unique {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (N k k' : ℕ)
    (hk : p ∣ k) (hk' : p ∣ k')
    (hlo : (morphIterate η (k - p) [u (-1)]).length < N)
    (hhi : N ≤ (morphIterate η k [u (-1)]).length)
    (hlo' : (morphIterate η (k' - p) [u (-1)]).length < N)
    (hhi' : N ≤ (morphIterate η k' [u (-1)]).length) : k = k' := by
  have hp0 : 0 < p := by
    have h := hu.isTwoSidedPeriodicPoint.one_le
    omega
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exfalso
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hk'
    have hab : a < b := (Nat.mul_lt_mul_left hp0).mp hlt
    have h1 : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p (by omega)
    have e : p * (a + 1) = p * a + p := Nat.mul_succ p a
    have hge : p * a ≤ p * b - p := by omega
    have hmono : (morphIterate η (p * a) [u (-1)]).length ≤
        (morphIterate η (p * b - p) [u (-1)]).length :=
      leftLength_mono η hu.1.isNonErasing (u (-1)) hge
    omega
  · exact heq
  · exfalso
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hk'
    have hab : b < a := (Nat.mul_lt_mul_left hp0).mp hgt
    have h1 : p * (b + 1) ≤ p * a := Nat.mul_le_mul_left p (by omega)
    have e : p * (b + 1) = p * b + p := Nat.mul_succ p b
    have hge : p * b ≤ p * a - p := by omega
    have hmono : (morphIterate η (p * b) [u (-1)]).length ≤
        (morphIterate η (p * a - p) [u (-1)]).length :=
      leftLength_mono η hu.1.isNonErasing (u (-1)) hge
    omega

/-- Negative representations are unique. -/
private theorem dumontThomasRep_neg_unique {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N : ℕ) (hN : 2 ≤ N)
    (w w' : List ℕ) (hw : IsDumontThomasRep η u p (-N : ℤ) w)
    (hw' : IsDumontThomasRep η u p (-N : ℤ) w') : w = w' := by
  rcases hw with (⟨hn0, _⟩ | ⟨hn1, _⟩ | hpos | hneg)
  · exfalso; omega
  · exfalso; omega
  · obtain ⟨M, _, _, hM, hn, _⟩ := hpos
    exfalso; omega
  · rcases hw' with (⟨hn0', _⟩ | ⟨hn1', _⟩ | hpos' | hneg')
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨M', _, _, hM', hn', _⟩ := hpos'
      exfalso; omega
    · obtain ⟨M, k, s, hM, hn, hk, hNk, hs, htop, hpre, rfl⟩ := hneg
      obtain ⟨M', k', s', hM', hn', hk', hNk', hs', htop', hpre', rfl⟩ := hneg'
      have hMN : M = N := by omega
      have hMN' : M' = N := by omega
      rw [hMN] at hNk hpre
      rw [hMN'] at hNk' hpre'
      have hc1 := neg_valid_crossing η u p hu N k s hN hk hNk hs htop hpre
      have hc2 := neg_valid_crossing η u p hu N k' s' hN hk' hNk' hs' htop' hpre'
      have hkk : k = k' := leftDepth_unique η u p hu N k k' hk hk' hc1 hNk hc2 hNk'
      subst hkk
      have hkpos : 0 < k := by
        by_contra! hcon
        have hk0 : k = 0 := by omega
        rw [hk0] at hNk
        simp [morphIterate_zero] at hNk
        omega
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
      have hsum : ∑ j ∈ Finset.range (k - 1 + 1), (morphIterate η j (s j).1).length =
          ∑ j ∈ Finset.range (k - 1 + 1), (morphIterate η j (s' j).1).length := by
        rw [hsub]
        have e1 := expansion_length η k (fun j => (s j).1)
        have e2 := expansion_length η k (fun j => (s' j).1)
        have hexp_eq : ((List.range k).reverse.map fun j =>
            morphIterate η j (s j).1).flatten =
            ((List.range k).reverse.map fun j =>
              morphIterate η j (s' j).1).flatten := by
          rw [← hpre, ← hpre']
        exact e1.symm.trans ((congrArg List.length hexp_eq).trans e2)
      have hseq := letterAdmissibleSequence_eq_of_weightedLength_eq η hu.1 (k - 1)
        (u (-1)) s s' hs hs' hsum
      congr 1
      apply List.map_congr_left
      intro j hj
      have hjlt : j < k := List.mem_range.mp (List.mem_reverse.mp hj)
      have hle : j ≤ k - 1 := by omega
      have hse := hseq j hle
      rw [hse]

/-- Strictly monotone maps reflect the complement radix order. -/
private theorem mono_reflect_lt (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (a b : ℤ) (h : ComplementRadixLT (f a) (f b)) : a < b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · exfalso
    subst heq
    exact complementRadixLT_irrefl _ h
  · exfalso
    exact complementRadixLT_asymm _ _ (hmono b a hgt) h

/-- Backward direction on nonnegative integers. -/
private theorem backward_pos {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (hrange : Set.range f = dumontThomasLanguage η u p)
    (hf0 : f 0 = [0]) (N : ℕ) :
    IsDumontThomasRep η u p (N : ℤ) (f (N : ℤ)) := by
  refine Nat.strong_induction_on N (fun K IH => ?_)
  by_cases hK0 : K = 0
  · subst hK0
    have e0 : ((0 : ℕ) : ℤ) = 0 := by simp
    rw [e0, hf0]
    exact isDumontThomasRep_zero η u p
  · have hK1 : 1 ≤ K := by omega
    have hmem : f (K : ℤ) ∈ dumontThomasLanguage η u p := by
      rw [← hrange]
      exact ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := (range_dumontThomasRep η u p hu (f (K : ℤ))).mpr hmem
    have hmpos : 0 < m := by
      rcases lt_trichotomy m 0 with hlt | heq | hgt
      · exfalso
        have hz : IsDumontThomasRep η u p 0 (f 0) := by
          rw [hf0]
          exact isDumontThomasRep_zero η u p
        have h1 := dumontThomasRep_strictMono η u p hu m 0 (f (K : ℤ)) (f 0) hm hz
          hlt
        have h2 := hmono 0 (K : ℤ) (by omega : (0 : ℤ) < K)
        exact complementRadixLT_asymm _ _ h1 h2
      · exfalso
        subst heq
        have h1 := isDumontThomasRep_zero_unique η u p (f (K : ℤ)) hm
        have h2 := hmono 0 (K : ℤ) (by omega : (0 : ℤ) < K)
        rw [hf0, h1] at h2
        exact complementRadixLT_irrefl _ h2
      · exact hgt
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) :=
      ⟨m.toNat, (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)).symm⟩
    have hM1 : 1 ≤ M := by omega
    rcases lt_trichotomy M K with hMK | heq | hKM
    · exfalso
      have ihM := IH M hMK
      have heq2 := dumontThomasRep_pos_unique η u p hu M hM1 (f (K : ℤ)) (f (M : ℤ))
        hm ihM
      have hlt2 := hmono (M : ℤ) (K : ℤ) (by omega : (M : ℤ) < K)
      rw [heq2] at hlt2
      exact complementRadixLT_irrefl _ hlt2
    · rw [heq] at hm
      exact hm
    · exfalso
      obtain ⟨w, hw⟩ := exists_dumontThomasRep_pos η u p hu K hK1
      have hwmem : w ∈ dumontThomasLanguage η u p :=
        (range_dumontThomasRep η u p hu w).mp ⟨_, hw⟩
      have hwr : w ∈ Set.range f := by rw [hrange]; exact hwmem
      obtain ⟨j, hj⟩ := hwr
      have hwj : IsDumontThomasRep η u p (K : ℤ) (f j) := by rw [hj]; exact hw
      have hKM' : (K : ℤ) < M := by omega
      have hord := dumontThomasRep_strictMono η u p hu (K : ℤ) (M : ℤ) (f j)
        (f (K : ℤ)) hwj hm hKM'
      have hjlt := mono_reflect_lt f hmono j (K : ℤ) hord
      have hj1 : 1 ≤ j := by
        by_contra! hcon
        rcases lt_trichotomy j 0 with hlt0 | heq0 | hgt0
        · have hz : IsDumontThomasRep η u p 0 (f 0) := by
            rw [hf0]
            exact isDumontThomasRep_zero η u p
          have h0K : (0 : ℤ) < K := by omega
          have h1 := dumontThomasRep_strictMono η u p hu 0 (K : ℤ) (f 0) (f j) hz
            hwj h0K
          have h2 := hmono j 0 hlt0
          exact complementRadixLT_asymm _ _ h1 h2
        · subst heq0
          rw [hf0] at hwj
          have hcon2 := isDumontThomasRep_of_singleton_zero η u p (K : ℤ) hwj
          omega
        · omega
      obtain ⟨J, rfl⟩ : ∃ J : ℕ, j = (J : ℤ) :=
        ⟨j.toNat, (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ j)).symm⟩
      have hJK : J < K := by omega
      have ihJ := IH J hJK
      have hJK' : (J : ℤ) < K := by omega
      have hcon2 := dumontThomasRep_strictMono η u p hu (J : ℤ) (K : ℤ) (f (J : ℤ))
        (f (J : ℤ)) ihJ hwj hJK'
      exact complementRadixLT_irrefl _ hcon2

/-- Backward direction at minus one. -/
private theorem backward_neg_one {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (hrange : Set.range f = dumontThomasLanguage η u p)
    (hf0 : f 0 = [0]) :
    IsDumontThomasRep η u p (-1) (f (-1)) := by
  have hmem : f (-1) ∈ dumontThomasLanguage η u p := by
    rw [← hrange]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := (range_dumontThomasRep η u p hu (f (-1))).mpr hmem
  rcases lt_trichotomy m 0 with hlt | heq | hgt
  · rcases lt_trichotomy m (-1) with hlt' | heq' | hgt'
    · exfalso
      have h1mem : [1] ∈ dumontThomasLanguage η u p :=
        (range_dumontThomasRep η u p hu [1]).mp
          ⟨-1, isDumontThomasRep_neg_one η u p⟩
      have h1r : [1] ∈ Set.range f := by rw [hrange]; exact h1mem
      obtain ⟨j, hj⟩ := h1r
      have hwj : IsDumontThomasRep η u p (-1) (f j) := by
        rw [hj]
        exact isDumontThomasRep_neg_one η u p
      have ho1 := dumontThomasRep_strictMono η u p hu m (-1) (f (-1)) (f j) hm hwj
        hlt'
      have hjge := mono_reflect_lt f hmono (-1) j ho1
      have hz : IsDumontThomasRep η u p 0 (f 0) := by
        rw [hf0]
        exact isDumontThomasRep_zero η u p
      have ho2 := dumontThomasRep_strictMono η u p hu (-1) 0 (f j) (f 0) hwj hz
        (by omega : (-1 : ℤ) < 0)
      have hjlt := mono_reflect_lt f hmono j 0 ho2
      omega
    · rw [heq'] at hm
      exact hm
    · exfalso
      omega
  · exfalso
    subst heq
    have h1 := isDumontThomasRep_zero_unique η u p (f (-1)) hm
    have h2 := hmono (-1) 0 (by omega : (-1 : ℤ) < 0)
    rw [hf0, h1] at h2
    exact complementRadixLT_irrefl _ h2
  · exfalso
    have hz : IsDumontThomasRep η u p 0 (f 0) := by
      rw [hf0]
      exact isDumontThomasRep_zero η u p
    have h1 := dumontThomasRep_strictMono η u p hu 0 m (f 0) (f (-1)) hz hm hgt
    have h2 := hmono (-1) 0 (by omega : (-1 : ℤ) < 0)
    exact complementRadixLT_asymm _ _ h1 h2

/-- Backward direction on negative integers. -/
private theorem backward_neg {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (hu : IsPeriodicPointWithGrowingSeed η u p) (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (hrange : Set.range f = dumontThomasLanguage η u p)
    (hf0 : f 0 = [0]) (N : ℕ) :
    IsDumontThomasRep η u p (-N : ℤ) (f (-N : ℤ)) := by
  refine Nat.strong_induction_on N (fun K IH => ?_)
  by_cases hK0 : K = 0
  · subst hK0
    have e0 : (-((0 : ℕ) : ℤ)) = 0 := by simp
    rw [e0, hf0]
    exact isDumontThomasRep_zero η u p
  · by_cases hK1 : K = 1
    · subst hK1
      simpa using backward_neg_one η u p hu f hmono hrange hf0
    · have hK2 : 2 ≤ K := by omega
      have hmem : f (-K : ℤ) ∈ dumontThomasLanguage η u p := by
        rw [← hrange]
        exact ⟨_, rfl⟩
      obtain ⟨m, hm⟩ := (range_dumontThomasRep η u p hu (f (-K : ℤ))).mpr hmem
      have hmneg : m < 0 := by
        rcases lt_trichotomy m 0 with hlt | heq | hgt
        · exact hlt
        · exfalso
          subst heq
          have h1 := isDumontThomasRep_zero_unique η u p (f (-K : ℤ)) hm
          have h2 := hmono (-K : ℤ) 0 (by omega : (-K : ℤ) < 0)
          rw [hf0, h1] at h2
          exact complementRadixLT_irrefl _ h2
        · exfalso
          have hz : IsDumontThomasRep η u p 0 (f 0) := by
            rw [hf0]
            exact isDumontThomasRep_zero η u p
          have h1 := dumontThomasRep_strictMono η u p hu 0 m (f 0) (f (-K : ℤ)) hz
            hm hgt
          have h2 := hmono (-K : ℤ) 0 (by omega : (-K : ℤ) < 0)
          exact complementRadixLT_asymm _ _ h1 h2
      have hmne : m ≠ -1 := by
        intro heq
        subst heq
        exfalso
        have h1 := isDumontThomasRep_neg_one_unique η u p (f (-K : ℤ)) hm
        have hno := backward_neg_one η u p hu f hmono hrange hf0
        have h2 := isDumontThomasRep_neg_one_unique η u p (f (-1)) hno
        have h3 := hmono (-K : ℤ) (-1) (by omega : (-K : ℤ) < -1)
        rw [h1, h2] at h3
        exact complementRadixLT_irrefl _ h3
      obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = -(M : ℤ) := by
        refine ⟨(-m).toNat, ?_⟩
        have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -m by omega)
        omega
      have hM2 : 2 ≤ M := by omega
      rcases lt_trichotomy M K with hMK | heq | hKM
      · exfalso
        have ihM := IH M hMK
        have heq2 := dumontThomasRep_neg_unique η u p hu M hM2 (f (-K : ℤ))
          (f (-M : ℤ)) hm ihM
        have hlt2 := hmono (-K : ℤ) (-M : ℤ) (by omega : (-K : ℤ) < -M)
        rw [heq2] at hlt2
        exact complementRadixLT_irrefl _ hlt2
      · rw [heq] at hm
        exact hm
      · exfalso
        obtain ⟨w, hw⟩ := exists_neg_rep η u p hu K hK2
        have hwmem : w ∈ dumontThomasLanguage η u p :=
          (range_dumontThomasRep η u p hu w).mp ⟨_, hw⟩
        have hwr : w ∈ Set.range f := by rw [hrange]; exact hwmem
        obtain ⟨j, hj⟩ := hwr
        have hwj : IsDumontThomasRep η u p (-K : ℤ) (f j) := by rw [hj]; exact hw
        have hMK' : (-M : ℤ) < -K := by omega
        have hord := dumontThomasRep_strictMono η u p hu (-M : ℤ) (-K : ℤ)
          (f (-K : ℤ)) (f j) hm hwj hMK'
        have hjgt := mono_reflect_lt f hmono (-K : ℤ) j hord
        have hjneg : j < 0 := by
          by_contra! hcon
          rcases lt_trichotomy j 0 with hlt0 | heq0 | hgt0
          · omega
          · subst heq0
            rw [hf0] at hwj
            have hcon2 := isDumontThomasRep_of_singleton_zero η u p (-K : ℤ) hwj
            omega
          · exfalso
            obtain ⟨J, rfl⟩ : ∃ J : ℕ, j = (J : ℤ) :=
              ⟨j.toNat, (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ j)).symm⟩
            have hposJ := backward_pos η u p hu f hmono hrange hf0 J
            have hltJK : (-K : ℤ) < J := by omega
            have hcon2 := dumontThomasRep_strictMono η u p hu (-K : ℤ) (J : ℤ)
              (f (J : ℤ)) (f (J : ℤ)) hwj hposJ hltJK
            exact complementRadixLT_irrefl _ hcon2
        rcases lt_trichotomy j (-1) with hlt1 | heq1 | hgt1
        · obtain ⟨J, rfl⟩ : ∃ J : ℕ, j = -(J : ℤ) := by
            refine ⟨(-j).toNat, ?_⟩
            have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -j by omega)
            omega
          have hJK : J < K := by omega
          have ihJ := IH J hJK
          have hcon2 := dumontThomasRep_strictMono η u p hu (-K : ℤ) (-J : ℤ)
            (f (-J : ℤ)) (f (-J : ℤ)) hwj ihJ hjgt
          exact complementRadixLT_irrefl _ hcon2
        · subst heq1
          have hno := backward_neg_one η u p hu f hmono hrange hf0
          have hltK1 : (-K : ℤ) < -1 := by omega
          have hcon2 := dumontThomasRep_strictMono η u p hu (-K : ℤ) (-1)
            (f (-1)) (f (-1)) hwj hno hltK1
          exact complementRadixLT_irrefl _ hcon2
        · exfalso
          omega

end dumontThomasRepIffStrictMonoRangeProof

/-- **Characterization of Dumont–Thomas complement representations.** Let $\eta$ be a
substitution on a set $A$ of letters and let $u : \mathbb{Z} \to A$ be a two-sided periodic point
of $\eta$ with least period $p$ whose seed letters $u_{-1}$ and $u_0$ are both growing. Write
$\prec$ for the complement radix order and $L$ for the Dumont–Thomas image language of $\eta$,
$u$ and $p$. Let $f$ be a map from $\mathbb{Z}$ to finite words over $\mathbb{N}$. Then $f(n)$
is the Dumont–Thomas complement representation of $n$ for $\eta$, $u$ and $p$ for every
$n \in \mathbb{Z}$ if and only if $f(n) \prec f(n')$ whenever $n < n'$, the image of $f$ is $L$,
and $f(0)$ is the one-letter word $0$.

The source's version (Labbé and Lepšová, Theorem 8.4) takes $A$ finite, as its alphabets are
finite sets, and $f : \mathbb{Z} \to \{0,1\}\mathcal{D}^*$, the words made of a letter $0$ or $1$
followed by a word over the digit alphabet
$\mathcal{D} = \{0, \dots, \max_{c \in A} |\eta(c)| - 1\}$; the statement above generalizes it to
any set $A$ of letters and to maps $f$ into all finite words over $\mathbb{N}$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Theorem 8.4, https://doi.org/10.5281/zenodo.14340125. -/
public theorem dumontThomasRep_iff_strictMono_range {A : Type*} (η : A → List A)
    (u : ℤ → A) (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (f : ℤ → List ℕ) :
    (∀ n, IsDumontThomasRep η u p n (f n)) ↔
      ((∀ n n', n < n' → ComplementRadixLT (f n) (f n')) ∧
        Set.range f = dumontThomasLanguage η u p ∧ f 0 = [0]) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro n n' h
      exact dumontThomasRep_strictMono η u p hu n n' (f n) (f n') (H n) (H n') h
    · apply Set.ext
      intro w
      constructor
      · rintro ⟨n, rfl⟩
        exact (range_dumontThomasRep η u p hu (f n)).mp ⟨n, H n⟩
      · intro hw
        obtain ⟨m, hm⟩ := (range_dumontThomasRep η u p hu w).mpr hw
        have hfm : f m = w := by
          rcases lt_trichotomy m 0 with hlt | heq | hgt
          · rcases lt_trichotomy m (-1) with hlt' | heq' | hgt'
            · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = -(M : ℤ) := by
                refine ⟨(-m).toNat, ?_⟩
                have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -m by omega)
                omega
              have hM2 : 2 ≤ M := by omega
              exact dumontThomasRepIffStrictMonoRangeProof.dumontThomasRep_neg_unique
                η u p hu M hM2 (f (-M : ℤ)) w (H (-M : ℤ)) hm
            · subst heq'
              have hw1 := dumontThomasRepIffStrictMonoRangeProof.isDumontThomasRep_neg_one_unique
                η u p w hm
              have hf1 := dumontThomasRepIffStrictMonoRangeProof.isDumontThomasRep_neg_one_unique
                η u p (f (-1)) (H (-1))
              rw [hf1, hw1]
            · exfalso
              omega
          · subst heq
            have hw0 := dumontThomasRepIffStrictMonoRangeProof.isDumontThomasRep_zero_unique
              η u p w hm
            have hf0 := dumontThomasRepIffStrictMonoRangeProof.isDumontThomasRep_zero_unique
              η u p (f 0) (H 0)
            rw [hf0, hw0]
          · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) :=
              ⟨m.toNat, (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)).symm⟩
            have hM1 : 1 ≤ M := by omega
            exact dumontThomasRepIffStrictMonoRangeProof.dumontThomasRep_pos_unique η u p hu
              M hM1 (f (M : ℤ)) w (H (M : ℤ)) hm
        exact ⟨m, hfm⟩
    · exact dumontThomasRepIffStrictMonoRangeProof.isDumontThomasRep_zero_unique η u p
        (f 0) (H 0)
  · rintro ⟨hmono, hrange, hf0⟩
    intro n
    rcases lt_trichotomy n 0 with hlt | heq | hgt
    · rcases lt_trichotomy n (-1) with hlt' | heq' | hgt'
      · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = -(N : ℤ) := by
          refine ⟨(-n).toNat, ?_⟩
          have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -n by omega)
          omega
        exact dumontThomasRepIffStrictMonoRangeProof.backward_neg η u p hu f hmono
          hrange hf0 N
      · subst heq'
        exact dumontThomasRepIffStrictMonoRangeProof.backward_neg_one η u p hu f hmono
          hrange hf0
      · exfalso
        omega
    · subst heq
      rw [hf0]
      exact isDumontThomasRep_zero η u p
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = (N : ℤ) :=
        ⟨n.toNat, (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)).symm⟩
      exact dumontThomasRepIffStrictMonoRangeProof.backward_pos η u p hu f hmono hrange
        hf0 N

end

end MetaMathlibExt

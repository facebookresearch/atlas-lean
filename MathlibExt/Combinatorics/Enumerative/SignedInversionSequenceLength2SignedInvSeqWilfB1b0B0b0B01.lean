/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Data.Finset.Max

/-!
# Wilf-equivalence of the three-pattern sets in Lemma 6

The two pattern sets $\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1\}$ and
$\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1\}$ have equally many avoiders at every length. Scanning a
word from left to right, an unbarred entry repeating the minimum barred magnitude seen so far
is exchanged with a barred entry of the maximum barred magnitude seen so far; this yields
mutually inverse bijections `phi` and `psi` between the avoiders of the two sets, hence the
Wilf-equivalence `signedInvSeq_wilf_b1b0_b0b0_b01`.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74.
-/

namespace MetaMathlibExt

namespace signedInvSeq_wilf_b1b0_b0b0_b01

-- The two three-pattern sets: `patterns true` is the left-hand set, `patterns false` the right.
private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩}

-- Each forbidden pattern as an implication on the two entries of a pair.
private def PairOK (b : Bool) (x y : ℕ × Bool) : Prop :=
  (x.2 = true → y.2 = true → x.1 ≤ y.1) ∧
  (x.2 = true → y.2 = b → x.1 ≠ y.1) ∧
  (x.2 = true → y.2 = false → ¬ x.1 < y.1)

private theorem pairOK_iff (b : Bool) (x y : ℕ × Bool) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ patterns b ↔ PairOK b x y := by
  cases b <;> cases hx : x.2 <;> cases hy : y.2 <;>
    simp [patterns, PairOK, hx, hy, SignedPattern2.mk.injEq, compare_lt_iff_lt,
      compare_gt_iff_gt]

-- All pairs ending at position `k` avoid the patterns.
private def Valid (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : Prop :=
  ∀ j, j < k → PairOK b (e j) (e k)

private theorem avoids_iff_valid {n : ℕ} {e : Fin n → ℕ × Bool} {b : Bool} :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ ∀ k, Valid b e k := by
  constructor
  · intro h k j hjk
    rw [← pairOK_iff]
    intro hm
    exact h _ hm ⟨j, k, hjk, rfl, rfl, rfl⟩
  · intro h p hm hc
    obtain ⟨i, j, hij, ho, hs, ht⟩ := hc
    have hpair := h j i hij
    rw [← pairOK_iff] at hpair
    exact hpair (by simpa only [ho, hs, ht] using hm)

-- Magnitudes barred strictly before position `k`.
private def barredVals {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : Finset ℕ :=
  (Finset.univ.filter (fun j => j < k ∧ (e j).2 = true)).image (fun j => (e j).1)

private theorem mem_barredVals {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) (v : ℕ) :
    v ∈ barredVals e k ↔ ∃ j < k, (e j).2 = true ∧ (e j).1 = v := by
  simp only [barredVals, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨hak, hb⟩, hv⟩
    exact ⟨a, hak, hb, hv⟩
  · rintro ⟨a, hak, hb, hv⟩
    exact ⟨a, ⟨hak, hb⟩, hv⟩

private theorem subset_prefix {n : ℕ} (e : Fin n → ℕ × Bool) {j k : Fin n} (hjk : j < k) :
    barredVals e j ⊆ barredVals e k := by
  intro v hv
  obtain ⟨i, hij, hib, hiv⟩ := (mem_barredVals e j v).mp hv
  exact (mem_barredVals e k v).mpr ⟨i, hij.trans hjk, hib, hiv⟩

private theorem nonemptyOfMinNeTop {s : Finset ℕ} (h : s.min ≠ ⊤) : s.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  exact h (by rw [he, Finset.min_empty])

private theorem min_ne_top_of_nonempty {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) : (barredVals e k).min ≠ ⊤ :=
  fun hcon => Finset.nonempty_iff_ne_empty.mp hne (Finset.min_eq_top.mp hcon)

-- Send an unbarred minimum of earlier barred magnitudes to the barred maximum.
private def phi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : ℕ × Bool :=
  if h : (barredVals e k).min = ⊤ then (e k)
  else if (e k) = ((barredVals e k).min' (nonemptyOfMinNeTop h), false) then
    ((barredVals e k).max' (nonemptyOfMinNeTop h), true)
  else (e k)

-- Send a barred maximum of earlier barred magnitudes to the unbarred minimum.
private def psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : ℕ × Bool :=
  if h : (barredVals e k).min = ⊤ then (e k)
  else if (e k) = ((barredVals e k).max' (nonemptyOfMinNeTop h), true) then
    ((barredVals e k).min' (nonemptyOfMinNeTop h), false)
  else (e k)

private theorem phi_of_mintop {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (h : (barredVals e k).min = ⊤) : phi e k = (e k) := by
  simp only [phi, dite_eq_left h]

private theorem psi_of_mintop {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (h : (barredVals e k).min = ⊤) : psi e k = (e k) := by
  simp only [psi, dite_eq_left h]

private theorem phi_of_trigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).min' hne, false)) :
    phi e k = ((barredVals e k).max' hne, true) := by
  simp only [phi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rfl
  · rename_i hcon
    exact absurd h hcon

private theorem psi_of_trigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).max' hne, true)) :
    psi e k = ((barredVals e k).min' hne, false) := by
  simp only [psi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rfl
  · rename_i hcon
    exact absurd h hcon

private theorem phi_self_of_ne {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) ≠ ((barredVals e k).min' hne, false)) : phi e k = (e k) := by
  simp only [phi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rename_i hcon
    exact absurd hcon h
  · rfl

private theorem psi_self_of_ne {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) ≠ ((barredVals e k).max' hne, true)) : psi e k = (e k) := by
  simp only [psi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rename_i hcon
    exact absurd hcon h
  · rfl

private theorem phi_of_barred {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hb : (e k).2 = true) : phi e k = (e k) := by
  by_cases htop : (barredVals e k).min = ⊤
  · exact phi_of_mintop e k htop
  · have hne := nonemptyOfMinNeTop htop
    apply phi_self_of_ne e k hne
    intro hcon
    have h2 := congrArg Prod.snd hcon
    simp [hb] at h2

private theorem psi_of_unbarred {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hb : (e k).2 = false) : psi e k = (e k) := by
  by_cases htop : (barredVals e k).min = ⊤
  · exact psi_of_mintop e k htop
  · have hne := nonemptyOfMinNeTop htop
    apply psi_self_of_ne e k hne
    intro hcon
    have h2 := congrArg Prod.snd hcon
    simp [hb] at h2

private theorem valid_true_iff {n : ℕ} {e : Fin n → ℕ × Bool} {k : Fin n} :
    Valid true e k ↔
      ((e k).2 = true → ∀ v ∈ barredVals e k, v < (e k).1) ∧
      ((e k).2 = false → ∀ v ∈ barredVals e k, (e k).1 ≤ v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hkT v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨h1, h2, h3⟩ := hpair
      have hle := h1 hjb hkT
      have hne := h2 hjb hkT
      rw [← hjv]
      exact lt_of_le_of_ne hle hne
    · intro hkF v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨h1, h2, h3⟩ := hpair
      have hnge := h3 hjb hkF
      rw [← hjv]
      exact not_lt.mp hnge
  · intro h j hjk
    obtain ⟨hT, hF⟩ := h
    simp only [PairOK]
    refine ⟨?_, ?_, ?_⟩
    · intro hjb hkT
      exact (hT hkT _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)).le
    · intro hjb hkT
      exact (hT hkT _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)).ne
    · intro hjb hkF
      exact not_lt.mpr (hF hkF _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩))

private theorem valid_false_iff {n : ℕ} {e : Fin n → ℕ × Bool} {k : Fin n} :
    Valid false e k ↔
      ((e k).2 = true → ∀ v ∈ barredVals e k, v ≤ (e k).1) ∧
      ((e k).2 = false → ∀ v ∈ barredVals e k, (e k).1 < v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hkT v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨h1, h2, h3⟩ := hpair
      have hle := h1 hjb hkT
      rw [← hjv]
      exact hle
    · intro hkF v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨h1, h2, h3⟩ := hpair
      have hne := h2 hjb hkF
      have hnge := h3 hjb hkF
      rw [← hjv]
      exact lt_of_le_of_ne (not_lt.mp hnge) (Ne.symm hne)
  · intro h j hjk
    obtain ⟨hT, hF⟩ := h
    simp only [PairOK]
    refine ⟨?_, ?_, ?_⟩
    · intro hjb hkT
      exact hT hkT _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)
    · intro hjb hkF
      exact ne_of_gt (hF hkF _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩))
    · intro hjb hkF
      exact not_lt.mpr (hF hkF _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)).le

private theorem valid_of_empty {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) (b : Bool)
    (hempty : barredVals e k = ∅) : Valid b e k := by
  intro j hjk
  have hj : (e j).2 ≠ true := by
    intro hjb
    have hmem : (e j).1 ∈ barredVals e k :=
      (mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  simp only [PairOK]
  exact ⟨fun h _ => absurd h hj, fun h _ => absurd h hj, fun h _ => absurd h hj⟩

private theorem min_le_of_subset {n : ℕ} (e : Fin n → ℕ × Bool) {j k : Fin n} (hjk : j < k)
    (hnej : (barredVals e j).Nonempty) (hnek : (barredVals e k).Nonempty) :
    (barredVals e k).min' hnek ≤ (barredVals e j).min' hnej :=
  Finset.min'_subset hnej (subset_prefix e hjk)

private theorem max_le_of_subset {n : ℕ} (e : Fin n → ℕ × Bool) {j k : Fin n} (hjk : j < k)
    (hnej : (barredVals e j).Nonempty) (hnek : (barredVals e k).Nonempty) :
    (barredVals e j).max' hnej ≤ (barredVals e k).max' hnek :=
  Finset.max'_subset hnej (subset_prefix e hjk)

private theorem min_le_max' {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals e k).min' hne ≤ (barredVals e k).max' hne :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

private theorem mem_phi_barred {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) (v : ℕ)
    (hv : v ∈ barredVals (phi e) k) :
    v ∈ barredVals e k ∨
      ∃ j < k, ∃ hne : (barredVals e j).Nonempty,
        (e j) = ((barredVals e j).min' hne, false) ∧ v = (barredVals e j).max' hne := by
  obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals (phi e) k v).mp hv
  by_cases hj : (e j).2 = true
  · left
    have hphi := phi_of_barred e j hj
    rw [hphi] at hjv
    exact (mem_barredVals e k v).mpr ⟨j, hjk, hj, hjv⟩
  · right
    have hne : (barredVals e j).Nonempty := by
      by_cases htop : (barredVals e j).min = ⊤
      · have hphi := phi_of_mintop e j htop
        rw [hphi] at hjb
        exact absurd hjb hj
      · exact nonemptyOfMinNeTop htop
    by_cases htrig : (e j) = ((barredVals e j).min' hne, false)
    · have hmax : (phi e j).1 = (barredVals e j).max' hne :=
        congrArg Prod.fst (phi_of_trigger e j hne htrig)
      exact ⟨j, hjk, hne, htrig, hjv.symm.trans hmax⟩
    · have hphi := phi_self_of_ne e j hne htrig
      rw [hphi] at hjb
      exact absurd hjb hj

private theorem nonempty_phi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) : (barredVals (phi e) k).Nonempty := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
  have hphi : phi e j = (e j) := phi_of_barred e j hjb
  refine ⟨(e j).1, (mem_barredVals (phi e) k _).mpr ⟨j, hjk, ?_, ?_⟩⟩
  · rw [hphi]
    exact hjb
  · rw [hphi]

private theorem min_phi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals (phi e) k).min' (nonempty_phi e k hne) =
      (barredVals e k).min' hne := by
  apply le_antisymm
  · apply Finset.min'_le
    have hmem := Finset.min'_mem (barredVals e k) hne
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k _).mp hmem
    have hphi := phi_of_barred e j hjb
    refine (mem_barredVals (phi e) k _).mpr ⟨j, hjk, ?_, ?_⟩
    · rw [hphi]
      exact hjb
    · rw [hphi]
      exact hjv
  · have hmem := Finset.min'_mem (barredVals (phi e) k) (nonempty_phi e k hne)
    rcases mem_phi_barred e k _ hmem with hold | ⟨j, hjk, hnej, htrig, hv⟩
    · exact Finset.min'_le _ _ hold
    · rw [hv]
      exact (min_le_of_subset e hjk hnej hne).trans (min_le_max' e j hnej)

private theorem max_phi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals (phi e) k).max' (nonempty_phi e k hne) =
      (barredVals e k).max' hne := by
  apply le_antisymm
  · have hmem := Finset.max'_mem (barredVals (phi e) k) (nonempty_phi e k hne)
    rcases mem_phi_barred e k _ hmem with hold | ⟨j, hjk, hnej, htrig, hv⟩
    · exact Finset.le_max' _ _ hold
    · rw [hv]
      exact max_le_of_subset e hjk hnej hne
  · apply Finset.le_max'
    have hmem := Finset.max'_mem (barredVals e k) hne
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k _).mp hmem
    have hphi := phi_of_barred e j hjb
    refine (mem_barredVals (phi e) k _).mpr ⟨j, hjk, ?_, ?_⟩
    · rw [hphi]
      exact hjb
    · rw [hphi]
      exact hjv

private theorem subset_barredVals_psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) :
    barredVals (psi e) k ⊆ barredVals e k := by
  intro v hv
  obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals (psi e) k v).mp hv
  have hj : (e j).2 = true := by
    cases hj2 : (e j).2
    · have hpsi := psi_of_unbarred e j hj2
      rw [hpsi, hj2] at hjb
      exact absurd hjb Bool.false_ne_true
    · rfl
  have hpsi : psi e j = (e j) := by
    by_cases htop : (barredVals e j).min = ⊤
    · exact psi_of_mintop e j htop
    · have hnej := nonemptyOfMinNeTop htop
      by_cases htrig : (e j) = ((barredVals e j).max' hnej, true)
      · have hpsitrig := psi_of_trigger e j hnej htrig
        simp only [hpsitrig] at hjb
        exact absurd hjb Bool.false_ne_true
      · exact psi_self_of_ne e j hnej htrig
  have hjv' : (e j).1 = v := by rw [← hpsi]; exact hjv
  exact (mem_barredVals e k v).mpr ⟨j, hjk, hj, hjv'⟩

private theorem psi_keeps_min {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals e k).min' hne ∈ barredVals (psi e) k := by
  set m := (barredVals e k).min' hne with hm
  have hmem : m ∈ barredVals e k := Finset.min'_mem _ _
  set S : Finset (Fin n) :=
    Finset.univ.filter (fun j => j < k ∧ (e j).2 = true ∧ (e j).1 = m) with hS
  have hneS : S.Nonempty := by
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k m).mp hmem
    refine ⟨j, ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjk, hjb, hjv⟩
  set j₀ := S.min' hneS with hj₀
  have hj₀mem : j₀ ∈ S := Finset.min'_mem _ _
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀mem
  obtain ⟨hj₀k, hj₀b, hj₀v⟩ := hj₀mem
  have hkeep : psi e j₀ = (e j₀) := by
    by_cases htop : (barredVals e j₀).min = ⊤
    · exact psi_of_mintop e j₀ htop
    · have hnej₀ := nonemptyOfMinNeTop htop
      apply psi_self_of_ne e j₀ hnej₀
      intro hcon
      have hval : m = (barredVals e j₀).max' hnej₀ :=
        hj₀v.symm.trans (congrArg Prod.fst hcon)
      have hmaxmem := Finset.max'_mem (barredVals e j₀) hnej₀
      obtain ⟨j, hjj₀, hjb, hjv⟩ := (mem_barredVals e j₀ _).mp hmaxmem
      have hjS : j ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjj₀.trans hj₀k, hjb, hjv.trans hval.symm⟩
      have hle : j₀ ≤ j := Finset.min'_le _ _ hjS
      exact absurd hle (not_le_of_gt hjj₀)
  refine (mem_barredVals (psi e) k m).mpr ⟨j₀, hj₀k, ?_, ?_⟩
  · rw [hkeep]
    exact hj₀b
  · rw [hkeep]
    exact hj₀v

private theorem psi_keeps_max {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals e k).max' hne ∈ barredVals (psi e) k := by
  set M := (barredVals e k).max' hne with hM
  have hmem : M ∈ barredVals e k := Finset.max'_mem _ _
  set S : Finset (Fin n) :=
    Finset.univ.filter (fun j => j < k ∧ (e j).2 = true ∧ (e j).1 = M) with hS
  have hneS : S.Nonempty := by
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k M).mp hmem
    refine ⟨j, ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjk, hjb, hjv⟩
  set j₀ := S.min' hneS with hj₀
  have hj₀mem : j₀ ∈ S := Finset.min'_mem _ _
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀mem
  obtain ⟨hj₀k, hj₀b, hj₀v⟩ := hj₀mem
  have hkeep : psi e j₀ = (e j₀) := by
    by_cases htop : (barredVals e j₀).min = ⊤
    · exact psi_of_mintop e j₀ htop
    · have hnej₀ := nonemptyOfMinNeTop htop
      apply psi_self_of_ne e j₀ hnej₀
      intro hcon
      have hval : M = (barredVals e j₀).max' hnej₀ :=
        hj₀v.symm.trans (congrArg Prod.fst hcon)
      have hmaxmem := Finset.max'_mem (barredVals e j₀) hnej₀
      obtain ⟨j, hjj₀, hjb, hjv⟩ := (mem_barredVals e j₀ _).mp hmaxmem
      have hjS : j ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjj₀.trans hj₀k, hjb, hjv.trans hval.symm⟩
      have hle : j₀ ≤ j := Finset.min'_le _ _ hjS
      exact absurd hle (not_le_of_gt hjj₀)
  refine (mem_barredVals (psi e) k M).mpr ⟨j₀, hj₀k, ?_, ?_⟩
  · rw [hkeep]
    exact hj₀b
  · rw [hkeep]
    exact hj₀v

private theorem nonempty_psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) : (barredVals (psi e) k).Nonempty :=
  ⟨_, psi_keeps_min e k hne⟩

private theorem min_psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals (psi e) k).min' (nonempty_psi e k hne) =
      (barredVals e k).min' hne := by
  apply le_antisymm
  · apply Finset.min'_le
    exact psi_keeps_min e k hne
  · apply Finset.min'_le
    exact subset_barredVals_psi e k (Finset.min'_mem _ _)

private theorem max_psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) :
    (barredVals (psi e) k).max' (nonempty_psi e k hne) =
      (barredVals e k).max' hne := by
  apply le_antisymm
  · apply Finset.le_max'
    exact subset_barredVals_psi e k (Finset.max'_mem _ _)
  · apply Finset.le_max'
    exact psi_keeps_max e k hne

private theorem barredVals_phi_of_empty {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hempty : barredVals e k = ∅) : barredVals (phi e) k = ∅ := by
  have hfix : ∀ j < k, phi e j = (e j) := by
    intro j hjk
    apply phi_of_mintop
    have hsub : barredVals e j ⊆ barredVals e k := subset_prefix e hjk
    rw [hempty] at hsub
    have hemptyj : barredVals e j = ∅ := Finset.subset_empty.mp hsub
    rw [hemptyj, Finset.min_empty]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals (phi e) k v).mp hv
  rw [hfix j hjk] at hjb hjv
  have hmem : (e j).1 ∈ barredVals e k :=
    (mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

private theorem barredVals_psi_of_empty {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hempty : barredVals e k = ∅) : barredVals (psi e) k = ∅ := by
  have hfix : ∀ j < k, psi e j = (e j) := by
    intro j hjk
    apply psi_of_mintop
    have hsub : barredVals e j ⊆ barredVals e k := subset_prefix e hjk
    rw [hempty] at hsub
    have hemptyj : barredVals e j = ∅ := Finset.subset_empty.mp hsub
    rw [hemptyj, Finset.min_empty]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals (psi e) k v).mp hv
  rw [hfix j hjk] at hjb hjv
  have hmem : (e j).1 ∈ barredVals e k :=
    (mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

private theorem valid_true_of_trigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).min' hne, false)) : Valid true e k := by
  rw [valid_true_iff]
  constructor
  · intro hkT
    rw [h] at hkT
    simp at hkT
  · intro hkF v hv
    have h1 : (e k).1 = (barredVals e k).min' hne := congrArg Prod.fst h
    rw [h1]
    exact Finset.min'_le _ _ hv

private theorem not_valid_false_of_trigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).min' hne, false)) : ¬ Valid false e k := by
  intro hvalid
  rw [valid_false_iff] at hvalid
  obtain ⟨hT, hF⟩ := hvalid
  have hkF : (e k).2 = false := congrArg Prod.snd h
  have h1 : (e k).1 = (barredVals e k).min' hne := congrArg Prod.fst h
  have hmem := Finset.min'_mem (barredVals e k) hne
  have hlt := hF hkF _ hmem
  rw [h1] at hlt
  exact lt_irrefl _ hlt

private theorem valid_false_of_cotrigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).max' hne, true)) : Valid false e k := by
  rw [valid_false_iff]
  constructor
  · intro hkT v hv
    have h1 : (e k).1 = (barredVals e k).max' hne := congrArg Prod.fst h
    rw [h1]
    exact Finset.le_max' _ _ hv
  · intro hkF
    rw [h] at hkF
    simp at hkF

private theorem not_valid_true_of_cotrigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).max' hne, true)) : ¬ Valid true e k := by
  intro hvalid
  rw [valid_true_iff] at hvalid
  obtain ⟨hT, hF⟩ := hvalid
  have hkT : (e k).2 = true := congrArg Prod.snd h
  have h1 : (e k).1 = (barredVals e k).max' hne := congrArg Prod.fst h
  have hmem := Finset.max'_mem (barredVals e k) hne
  have hlt := hT hkT _ hmem
  rw [h1] at hlt
  exact lt_irrefl _ hlt

private theorem phi_valid {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hvalid : Valid true e k) : Valid false (phi e) k := by
  by_cases htop : (barredVals e k).min = ⊤
  · exact valid_of_empty _ _ _ (barredVals_phi_of_empty e k (Finset.min_eq_top.mp htop))
  · have hne := nonemptyOfMinNeTop htop
    by_cases htrig : (e k) = ((barredVals e k).min' hne, false)
    · have hphi := phi_of_trigger e k hne htrig
      have hne_phi := nonempty_phi e k hne
      have hmax := max_phi e k hne
      have htrig_phi : (phi e) k = ((barredVals (phi e) k).max' hne_phi, true) := by
        rw [hphi, hmax]
      exact valid_false_of_cotrigger (phi e) k hne_phi htrig_phi
    · have hphi := phi_self_of_ne e k hne htrig
      rw [valid_false_iff]
      rw [valid_true_iff] at hvalid
      obtain ⟨hT, hF⟩ := hvalid
      constructor
      · intro hkT v hv
        rw [hphi] at hkT ⊢
        rcases mem_phi_barred e k v hv with hold | ⟨j, hjk, hnej, htrigj, hvj⟩
        · exact (hT hkT v hold).le
        · rw [hvj]
          have hle : (barredVals e j).max' hnej ≤ (barredVals e k).max' hne :=
            max_le_of_subset e hjk hnej hne
          have hlt := hT hkT _ (Finset.max'_mem _ hne)
          exact (hle.trans_lt hlt).le
      · intro hkF v hv
        rw [hphi] at hkF ⊢
        rcases mem_phi_barred e k v hv with hold | ⟨j, hjk, hnej, htrigj, hvj⟩
        · have hle := hF hkF v hold
          have hne' : (e k).1 ≠ v := by
            intro hcon
            apply htrig
            have hmem := Finset.min'_mem (barredVals e k) hne
            have hle_min := hF hkF _ hmem
            have hge : (barredVals e k).min' hne ≤ (e k).1 := by
              rw [hcon]
              exact Finset.min'_le _ _ hold
            have heq : (e k).1 = (barredVals e k).min' hne :=
              le_antisymm hle_min hge
            exact Prod.ext heq hkF
          exact lt_of_le_of_ne hle hne'
        · rw [hvj]
          have hge : (barredVals e k).min' hne ≤ (barredVals e j).max' hnej :=
            (min_le_of_subset e hjk hnej hne).trans (min_le_max' e j hnej)
          have hle : (e k).1 ≤ (barredVals e j).max' hnej :=
            (hF hkF _ (Finset.min'_mem _ _)).trans hge
          have hne' : (e k).1 ≠ (barredVals e j).max' hnej := by
            intro hcon
            apply htrig
            have hmem := Finset.min'_mem (barredVals e k) hne
            have hle_min := hF hkF _ hmem
            have hge' : (barredVals e k).min' hne ≤ (e k).1 := by
              rw [hcon]
              exact hge
            have heq : (e k).1 = (barredVals e k).min' hne :=
              le_antisymm hle_min hge'
            exact Prod.ext heq hkF
          exact lt_of_le_of_ne hle hne'

private theorem psi_valid {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hvalid : Valid false e k) : Valid true (psi e) k := by
  by_cases htop : (barredVals e k).min = ⊤
  · exact valid_of_empty _ _ _ (barredVals_psi_of_empty e k (Finset.min_eq_top.mp htop))
  · have hne := nonemptyOfMinNeTop htop
    by_cases htrig : (e k) = ((barredVals e k).max' hne, true)
    · have hpsi := psi_of_trigger e k hne htrig
      have hne_psi := nonempty_psi e k hne
      have hmin := min_psi e k hne
      have htrig_psi : (psi e) k = ((barredVals (psi e) k).min' hne_psi, false) := by
        rw [hpsi, hmin]
      exact valid_true_of_trigger (psi e) k hne_psi htrig_psi
    · have hpsi := psi_self_of_ne e k hne htrig
      rw [valid_true_iff]
      rw [valid_false_iff] at hvalid
      obtain ⟨hT, hF⟩ := hvalid
      constructor
      · intro hkT v hv
        rw [hpsi] at hkT ⊢
        have hold : v ∈ barredVals e k := subset_barredVals_psi e k hv
        have hle := hT hkT v hold
        have hne' : v ≠ (e k).1 := by
          intro hcon
          apply htrig
          have hmem := Finset.max'_mem (barredVals e k) hne
          have hge_max := hT hkT _ hmem
          have hle' : (e k).1 ≤ (barredVals e k).max' hne := by
            rw [← hcon]
            exact Finset.le_max' _ _ hold
          have heq : (e k).1 = (barredVals e k).max' hne := le_antisymm hle' hge_max
          exact Prod.ext heq hkT
        exact lt_of_le_of_ne hle hne'
      · intro hkF v hv
        rw [hpsi] at hkF ⊢
        have hold : v ∈ barredVals e k := subset_barredVals_psi e k hv
        exact (hF hkF v hold).le

private theorem psi_phi {n : ℕ} (e : Fin n → ℕ × Bool)
    (hvalid : ∀ k, Valid true e k) : psi (phi e) = e := by
  funext k
  by_cases htop : (barredVals e k).min = ⊤
  · have hphi := phi_of_mintop e k htop
    have hempty_phi := barredVals_phi_of_empty e k (Finset.min_eq_top.mp htop)
    have htop_phi : (barredVals (phi e) k).min = ⊤ := by
      rw [hempty_phi, Finset.min_empty]
    have hpsi := psi_of_mintop (phi e) k htop_phi
    rw [hpsi, hphi]
  · have hne := nonemptyOfMinNeTop htop
    have hne_phi := nonempty_phi e k hne
    have hmin := min_phi e k hne
    have hmax := max_phi e k hne
    by_cases htrig : (e k) = ((barredVals e k).min' hne, false)
    · have hphi := phi_of_trigger e k hne htrig
      have htrig_psi : (phi e) k = ((barredVals (phi e) k).max' hne_phi, true) := by
        rw [hphi, hmax]
      have hpsi := psi_of_trigger (phi e) k hne_phi htrig_psi
      rw [hpsi, hmin]
      exact htrig.symm
    · have hphi := phi_self_of_ne e k hne htrig
      have hvalidk := hvalid k
      have hnotrig : (phi e) k ≠ ((barredVals (phi e) k).max' hne_phi, true) := by
        rw [hphi, hmax]
        intro hcon
        exact not_valid_true_of_cotrigger e k hne hcon hvalidk
      have hpsi := psi_self_of_ne (phi e) k hne_phi hnotrig
      rw [hpsi, hphi]

private theorem phi_psi {n : ℕ} (e : Fin n → ℕ × Bool)
    (hvalid : ∀ k, Valid false e k) : phi (psi e) = e := by
  funext k
  by_cases htop : (barredVals e k).min = ⊤
  · have hpsi := psi_of_mintop e k htop
    have hempty_psi := barredVals_psi_of_empty e k (Finset.min_eq_top.mp htop)
    have htop_psi : (barredVals (psi e) k).min = ⊤ := by
      rw [hempty_psi, Finset.min_empty]
    have hphi := phi_of_mintop (psi e) k htop_psi
    rw [hphi, hpsi]
  · have hne := nonemptyOfMinNeTop htop
    have hne_psi := nonempty_psi e k hne
    have hmin := min_psi e k hne
    have hmax := max_psi e k hne
    by_cases htrig : (e k) = ((barredVals e k).max' hne, true)
    · have hpsi := psi_of_trigger e k hne htrig
      have htrig_phi : (psi e) k = ((barredVals (psi e) k).min' hne_psi, false) := by
        rw [hpsi, hmin]
      have hphi := phi_of_trigger (psi e) k hne_psi htrig_phi
      rw [hphi, hmax]
      exact htrig.symm
    · have hpsi := psi_self_of_ne e k hne htrig
      have hvalidk := hvalid k
      have hnotrig : (psi e) k ≠ ((barredVals (psi e) k).min' hne_psi, false) := by
        rw [hpsi, hmin]
        intro hcon
        exact not_valid_false_of_trigger e k hne hcon hvalidk
      have hphi := phi_self_of_ne (psi e) k hne_psi hnotrig
      rw [hphi, hpsi]

private theorem phi_bound {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hbound : ∀ i, (e i).1 ≤ i) : ((phi e) k).1 ≤ k := by
  by_cases htop : (barredVals e k).min = ⊤
  · rw [phi_of_mintop e k htop]
    exact hbound k
  · have hne := nonemptyOfMinNeTop htop
    by_cases htrig : (e k) = ((barredVals e k).min' hne, false)
    · rw [phi_of_trigger e k hne htrig]
      have hmem := Finset.max'_mem (barredVals e k) hne
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k _).mp hmem
      have hjk' : (j : ℕ) < (k : ℕ) := hjk
      have hred : (((barredVals e k).max' hne, true)).1 =
        (barredVals e k).max' hne := rfl
      rw [hred, ← hjv]
      exact le_trans (hbound j) (le_of_lt hjk')
    · rw [phi_self_of_ne e k hne htrig]
      exact hbound k

private theorem psi_bound {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hbound : ∀ i, (e i).1 ≤ i) : ((psi e) k).1 ≤ k := by
  by_cases htop : (barredVals e k).min = ⊤
  · rw [psi_of_mintop e k htop]
    exact hbound k
  · have hne := nonemptyOfMinNeTop htop
    by_cases htrig : (e k) = ((barredVals e k).max' hne, true)
    · rw [psi_of_trigger e k hne htrig]
      have hmem := Finset.min'_mem (barredVals e k) hne
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k _).mp hmem
      have hjk' : (j : ℕ) < (k : ℕ) := hjk
      have hred : (((barredVals e k).min' hne, false)).1 =
        (barredVals e k).min' hne := rfl
      rw [hred, ← hjv]
      exact le_trans (hbound j) (le_of_lt hjk')
    · rw [psi_self_of_ne e k hne htrig]
      exact hbound k

private theorem avoids_phi {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ patterns true, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ patterns false, ¬ SignedInvSeqContains (phi e) p := by
  rw [avoids_iff_valid]
  intro k
  exact phi_valid e k ((avoids_iff_valid.mp h) k)

private theorem avoids_psi {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ patterns false, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ patterns true, ¬ SignedInvSeqContains (psi e) p := by
  rw [avoids_iff_valid]
  intro k
  exact psi_valid e k ((avoids_iff_valid.mp h) k)

private theorem count_eq :
    signedInvAvoidCount (patterns true) = signedInvAvoidCount (patterns false) := by
  funext n
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨phi e.val, fun i => phi_bound e.val i e.property.1,
      avoids_phi e.val e.property.2⟩
    invFun := fun e => ⟨psi e.val, fun i => psi_bound e.val i e.property.1,
      avoids_psi e.val e.property.2⟩
    left_inv := fun e => Subtype.ext (psi_phi e.val (avoids_iff_valid.mp e.property.2))
    right_inv := fun e => Subtype.ext (phi_psi e.val (avoids_iff_valid.mp e.property.2)) }

end signedInvSeq_wilf_b1b0_b0b0_b01

open signedInvSeq_wilf_b1b0_b0b0_b01 in
/-- **Mansour–Safadi Lemma 6.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Then for every $n \ge 0$,
$|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1\})| =
|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1\})|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 6 (`integers-2026-A74-lem-6`). -/
public theorem signedInvSeq_wilf_b1b0_b0b0_b01 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} := by
  have h1 : patterns true = {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩} := rfl
  have h2 : patterns false = {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} := rfl
  rw [← h1, ← h2]
  exact count_eq

end MetaMathlibExt

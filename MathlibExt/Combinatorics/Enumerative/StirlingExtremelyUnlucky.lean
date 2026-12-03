/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement

/-!
# Counting extremely unlucky Stirling permutations

For positive order `n`, there are `(n - 1)!` Stirling permutations in which only the first car
parks in its preferred spot. The proof removes the adjacent pair of largest letters and records
its position. The lucky-set characterization shows that this pair must follow the first `n`
letters, and that every such insertion into an extremely unlucky word of order `n - 1` is valid
when `2 ≤ n`.

## References

* Laura Colmenarejo, Jennifer Elder, Kimberly J. Harry, Dorian Smith, Aleyah Dawkins,
  Pamela E. Harris, Selvi Kara, and Bridget Eileen Tenner,
  *On the Lucky and Displacement Statistics of Stirling Permutations*,
  Journal of Integer Sequences 27 (2024), Article 24.6.7, pp. 1–24,
  Theorem 13 (pp. 7–8), using Corollary 11 (p. 7).
-/

namespace MetaMathlibExt

-- The order-preserving map from the shorter word skips the two insertion indices.
private def pairSkip {n : ℕ} (k : ℕ) (i : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  ⟨if i.val < k then i.val else i.val + 2, by have := i.isLt; split <;> omega⟩

private theorem pairSkip_strictMono {n k : ℕ} : StrictMono (@pairSkip n k) := by
  intro i j hij
  simp only [Fin.lt_def, pairSkip] at hij ⊢
  split <;> split <;> omega

private theorem pairSkip_of_lt {n k : ℕ} (i : Fin (2 * n)) (h : i.val < k) :
    (pairSkip k i).val = i.val := by simp [pairSkip, h]

private theorem pairIndex_cases {n k : ℕ} (hk : k ≤ 2 * n) (j : Fin (2 * (n + 1))) :
    j.val = k ∨ j.val = k + 1 ∨ ∃ i : Fin (2 * n), pairSkip k i = j := by
  have hj := j.isLt
  by_cases h : j.val < k
  · exact Or.inr (Or.inr ⟨⟨j.val, by omega⟩, Fin.ext (by simp [pairSkip, h])⟩)
  by_cases h' : k + 2 ≤ j.val
  · right; right
    refine ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
    simp only [pairSkip, Fin.val_mk, ite_eq_right (show ¬j.val - 2 < k by omega)]
    omega
  omega

private theorem pairSkip_avoids {n k : ℕ} (i : Fin (2 * n)) :
    (pairSkip k i).val ≠ k ∧ (pairSkip k i).val ≠ k + 1 := by
  simp only [pairSkip, Fin.val_mk]
  split <;> omega

private def insertPair {n : ℕ} (k : ℕ) (hk : k ≤ 2 * n) (u : Fin (2 * n) → ℕ)
    (j : Fin (2 * (n + 1))) : ℕ :=
  if h : j.val < k then u ⟨j.val, h.trans_le hk⟩
  else if h' : k + 2 ≤ j.val then u ⟨j.val - 2, by have := j.isLt; omega⟩
  else n + 1

private theorem insertPair_at {n k : ℕ} {hk : k ≤ 2 * n} (u : Fin (2 * n) → ℕ)
    (j : Fin (2 * (n + 1))) (hj : j.val = k ∨ j.val = k + 1) :
    insertPair k hk u j = n + 1 := by
  rw [insertPair, dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem insertPair_skip {n k : ℕ} {hk : k ≤ 2 * n} (u : Fin (2 * n) → ℕ)
    (i : Fin (2 * n)) : insertPair k hk u (pairSkip k i) = u i := by
  by_cases h : i.val < k
  · simp [insertPair, pairSkip, h]
  · have h₁ : ¬i.val + 2 < k := by omega
    have h₂ : k + 2 ≤ i.val + 2 := by omega
    simp [insertPair, pairSkip, h, h₁, h₂]

private theorem count_skip {n k : ℕ} (hk : k ≤ 2 * n) {w : Fin (2 * (n + 1)) → ℕ}
    (hpair : ∀ j, j.val = k ∨ j.val = k + 1 → w j = n + 1) {v : ℕ} (hv : v ≠ n + 1) :
    (List.ofFn (w ∘ pairSkip k)).count v = (List.ofFn w).count v := by
  simp only [List.count_ofFn]
  refine Finset.card_bij (fun i _ => pairSkip k i) ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
  · intro i _ j _ hij
    exact pairSkip_strictMono.injective hij
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    rcases pairIndex_cases hk j with h | h | ⟨i, rfl⟩
    · exact (hv (he.symm.trans (hpair j (Or.inl h)))).elim
    · exact (hv (he.symm.trans (hpair j (Or.inr h)))).elim
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

private theorem top_iff_pair {n k : ℕ} (hk : k ≤ 2 * n) {w : Fin (2 * (n + 1)) → ℕ}
    (hpair : ∀ j, j.val = k ∨ j.val = k + 1 → w j = n + 1)
    (hsmall : ∀ i, w (pairSkip k i) ≤ n) (j : Fin (2 * (n + 1))) :
    w j = n + 1 ↔ j.val = k ∨ j.val = k + 1 := by
  refine ⟨fun hj => ?_, hpair j⟩
  rcases pairIndex_cases hk j with h | h | ⟨i, rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (Nat.not_succ_le_self n (hj ▸ (hsmall i) : n + 1 ≤ n)).elim

-- Insertion and deletion preserve the Stirling conditions when the new pair is strictly larger
-- than all the retained letters.
private theorem stirling_iff_skip {n k : ℕ} (hk : k ≤ 2 * n)
    {w : Fin (2 * (n + 1)) → ℕ}
    (hpair : ∀ j, j.val = k ∨ j.val = k + 1 → w j = n + 1)
    (hsmall : ∀ i, w (pairSkip k i) ≤ n) :
    IsStirlingPermutation (n + 1) w ↔ IsStirlingPermutation n (w ∘ pairSkip k) := by
  have htop := top_iff_pair hk hpair hsmall
  constructor
  · intro hw
    apply IsStirlingPermutation.of_count_ofFn
    · intro i
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp
        (hw.letter_mem_Icc (pairSkip k i))).1, hsmall i⟩
    · intro v hv
      have hv' := Finset.mem_Icc.mp hv
      rw [count_skip hk hpair (show v ≠ n + 1 by omega), hw.count_ofFn,
        ite_eq_left (Finset.mem_Icc.mpr ⟨hv'.1, hv'.2.trans (Nat.le_succ n)⟩)]
    · intro i j l hij hjl he
      exact hw.lt_of_eq_of_between (pairSkip_strictMono hij) (pairSkip_strictMono hjl) he
  · intro hu
    apply IsStirlingPermutation.of_count_ofFn
    · intro j
      rcases pairIndex_cases hk j with hj | hj | ⟨i, rfl⟩
      · simp [hpair j (Or.inl hj)]
      · simp [hpair j (Or.inr hj)]
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hu.letter_mem_Icc i)).1,
          (hsmall i).trans (Nat.le_succ n)⟩
    · intro v hv
      have hv' := Finset.mem_Icc.mp hv
      by_cases h : v = n + 1
      · subst v
        let a : Fin (2 * (n + 1)) := ⟨k, by omega⟩
        let b : Fin (2 * (n + 1)) := ⟨k + 1, by omega⟩
        have hab : a ≠ b := by intro he; have := congrArg Fin.val he; simp [a, b] at this
        have hfilter : Finset.univ.filter (fun j => w j = n + 1) = {a, b} := by
          ext j
          simp [htop, Fin.ext_iff, a, b]
        rw [List.count_ofFn, hfilter, Finset.card_insert_of_notMem (by simpa using hab),
          Finset.card_singleton]
      · rw [← count_skip hk hpair h, hu.count_ofFn,
          ite_eq_left (Finset.mem_Icc.mpr ⟨hv'.1, by omega⟩)]
    · intro a b c hab hbc he
      by_cases ht : w a = n + 1
      · have ha := (htop a).mp ht
        have hc := (htop c).mp (he.symm.trans ht)
        have hab' := Fin.lt_def.mp hab
        have hbc' := Fin.lt_def.mp hbc
        omega
      · obtain ⟨i, rfl⟩ : ∃ i, pairSkip k i = a := (pairIndex_cases hk a).resolve_left
          (fun h => ht (hpair a (Or.inl h))) |>.resolve_left (fun h => ht (hpair a (Or.inr h)))
        obtain ⟨l, rfl⟩ : ∃ l, pairSkip k l = c := (pairIndex_cases hk c).resolve_left
          (fun h => ht (he.trans (hpair c (Or.inl h)))) |>.resolve_left
            (fun h => ht (he.trans (hpair c (Or.inr h))))
        rcases pairIndex_cases hk b with hb | hb | ⟨j, rfl⟩
        · rw [hpair b (Or.inl hb)]
          exact Nat.lt_succ_of_le (hsmall i)
        · rw [hpair b (Or.inr hb)]
          exact Nat.lt_succ_of_le (hsmall i)
        · exact hu.lt_of_eq_of_between (pairSkip_strictMono.lt_iff_lt.mp hab)
            (pairSkip_strictMono.lt_iff_lt.mp hbc) he

-- The first `n + 1` entries precede the insertion slot. At the new threshold `n + 1`,
-- these entries are all retained letters, so the extra prefix condition holds automatically.
private theorem unlucky_iff_skip {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k)
    {w : Fin (2 * (n + 1)) → ℕ} (hw : IsStirlingPermutation (n + 1) w)
    (hu : IsStirlingPermutation n (w ∘ pairSkip k)) :
    stirlingLuckySet w = {1} ↔ stirlingLuckySet (w ∘ pairSkip k) = {1} := by
  rw [stirlingLuckySet_eq_singleton_iff _ (by omega) _ hw,
    stirlingLuckySet_eq_singleton_iff _ hn _ hu]
  constructor
  · intro hp x hx i hi
    have hx' := Finset.mem_Icc.mp hx
    have he := pairSkip_of_lt i (show i.val < k by omega)
    exact hp x (Finset.mem_Icc.mpr ⟨hx'.1, hx'.2.trans (Nat.le_succ n)⟩) _ (by omega)
  · intro hp x hx j hj
    have hx' := Finset.mem_Icc.mp hx
    let i : Fin (2 * n) := ⟨j.val, by omega⟩
    have he : pairSkip k i = j := Fin.ext (pairSkip_of_lt i (show j.val < k by omega))
    by_cases h : x ≤ n
    · simpa only [Function.comp_apply, he] using hp x (Finset.mem_Icc.mpr ⟨hx'.1, h⟩) i hj
    · have hb := (Finset.mem_Icc.mp (hu.letter_mem_Icc i)).2
      rw [Function.comp_apply, he] at hb
      omega

private abbrev ExtremelyUnlucky (n : ℕ) :=
  {w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ stirlingLuckySet w = {1}}

-- The two occurrences of the maximum must be adjacent, and neither can occur in the first
-- `n + 1` positions of an extremely unlucky word of order `n + 1`.
private theorem exists_top_pair {n : ℕ} (hn : 1 ≤ n) (w : ExtremelyUnlucky (n + 1)) :
    ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧
      ∀ j, w.val j = n + 1 ↔ j.val = k ∨ j.val = k + 1 := by
  have hc := w.property.1.count_ofFn (n + 1)
  rw [List.count_ofFn, ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
    Finset.card_eq_two] at hc
  obtain ⟨i, j, hij, he⟩ := hc
  have hpositions (a : Fin (2 * (n + 1))) : w.val a = n + 1 ↔ a = i ∨ a = j := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using Finset.ext_iff.mp he a
  have ordered (a b : Fin (2 * (n + 1))) (hab : a < b)
      (hpos : ∀ j, w.val j = n + 1 ↔ j = a ∨ j = b) :
      ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧
        ∀ j, w.val j = n + 1 ↔ j.val = k ∨ j.val = k + 1 := by
    have ha := (hpos a).mpr (Or.inl rfl)
    have hb := (hpos b).mpr (Or.inr rfl)
    have hab' := Fin.lt_def.mp hab
    have hb' := b.isLt
    have hadj : b.val = a.val + 1 := by
      by_contra h
      let c : Fin (2 * (n + 1)) := ⟨a.val + 1, by omega⟩
      have hbetween := w.property.1.lt_of_eq_of_between (j := c)
        (Fin.lt_def.mpr (show a.val < a.val + 1 by omega))
        (Fin.lt_def.mpr (show a.val + 1 < b.val by omega)) (ha.trans hb.symm)
      have hbound := (Finset.mem_Icc.mp (w.property.1.letter_mem_Icc c)).2
      omega
    have hlate : n + 1 ≤ a.val := by
      by_contra! h
      have hp := (stirlingLuckySet_eq_singleton_iff _ (by omega) _ w.property.1).mp w.property.2
      have := hp (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) a (by omega)
      omega
    refine ⟨a.val, hlate, by omega, fun j => ?_⟩
    rw [hpos j, Fin.ext_iff, Fin.ext_iff, hadj]
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h hpositions
  · exact ordered j i h (fun a => (hpositions a).trans or_comm)

private theorem slot_le {n : ℕ} (s : Fin n) : n + 1 + s.val ≤ 2 * n := by
  have := s.isLt
  omega

private def insertExtremelyUnlucky {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n × ExtremelyUnlucky n) : ExtremelyUnlucky (n + 1) := by
  let k := n + 1 + p.1.val
  let w := insertPair k (slot_le p.1) p.2.val
  have hpair (j) (hj : j.val = k ∨ j.val = k + 1) : w j = n + 1 := insertPair_at _ j hj
  have hskip : w ∘ pairSkip k = p.2.val := funext (insertPair_skip (hk := slot_le p.1) _)
  have hsmall (i) : w (pairSkip k i) ≤ n := by
    rw [show w (pairSkip k i) = p.2.val i from congrFun hskip i]
    exact (Finset.mem_Icc.mp (p.2.property.1.letter_mem_Icc i)).2
  have hu : IsStirlingPermutation n (w ∘ pairSkip k) := hskip ▸ p.2.property.1
  have hw := (stirling_iff_skip (slot_le p.1) hpair hsmall).mpr hu
  have hl := (unlucky_iff_skip hn (by dsimp [k]; omega) hw hu).mpr (hskip ▸ p.2.property.2)
  exact ⟨w, hw, hl⟩

private noncomputable def extremelyUnluckySuccEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin n × ExtremelyUnlucky n ≃ ExtremelyUnlucky (n + 1) := by
  apply Equiv.ofBijective (insertExtremelyUnlucky hn)
  have htop (p : Fin n × ExtremelyUnlucky n) (j : Fin (2 * (n + 1))) :
      (insertExtremelyUnlucky hn p).val j = n + 1 ↔
        j.val = n + 1 + p.1.val ∨ j.val = n + 1 + p.1.val + 1 := by
    refine top_iff_pair (slot_le p.1) (insertPair_at (hk := slot_le p.1) p.2.val) ?_ j
    intro i
    rw [insertPair_skip]
    exact (Finset.mem_Icc.mp (p.2.property.1.letter_mem_Icc i)).2
  constructor
  · rintro ⟨s, u⟩ ⟨t, v⟩ h
    have hst : s = t := by
      have hi := s.isLt
      have hj := t.isLt
      let a : Fin (2 * (n + 1)) := ⟨n + 1 + s.val, by omega⟩
      let b : Fin (2 * (n + 1)) := ⟨n + 1 + t.val, by omega⟩
      have ha := (htop (t, v) a).mp (h ▸ (htop (s, u) a).mpr (Or.inl rfl))
      have hb := (htop (s, u) b).mp (h.symm ▸ (htop (t, v) b).mpr (Or.inl rfl))
      apply Fin.ext
      dsimp [a, b] at ha hb
      omega
    subst t
    congr 1
    apply Subtype.ext
    funext i
    have he := congrArg (fun w : ExtremelyUnlucky (n + 1) =>
      w.val (pairSkip (n + 1 + s.val) i)) h
    change insertPair _ (slot_le s) _ _ = insertPair _ (slot_le s) _ _ at he
    simpa only [insertPair_skip] using he
  · intro w
    obtain ⟨k, hlate, hk, htop⟩ := exists_top_pair hn w
    let s : Fin n := ⟨k - (n + 1), by omega⟩
    have hs : n + 1 + s.val = k := by dsimp [s]; omega
    have hsmall (i : Fin (2 * n)) : w.val (pairSkip k i) ≤ n := by
      have hle := (Finset.mem_Icc.mp (w.property.1.letter_mem_Icc (pairSkip k i))).2
      have hne : w.val (pairSkip k i) ≠ n + 1 :=
        fun h => ((htop _).mp h).elim (pairSkip_avoids i).1 (pairSkip_avoids i).2
      omega
    have hu := (stirling_iff_skip hk (fun j => (htop j).mpr) hsmall).mp w.property.1
    let u : ExtremelyUnlucky n := ⟨w.val ∘ pairSkip k, hu,
      (unlucky_iff_skip hn hlate w.property.1 hu).mp w.property.2⟩
    refine ⟨(s, u), Subtype.ext (funext fun j => ?_)⟩
    change insertPair (n + 1 + s.val) (slot_le s) u.val j = w.val j
    -- Rewriting the slot also rewrites the dependent proof of its upper bound.
    have he : ∀ (r : ℕ) (hr : r ≤ 2 * n), r = k → insertPair r hr u.val j = w.val j := by
      intro r hr hrk
      subst r
      rcases pairIndex_cases hk j with hj | hj | ⟨i, rfl⟩
      · exact (insertPair_at _ _ (Or.inl hj)).trans ((htop j).mpr (Or.inl hj)).symm
      · exact (insertPair_at _ _ (Or.inr hj)).trans ((htop j).mpr (Or.inr hj)).symm
      · exact insertPair_skip _ i
    exact he _ _ hs

private theorem card_extremelyUnlucky_one : Nat.card (ExtremelyUnlucky 1) = 1 := by
  let w : Fin (2 * 1) → ℕ := fun _ => 1
  have hw : IsStirlingPermutation 1 w := IsStirlingPermutation.of_count_ofFn
    (by decide) (by decide) (by decide)
  have hl := (stirlingLuckySet_eq_singleton_iff 1 le_rfl w hw).mpr (by decide)
  let : Nonempty (ExtremelyUnlucky 1) := ⟨⟨w, hw, hl⟩⟩
  let : Subsingleton (ExtremelyUnlucky 1) := ⟨fun u v => Subtype.ext (funext fun i => by
    have hu := Finset.mem_Icc.mp (u.property.1.letter_mem_Icc i)
    have hv := Finset.mem_Icc.mp (v.property.1.letter_mem_Icc i)
    omega)⟩
  exact Nat.card_unique

/-- **Counting extremely unlucky Stirling permutations.** For every integer $n \ge 1$, the number
of Stirling permutations $w$ of order $n$ that are extremely unlucky, that is, whose only lucky
car is car $1$ ($\mathrm{Lucky}(w) = \{1\}$), is $(n - 1)!$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 13 (pp. 7–8) (`jis-2024-24.6.7-thm-13`). -/
public theorem card_extremely_unlucky_stirling (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ stirlingLuckySet w = {1}} =
      (n - 1).factorial := by
  change Nat.card (ExtremelyUnlucky n) = (n - 1).factorial
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · exact card_extremelyUnlucky_one
    · rw [← Nat.card_congr (extremelyUnluckySuccEquiv (n + 1) (by omega)), Nat.card_prod,
        Nat.card_fin, ih (by omega)]
      exact (Nat.factorial_succ n).symm

end MetaMathlibExt

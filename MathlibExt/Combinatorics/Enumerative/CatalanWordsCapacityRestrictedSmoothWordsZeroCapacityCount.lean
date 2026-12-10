/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothCapacityZero
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Zero-capacity restricted smooth words

Appending a final `1` to a restricted smooth word ending in `2` preserves capacity, so the
restricted smooth words of length `n + 2` ending in `1` are counted, at `q = 0`, by those of
length `n + 1` ending in `2` in `dist_one`. A restricted smooth word of capacity zero
ending in `2` never returns to `1`, so deleting the initial `1` and lowering the other
letters by one identifies the zero-capacity restricted words of length `m + 2` ending in `2`
with the zero-capacity smooth words of length `m + 1` ending in `1` in `reduce_two`, and
`eval_ending_two` and `eval_ending_two_two` then apply Theorem 6
(`smoothWords_zero_capacity_count`) to count them. The small ending-letter counts
`r^*(2, 1)` and `r^*(3, 1)` come from `dist_one`, and `r^*(2, 2)` comes from `reduce_two`
and Theorem 6. Only `r^*(n)` is obtained by summing over the last letter, in
`eval_total_by_last` and `eval_total_add_four` using `restrictedSmoothCapacityDist_eval_zero`
for last letters of at least three. Only the length-one counts (`eval_ending_one_small`
and `eval_ending_two_one`) and the totals for `n` at most `3` (`eval_total_one`,
`eval_total_two` and `eval_total_three`) are checked by `decide`.

## References

* Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to
  Capacity*, INTEGERS 25 (2025), Article A5, Theorem 10.
-/

namespace MetaMathlibExt

open Finset Polynomial

namespace restrictedSmoothWords_zero_capacity_count

private theorem mem_restrictedSmoothWords_succ_iff {n : ℕ} (w : Fin (n + 1) → ℕ) :
    w ∈ restrictedSmoothWords (n + 1) ↔ (∀ i, 1 ≤ w i) ∧ w 0 = 1 ∧
      (∀ i : Fin n, w i.succ ≤ w i.castSucc + 1 ∧ w i.castSucc ≤ w i.succ + 1) ∧
      ∀ i : Fin n, ¬(w i.castSucc = 1 ∧ w i.succ = 1) := by
  rw [mem_restrictedSmoothWords_iff]
  constructor
  · rintro ⟨hpos, hfirst, hstep⟩
    refine ⟨hpos, hfirst 0 rfl, fun i => ?_, fun i => ?_⟩
    · have h := hstep i.castSucc i.succ rfl
      exact ⟨h.1, h.2.1⟩
    · exact (hstep i.castSucc i.succ rfl).2.2
  · rintro ⟨hpos, hfirst, hstep, hrest⟩
    refine ⟨hpos, fun i hi => ?_, fun i j hij => ?_⟩
    · rwa [show i = 0 from Fin.ext hi]
    · have hi : i.val < n := by omega
      have hs := hstep ⟨i.val, hi⟩
      have hr := hrest ⟨i.val, hi⟩
      rw [show (⟨i.val, hi⟩ : Fin n).castSucc = i from Fin.ext rfl,
        show (⟨i.val, hi⟩ : Fin n).succ = j from Fin.ext (by simp [hij])] at hs hr
      exact ⟨hs.1, hs.2, hr⟩

private theorem snoc_mem_restrictedSmoothWords {n : ℕ} (w : Fin (n + 1) → ℕ) (a : ℕ) :
    Fin.snoc (α := fun _ => ℕ) w a ∈ restrictedSmoothWords (n + 2) ↔
      w ∈ restrictedSmoothWords (n + 1) ∧ 1 ≤ a ∧ a ≤ w (Fin.last n) + 1 ∧
        w (Fin.last n) ≤ a + 1 ∧ ¬(w (Fin.last n) = 1 ∧ a = 1) := by
  have h0 : Fin.snoc (α := fun _ => ℕ) w a 0 = w 0 :=
    Fin.snoc_castSucc (α := fun _ => ℕ) (p := w) (x := a) (i := 0)
  rw [mem_restrictedSmoothWords_succ_iff, mem_restrictedSmoothWords_succ_iff, h0]
  simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc,
    Fin.succ_last]
  tauto

-- A restricted smooth word ending in 1 is a restricted smooth word ending in 2 followed by 1.
private theorem dist_one (n : ℕ) :
    restrictedSmoothCapacityDist (n + 2) 1 = restrictedSmoothCapacityDist (n + 1) 2 := by
  have hfilter : ∀ (m k : ℕ) (S : Finset (Fin (m + 1) → ℕ)),
      wordsEndingIn S k = S.filter fun w => w (Fin.last m) = k := by
    intro m k S
    ext w
    rw [mem_wordsEndingIn_iff, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.succ_pos m, h⟩⟩
  simp only [restrictedSmoothCapacityDist, hfilter, capacityDist_eq_sum]
  symm
  apply Finset.sum_nbij' (Fin.snoc (α := fun _ => ℕ) · 1) Fin.init
  · intro w hw
    obtain ⟨hmem, hlast⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(snoc_mem_restrictedSmoothWords w 1).mpr
      ⟨hmem, le_rfl, by omega, by omega, by omega⟩, Fin.snoc_last ..⟩
  · intro w hw
    obtain ⟨hmem, hlast⟩ := mem_filter.mp hw
    rw [← Fin.snoc_init_self w, hlast, snoc_mem_restrictedSmoothWords] at hmem
    obtain ⟨hmem', _, _, hle, hne⟩ := hmem
    have hpos := ((mem_restrictedSmoothWords_iff _).mp hmem').1 (Fin.last n)
    exact mem_filter.mpr ⟨hmem', by omega⟩
  · intro w _
    exact Fin.init_snoc ..
  · intro w hw
    calc
      Fin.snoc (α := fun _ => ℕ) (Fin.init w) 1 =
          Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) :=
        congrArg _ (mem_filter.mp hw).2.symm
      _ = w := Fin.snoc_init_self w
  · intro w hw
    -- Appending `1` below every letter adds no water.
    have ha : ∀ i, 1 ≤ w i :=
      ((mem_restrictedSmoothWords_iff w).mp (mem_filter.mp hw).1).1
    have hcap : wordCapacity (Fin.snoc (α := fun _ => ℕ) w 1) = wordCapacity w := by
      let v := Fin.snoc (α := fun _ => ℕ) w 1
      change wordCapacity v = wordCapacity w
      have hlast : (univ.filter (Fin.last (n + 1) < ·)).sup v = 0 := by
        rw [filter_eq_empty_iff.mpr fun i _ => not_lt_of_ge (Fin.le_last i)]
        rfl
      simp only [wordCapacity]
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, _root_.min_zero, Nat.zero_sub, Nat.add_zero]
      refine sum_congr rfl fun i _ => ?_
      have hleft : (univ.filter (· < i.castSucc)).sup v = (univ.filter (· < i)).sup w := by
        apply eq_of_forall_ge_iff
        intro b
        have h : ¬Fin.last (n + 1) < i.castSucc := not_lt_of_ge (Fin.le_last i.castSucc)
        simp [Finset.sup_le_iff, Fin.forall_fin_succ', v, h]
      have hright : (univ.filter (i.castSucc < ·)).sup v =
          max ((univ.filter (i < ·)).sup w) 1 := by
        apply eq_of_forall_ge_iff
        intro b
        simp [Finset.sup_le_iff, Fin.forall_fin_succ', v, Fin.castSucc_lt_last, max_le_iff]
      rw [hleft, hright, show v i.castSucc = w i from Fin.snoc_castSucc ..]
      -- The right maximum may rise to `1`, but not above the height of this column.
      rcases le_total ((univ.filter (i < ·)).sup w) 1 with h | h
      · rw [max_eq_right h, Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (ha i)),
          Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (h.trans (ha i)))]
      · rw [max_eq_left h]
    rw [hcap]

private theorem eval_one_eq_eval_two (n : ℕ) :
    (restrictedSmoothCapacityDist (n + 2) 1).eval 0 =
      (restrictedSmoothCapacityDist (n + 1) 2).eval 0 :=
  congrArg (fun p : ℤ[X] => p.eval 0) (dist_one n)

-- `raise_mem_iff`, `dry_two`, `hcap_raise` and `reduce_two` adapt the proof of
-- `restrictedSmoothCapacityDist_eval_zero` in
-- `MathlibExt.Combinatorics.Enumerative.RestrictedSmoothCapacityZero` to last letter `2`.
private theorem raise_mem_iff {m : ℕ} {w : Fin (m + 1) → ℕ} (hp : ∀ j, 1 ≤ w j) :
    (Fin.cons 1 fun j => w j + 1) ∈ restrictedSmoothWords (m + 2) ↔
      w ∈ smoothWords (m + 1) := by
  rw [mem_restrictedSmoothWords_iff, mem_smoothWords_iff]
  constructor
  · rintro ⟨_, _, hs⟩
    have hz : w 0 = 1 := by
      have h := hs 0 (0 : Fin (m + 1)).succ rfl
      simp only [Fin.cons_zero, Fin.cons_succ] at h
      have := hp 0
      omega
    refine ⟨hp, fun j hj => by rw [show j = 0 from Fin.ext hj, hz], fun a b hab => ?_⟩
    have h := hs a.succ b.succ (by simp [hab])
    simp only [Fin.cons_succ] at h
    omega
  · rintro ⟨_, h0, hs⟩
    refine ⟨fun j => Fin.cases (by simp [Fin.cons_zero]) (fun v => by simp [Fin.cons_succ]) j,
      fun j hj => by rw [show j = 0 from Fin.ext hj]; rfl, ?_⟩
    intro a b hab
    have hb : b ≠ 0 := by intro h; subst h; simp at hab
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hb
    refine Fin.cases ?_ (fun a => ?_) a hab
    · intro hab
      have : b = 0 := Fin.ext (by simpa using hab)
      simp [Fin.cons_zero, this, h0 0 rfl]
    · intro hab
      have h := hs a b (by simpa using hab)
      have := hp a
      simp only [Fin.cons_succ]
      omega

/-- A return to 1 would hold water between the forced second letter 2 and the final letter 2. -/
private theorem dry_two {m : ℕ} {w : Fin (m + 2) → ℕ}
    (hw : w ∈ restrictedSmoothWords (m + 2)) (he : w (Fin.last (m + 1)) = 2)
    (hd : wordCapacity w = 0) (j : Fin (m + 1)) : 2 ≤ w j.succ := by
  obtain ⟨hpos, hfirst, hstep⟩ := (mem_restrictedSmoothWords_iff _).mp hw
  have hzero := hfirst 0 rfl
  let one : Fin (m + 2) := (0 : Fin (m + 1)).succ
  have htwo : w one = 2 := by
    have := hstep 0 one rfl
    have := hpos one
    omega
  by_contra! h
  have hwj : w j.succ = 1 := by have := hpos j.succ; omega
  have hj : one < j.succ := by
    apply Fin.succ_lt_succ_iff.mpr
    apply lt_of_le_of_ne (Fin.zero_le j)
    intro e
    have hh : w one = w j.succ := congrArg (fun k : Fin (m + 1) => w k.succ) e
    omega
  have hj' : j.succ < Fin.last (m + 1) := by
    apply lt_of_le_of_ne (Fin.le_last j.succ)
    intro e
    have := congrArg w e
    omega
  have leftBound : w one ≤ (univ.filter (· < j.succ)).sup w :=
    le_sup (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have rightBound : w (Fin.last (m + 1)) ≤ (univ.filter (j.succ < ·)).sup w :=
    le_sup (mem_filter.mpr ⟨mem_univ _, hj'⟩)
  rw [wordCapacity] at hd
  have hterm := sum_eq_zero_iff.mp hd _ (mem_univ j.succ)
  change min ((univ.filter (· < j.succ)).sup w) ((univ.filter (j.succ < ·)).sup w) - w j.succ = 0
    at hterm
  have hmin : 2 ≤ min ((univ.filter (· < j.succ)).sup w) ((univ.filter (j.succ < ·)).sup w) :=
    le_min (by omega) (by omega)
  omega

private theorem reduce_two (m : ℕ) :
    (restrictedSmoothCapacityDist (m + 2) 2).eval 0 =
      (smoothCapacityDist (m + 1) 1).eval 0 := by
  let s := (wordsEndingIn (restrictedSmoothWords (m + 2)) 2)
  let t := (wordsEndingIn (smoothWords (m + 1)) 1)
  let dry (n : ℕ) (u : Fin n → ℕ) := wordCapacity u = 0
  -- Prefixing `1` to the raised word adds no water: lowering both bounding maxima by one
  -- gives the original maxima, including an empty maximum.
  have hcap_raise : ∀ {k : ℕ} (w : Fin (k + 1) → ℕ),
      wordCapacity (Fin.cons 1 fun j => w j + 1) = wordCapacity w := by
    intro k w
    have hsup (u : Finset (Fin (k + 2))) :
        u.sup (Fin.cons 1 fun j => w j + 1) - 1 =
          u.sup (fun x => (Fin.cons 1 fun j => w j + 1) x - 1) :=
      apply_sup_eq_sup_comp_of_linearOrder (fun x : ℕ => x - 1)
        (fun _ _ h => Nat.sub_le_sub_right h _) rfl
    have hmap (u : Finset (Fin (k + 1))) :
        (u.map (Fin.succEmb _)).sup (fun x => (Fin.cons 1 fun j => w j + 1) x - 1) =
          u.sup w := by
      rw [sup_map]
      simp [Function.comp_def, Fin.cons_succ]
    have hleft (j : Fin (k + 1)) :
        univ.filter (· < j.succ) = insert 0 ((univ.filter (· < j)).map (Fin.succEmb _)) := by
      ext x
      refine Fin.cases ?_ (fun a => ?_) x
      · simp
      · simp [Fin.succ_lt_succ_iff]
    have hright (j : Fin (k + 1)) :
        univ.filter (j.succ < ·) = (univ.filter (j < ·)).map (Fin.succEmb _) := by
      ext x
      refine Fin.cases ?_ (fun a => ?_) x
      · simp
      · simp [Fin.succ_lt_succ_iff]
    rw [wordCapacity, wordCapacity, Fin.sum_univ_succ]
    have hempty : (univ.filter (· < (0 : Fin (k + 2)))) = ∅ := by simp
    rw [hempty, sup_empty]
    simp only [Nat.bot_eq_zero, zero_min, Nat.zero_sub, zero_add]
    refine sum_congr rfl fun j _ => ?_
    have hl : (univ.filter (· < j.succ)).sup (Fin.cons 1 fun j => w j + 1) - 1 =
        (univ.filter (· < j)).sup w := by
      rw [hsup, hleft, sup_insert, hmap]
      simp [Fin.cons_zero]
    have hr : (univ.filter (j.succ < ·)).sup (Fin.cons 1 fun j => w j + 1) - 1 =
        (univ.filter (j < ·)).sup w := by
      rw [hsup, hright, hmap]
    change min ((univ.filter (· < j.succ)).sup (Fin.cons 1 fun j => w j + 1))
      ((univ.filter (j.succ < ·)).sup (Fin.cons 1 fun j => w j + 1)) - (w j + 1) = _
    omega
  have liftMem (w : Fin (m + 1) → ℕ) (hp : ∀ j, 1 ≤ w j) :
      (Fin.cons 1 fun j => w j + 1) ∈ s.filter (dry _) ↔ w ∈ t.filter (dry _) := by
    simp only [s, t, dry, mem_filter, wordsEndingIn, hcap_raise, raise_mem_iff hp]
    have hj (j : Fin (m + 2)) (h : j.val + 1 = m + 2) : j = (Fin.last m).succ :=
      Fin.ext (by simp; omega)
    have hk (j : Fin (m + 1)) (h : j.val + 1 = m + 1) : j = Fin.last m :=
      Fin.ext (by simp; omega)
    have hend : (∃ j : Fin (m + 2), j.val + 1 = m + 2 ∧
          (Fin.cons 1 (fun j => w j + 1) : Fin (m + 2) → ℕ) j = 2) ↔
        ∃ j : Fin (m + 1), j.val + 1 = m + 1 ∧ w j = 1 := by
      constructor
      · rintro ⟨j, h, hval⟩
        rw [hj j h] at hval
        refine ⟨Fin.last m, by simp, ?_⟩
        simp only [Fin.cons_succ] at hval
        omega
      · rintro ⟨j, h, hval⟩
        rw [hk j h] at hval
        refine ⟨(Fin.last m).succ, by simp, ?_⟩
        simp only [Fin.cons_succ]
        omega
    rw [hend]
  have det (u : Fin (m + 2) → ℕ) (hu : u ∈ s.filter (dry _)) :
      (∀ j : Fin (m + 1), 1 ≤ u j.succ - 1) ∧
        (Fin.cons 1 fun j => u j.succ - 1 + 1) = u := by
    obtain ⟨hu', hd⟩ := mem_filter.mp hu
    obtain ⟨hmem, j, hj, hend⟩ := mem_filter.mp hu'
    have hlast : j = Fin.last (m + 1) := Fin.ext (by simp; omega)
    have ht := dry_two hmem (by rw [← hlast, hend]) hd
    refine ⟨fun k => by have := ht k; omega, ?_⟩
    have h0 := ((mem_restrictedSmoothWords_iff _).mp hmem).2.1 0 rfl
    refine funext (Fin.cases (by simpa [Fin.cons_zero] using h0.symm) (fun k => ?_))
    have := ht k
    simp only [Fin.cons_succ]
    omega
  have hc : (s.filter (dry _)).card = (t.filter (dry _)).card := by
    apply card_nbij' (fun u j => u j.succ - 1) (fun w => Fin.cons 1 fun j => w j + 1)
    · intro u hu
      have ⟨hp, he⟩ := det u hu
      exact (liftMem _ hp).mp (he ▸ hu)
    · intro w hw
      have hp := ((mem_smoothWords_iff _).mp (mem_filter.mp (mem_filter.mp hw).1).1).1
      exact (liftMem _ hp).mpr hw
    · intro u hu
      exact (det u hu).2
    · intro w _
      funext j
      simp only [Fin.cons_succ]
      omega
  change (capacityDist s).eval 0 = (capacityDist t).eval 0
  simp only [capacityDist, eval_finsetSum, eval_pow, eval_X, zero_pow_eq]
  rw [← sum_filter, ← sum_filter]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using congrArg (fun k : ℕ => (k : ℤ)) hc

private theorem eval_ending_one_small : (restrictedSmoothCapacityDist 1 1).eval 0 = 1 := by
  have hcard : ((wordsEndingIn (restrictedSmoothWords 1) 1).filter
      fun w => wordCapacity w = 0).card = 1 := by
    decide
  have heval : (capacityDist (wordsEndingIn (restrictedSmoothWords 1) 1)).eval 0 =
      (((wordsEndingIn (restrictedSmoothWords 1) 1).filter
        fun w => wordCapacity w = 0).card : ℤ) := by
    rw [capacityDist, eval_finsetSum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [zero_pow_eq]
  simp [restrictedSmoothCapacityDist, heval, hcard]

private theorem eval_ending_two_one : (restrictedSmoothCapacityDist 1 2).eval 0 = 0 := by
  have hcard : ((wordsEndingIn (restrictedSmoothWords 1) 2).filter
      fun w => wordCapacity w = 0).card = 0 := by
    decide
  have heval : (capacityDist (wordsEndingIn (restrictedSmoothWords 1) 2)).eval 0 =
      (((wordsEndingIn (restrictedSmoothWords 1) 2).filter
        fun w => wordCapacity w = 0).card : ℤ) := by
    rw [capacityDist, eval_finsetSum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [zero_pow_eq]
  simp [restrictedSmoothCapacityDist, heval, hcard]

private theorem eval_ending_two_two : (restrictedSmoothCapacityDist 2 2).eval 0 = 1 := by
  rw [show (2 : ℕ) = 0 + 2 by omega, reduce_two]
  exact (smoothWords_zero_capacity_count 2 le_rfl).2.1

private theorem eval_ending_one_two : (restrictedSmoothCapacityDist 2 1).eval 0 = 0 := by
  rw [show (2 : ℕ) = 0 + 2 by omega, dist_one]
  exact eval_ending_two_one

private theorem eval_ending_one_three : (restrictedSmoothCapacityDist 3 1).eval 0 = 1 := by
  rw [show (3 : ℕ) = 1 + 2 by omega, dist_one]
  exact eval_ending_two_two

private theorem eval_ending_two (n : ℕ) (hn : 3 ≤ n) :
    (restrictedSmoothCapacityDist n 2).eval 0 = 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e2 := reduce_two (m + 1)
  have h := (smoothWords_zero_capacity_count (m + 2) (by omega)).1
  simp only [show (m + 1) + 2 = m + 3 by omega, show (m + 1) + 1 = m + 2 by omega] at e2 ⊢
  rw [e2, h, show m + 2 - 2 = m + 3 - 3 by omega]

private theorem eval_ending_one (n : ℕ) (hn : 4 ≤ n) :
    (restrictedSmoothCapacityDist n 1).eval 0 = 2 ^ (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 := eval_one_eq_eval_two (m + 2)
  simp only [show (m + 2) + 2 = m + 4 by omega, show (m + 2) + 1 = m + 3 by omega] at e1 ⊢
  rw [e1, eval_ending_two (m + 3) (by omega), show m + 3 - 3 = m + 4 - 4 by omega]

-- Partition by last letter before evaluating the capacity polynomial.
private theorem eval_total_by_last (m : ℕ) :
    (capacityDist (restrictedSmoothWords (m + 1))).eval 0 =
      ∑ i ∈ Icc 1 (m + 1), (restrictedSmoothCapacityDist (m + 1) i).eval 0 := by
  rw [← Polynomial.eval_finsetSum]
  congr 1
  have hfilter : ∀ (m k : ℕ) (S : Finset (Fin (m + 1) → ℕ)),
      wordsEndingIn S k = S.filter fun w => w (Fin.last m) = k := by
    intro m k S
    ext w
    rw [mem_wordsEndingIn_iff, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.succ_pos m, h⟩⟩
  simp only [restrictedSmoothCapacityDist, hfilter, capacityDist_eq_sum]
  exact (sum_fiberwise_of_maps_to
    (s := restrictedSmoothWords (m + 1)) (t := Icc 1 (m + 1)) (g := fun w => w (Fin.last m))
    (fun w hw => (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hw).1).1) (Fin.last m))
    (fun w => (Polynomial.X : ℤ[X]) ^ wordCapacity w)).symm

-- In the tails for last letters at least three, the j-th entry occurs for i = 3, ..., j + 3.
private theorem eval_total_add_four (m : ℕ) :
    (capacityDist (restrictedSmoothWords (m + 4))).eval 0 = ((m : ℤ) + 6) * 2 ^ m := by
  have hsplit : Icc 1 (m + 4) = insert 1 (insert 2 (Icc 3 (m + 4))) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have htot := eval_total_by_last (m + 3)
  simp only [show (m + 3) + 1 = m + 4 by omega] at htot
  have htail : ∑ i ∈ Icc 3 (m + 4), (restrictedSmoothCapacityDist (m + 4) i).eval 0 =
      ∑ j ∈ range (m + 2), ((j : ℤ) + 1) * ((m + 1).choose j : ℤ) := by
    calc
      _ = ∑ i ∈ Icc 3 (m + 4), ∑ j ∈ Icc (i - 3) (m + 1), ((m + 1).choose j : ℤ) := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
        simpa only [show m + 4 - 3 = m + 1 by omega] using
          restrictedSmoothCapacityDist_eval_zero (m + 4) i hlo hhi
      _ = ∑ j ∈ range (m + 2), ∑ _i ∈ Icc 3 (j + 3), ((m + 1).choose j : ℤ) := by
        apply sum_comm'
        intro i j
        simp only [mem_Icc, mem_range]
        omega
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_const, Nat.card_Icc, show j + 3 + 1 - 3 = j + 1 by omega, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
  have hweighted : ∑ j ∈ range (m + 2), (j : ℤ) * (((m + 1).choose j : ℕ) : ℤ) =
      ((m : ℤ) + 1) * 2 ^ m := by
    exact_mod_cast Nat.sum_range_mul_choose (m + 1)
  have hrow : ∑ j ∈ range (m + 2), (((m + 1).choose j : ℕ) : ℤ) = 2 ^ (m + 1) := by
    exact_mod_cast Nat.sum_range_choose (m + 1)
  rw [htot, hsplit, sum_insert (by simp), sum_insert (by simp),
    eval_ending_one (m + 4) (by omega), eval_ending_two (m + 4) (by omega), htail]
  simp only [show m + 4 - 4 = m by omega, show m + 4 - 3 = m + 1 by omega, add_mul, one_mul,
    sum_add_distrib, hweighted, hrow, pow_succ]
  ring

private theorem eval_total_one : (capacityDist (restrictedSmoothWords 1)).eval 0 = 1 := by
  have hcard : ((restrictedSmoothWords 1).filter fun w => wordCapacity w = 0).card = 1 := by
    decide
  have heval : (capacityDist (restrictedSmoothWords 1)).eval 0 =
      (((restrictedSmoothWords 1).filter fun w => wordCapacity w = 0).card : ℤ) := by
    rw [capacityDist, eval_finsetSum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [zero_pow_eq]
  simp [heval, hcard]

private theorem eval_total_two : (capacityDist (restrictedSmoothWords 2)).eval 0 = 1 := by
  have hcard : ((restrictedSmoothWords 2).filter fun w => wordCapacity w = 0).card = 1 := by
    decide
  have heval : (capacityDist (restrictedSmoothWords 2)).eval 0 =
      (((restrictedSmoothWords 2).filter fun w => wordCapacity w = 0).card : ℤ) := by
    rw [capacityDist, eval_finsetSum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [zero_pow_eq]
  simp [heval, hcard]

private theorem eval_total_three : (capacityDist (restrictedSmoothWords 3)).eval 0 = 3 := by
  have hcard : ((restrictedSmoothWords 3).filter fun w => wordCapacity w = 0).card = 3 := by
    decide
  have heval : (capacityDist (restrictedSmoothWords 3)).eval 0 =
      (((restrictedSmoothWords 3).filter fun w => wordCapacity w = 0).card : ℤ) := by
    rw [capacityDist, eval_finsetSum, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [zero_pow_eq]
  simp [heval, hcard]

end restrictedSmoothWords_zero_capacity_count

open restrictedSmoothWords_zero_capacity_count in
/-- **Zero-capacity restricted smooth words.** For $n \ge 1$ and a letter $i$, let $r^{\ast}(n, i)$
be the number of restricted smooth words of length $n$ ending in $i$ that have capacity $0$, and
let $r^{\ast}(n)$ be the number of restricted smooth words of length $n$ with capacity $0$; these
are the values at $q = 0$ of the corresponding capacity distributions. Then $r^{\ast}(n, 1) = 1$
for $n \in \{1, 3\}$, $r^{\ast}(2, 1) = 0$ and $r^{\ast}(n, 1) = 2^{n-4}$ for $n \ge 4$;
$r^{\ast}(2, 2) = 1$ and $r^{\ast}(n, 2) = 2^{n-3}$ for $n \ge 3$; and $r^{\ast}(n) = 1$ for
$n \le 2$, $r^{\ast}(3) = 3$ and $r^{\ast}(n) = (n + 2)\, 2^{n-4}$ for $n \ge 4$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 10 (`integers-2025-A5-thm-10`). -/
public theorem restrictedSmoothWords_zero_capacity_count (n : ℕ) (hn : 1 ≤ n) :
    (restrictedSmoothCapacityDist n 1).eval 0 =
        (if n = 1 ∨ n = 3 then 1 else if n = 2 then 0 else 2 ^ (n - 4)) ∧
      (2 ≤ n → (restrictedSmoothCapacityDist n 2).eval 0 = if n = 2 then 1 else 2 ^ (n - 3)) ∧
        (capacityDist (restrictedSmoothWords n)).eval 0 =
          if n ≤ 2 then 1 else if n = 3 then 3 else (n + 2) * 2 ^ (n - 4)
    := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : n = 1 ∨ n = 3
    · rcases h1 with rfl | rfl
      · simp [eval_ending_one_small]
      · simp [eval_ending_one_three]
    · by_cases h2 : n = 2
      · subst h2
        simp [eval_ending_one_two]
      · have h1' : n ≠ 1 ∧ n ≠ 3 := by simpa using h1
        have hn4 : 4 ≤ n := by omega
        rw [eval_ending_one n hn4, ite_eq_right h1, ite_eq_right h2]
  · intro hn2
    by_cases h2 : n = 2
    · subst h2
      simp [eval_ending_two_two]
    · have hn3 : 3 ≤ n := by omega
      rw [eval_ending_two n hn3, ite_eq_right h2]
  · by_cases hle : n ≤ 2
    · have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl
      · simp [eval_total_one]
      · simp [eval_total_two]
    · by_cases h3 : n = 3
      · subst h3
        simp [eval_total_three]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        rw [eval_total_add_four m, ite_eq_right hle, ite_eq_right h3, show m + 4 - 4 = m by omega]
        push_cast
        ring

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Unique comparison words of parking functions

A comparison word determines exactly one parking function if and only if it consists of
ascents followed by ties or ties followed by descents. Either block may be empty. The proof
extends a prefix with one new preference: if a final ascent admits only one extension across
all realizations, every comparison in the prefix must also be an ascent. Reversal exchanges
ascents and descents.

Source: Cruz et al., *On Some Discrete Statistics of Parking Functions*, Journal of Integer
Sequences 27 (2024), Article 24.8.6, Theorem 52, for parking functions of length $n \ge 1$.
The case $n = 0$ is derived here: the empty comparison word is realized by the unique empty
parking function.
https://cs.uwaterloo.ca/journals/JIS/VOL27/Harris/harris13.pdf
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- Statistic encoding of `f : Fin n → Fin n`: `compare a_i a_{i+1}` for `i ∈ [n-1]`. -/
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

set_option quotPrecheck false in
/-- `w` has the form `A*T*`. -/
local notation "IsAstarTstar" w:max =>
  ∃ k : ℕ, ∀ i, (i.val < k → w i = Ordering.lt) ∧ (k ≤ i.val → w i = Ordering.eq)

set_option quotPrecheck false in
/-- `w` has the form `T*D*`. -/
local notation "IsTstarDstar" w:max =>
  ∃ k : ℕ, ∀ i, (i.val < k → w i = Ordering.eq) ∧ (k ≤ i.val → w i = Ordering.gt)

private abbrev Realizes {m : ℕ} (w : Fin m → Ordering) (f : Fin (m + 1) → Fin (m + 1)) :=
  IsParkingFunction (m + 1) f ∧ ∀ j : Fin m, compare (f j.castSucc) (f j.succ) = w j

private lemma realizes_cast {m : ℕ} {w : Fin m → Ordering} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : Realizes w f) (a : Fin (m + 2)) (l : Ordering)
    (hl : compare (f (Fin.last m)).castSucc a = l) :
    Realizes (Fin.snoc w l) (Fin.snoc (Fin.castSucc ∘ f) a) := by
  refine ⟨hf.1.snoc_castSucc_comp _, ?_⟩
  have e : statEnc (m + 1) f = w := funext hf.2
  have h := statEnc_snoc f Fin.castSuccOrderEmb a
  rw [e, show compare (Fin.castSuccOrderEmb (f (Fin.last m))) a = l from hl] at h
  exact congrFun h

private lemma realizes_shift {m : ℕ} {w : Fin m → Ordering} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : Realizes w f) : Realizes (Fin.snoc w .gt) (Fin.snoc (Fin.succ ∘ f) 0) := by
  refine ⟨hf.1.snoc_succ_comp_zero, ?_⟩
  have e : statEnc (m + 1) f = w := funext hf.2
  have h := statEnc_snoc f (Fin.succOrderEmb _) 0
  rw [e, show compare (Fin.succOrderEmb _ (f (Fin.last m))) 0 = .gt from
    compare_gt_iff_gt.mpr (Fin.succ_pos _)] at h
  exact congrFun h

-- Take unit ascents, keep ties, and append zero on descents. Only an all-ascent word
-- can reach the largest available preference at its final position.
private lemma realizes_with_bounded_end (m : ℕ) (w : Fin m → Ordering) :
    ∃ f, Realizes w f ∧ ((f (Fin.last m)).val = m → ∀ i, w i = .lt) := by
  induction m with
  | zero => exact ⟨id, ⟨by decide, fun i => i.elim0⟩, fun _ i => i.elim0⟩
  | succ m ih =>
    obtain ⟨f, hf, htop⟩ := ih (Fin.init w)
    let b := f (Fin.last m)
    have hb : b.val ≤ m := Nat.le_of_lt_succ b.isLt
    rw [← Fin.snoc_init_self (q := w)]
    cases h : w (Fin.last m) with
    | lt =>
      refine ⟨_, realizes_cast hf b.succ .lt (compare_lt_iff_lt.mpr Fin.castSucc_lt_succ), ?_⟩
      intro he i
      rw [Fin.snoc_last] at he
      have hmax : b.val = m := Nat.succ.inj he
      refine Fin.lastCases (by simp) (fun j => ?_) i
      simpa only [Fin.snoc_castSucc] using htop hmax j
    | eq =>
      refine ⟨_, realizes_cast hf b.castSucc .eq (compare_eq_iff_eq.mpr rfl), ?_⟩
      intro he; rw [Fin.snoc_last] at he
      change b.val = m + 1 at he; omega
    | gt =>
      refine ⟨_, realizes_shift hf, ?_⟩
      intro he; rw [Fin.snoc_last] at he
      exact (Nat.succ_ne_zero m he.symm).elim

private abbrev Rigid {m : ℕ} (w : Fin m → Ordering) :=
  ∀ f g, Realizes w f → Realizes w g → f = g

-- Each extension retains its prefix up to an injective relabeling, even on a descent.
private lemma rigid_init {m : ℕ} {w : Fin m → Ordering} {l : Ordering}
    (h : Rigid (Fin.snoc w l)) : Rigid w := by
  intro f g hf hg
  have recover (e : Fin (m + 1) ↪o Fin (m + 2)) (a b : Fin (m + 2))
      (he : Fin.snoc (α := fun _ : Fin (m + 2) => Fin (m + 2)) (e ∘ f) a =
        Fin.snoc (α := fun _ : Fin (m + 2) => Fin (m + 2)) (e ∘ g) b) : f = g := by
    funext i
    apply e.injective
    have hh := congrFun he i.castSucc
    simpa only [Fin.snoc_castSucc, Function.comp_apply] using hh
  cases l with
  | lt =>
    apply recover Fin.castSuccOrderEmb (Fin.last (m+1)) (Fin.last (m+1))
    exact h _ _ (realizes_cast hf _ _ (compare_lt_iff_lt.mpr (Fin.castSucc_lt_last _)))
      (realizes_cast hg _ _ (compare_lt_iff_lt.mpr (Fin.castSucc_lt_last _)))
  | eq =>
    apply recover Fin.castSuccOrderEmb (f (Fin.last m)).castSucc (g (Fin.last m)).castSucc
    exact h _ _ (realizes_cast hf _ _ (compare_eq_iff_eq.mpr rfl))
      (realizes_cast hg _ _ (compare_eq_iff_eq.mpr rfl))
  | gt => exact recover (Fin.succOrderEmb _) 0 0 (h _ _ (realizes_shift hf) (realizes_shift hg))

-- If a final ascent is forced, appending the minimal successor or the new largest
-- spot must give the same realization. The prefix therefore already used all ranks.
private lemma rigid_ascent {m : ℕ} {w : Fin m → Ordering} (h : Rigid (Fin.snoc w .lt)) :
    ∀ i, w i = .lt := by
  obtain ⟨f, hf, htop⟩ := realizes_with_bounded_end m w
  let b := f (Fin.last m)
  have he := h _ _ (realizes_cast hf b.succ .lt (compare_lt_iff_lt.mpr Fin.castSucc_lt_succ))
    (realizes_cast hf (Fin.last (m + 1)) .lt (compare_lt_iff_lt.mpr (Fin.castSucc_lt_last _)))
  have hl := congrFun he (Fin.last (m + 1))
  simp only [Fin.snoc_last] at hl
  exact htop (Nat.succ.inj (congrArg Fin.val hl))

-- A word with no descents is realized monotonically, so any ascent makes the last value positive.
private lemma mono_of_no_descent {m : ℕ} {w : Fin m → Ordering}
    {f : Fin (m + 1) → Fin (m + 1)} (hf : Realizes w f) (h : ∀ i, w i ≠ .gt) : Monotone f := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact le_of_not_gt fun he => h i ((hf.2 i).symm.trans (compare_gt_iff_gt.mpr he))

private lemma rigid_no_mixed (m : ℕ) (w : Fin m → Ordering) (h : Rigid w)
    (ha : ∃ i, w i = .lt) : ∀ i, w i ≠ .gt := by
  induction m with
  | zero => exact fun i => i.elim0
  | succ m ih =>
    let u := Fin.init w
    let l := w (Fin.last m)
    have he : Fin.snoc u l = w := Fin.snoc_init_self (q := w)
    have hr : Rigid (Fin.snoc u l) := he.symm ▸ h
    have hru := rigid_init hr
    have leftA (hl : l ≠ .lt) : ∃ i, u i = .lt := by
      obtain ⟨j, hj⟩ := ha
      by_cases e : j = Fin.last m
      · exact (hl ((congrArg w e).symm.trans hj)).elim
      · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last e
        exact ⟨i, hj⟩
    intro i
    cases hl : l with
    | lt =>
      have hall := rigid_ascent (hl ▸ hr : Rigid (Fin.snoc u .lt))
      refine Fin.lastCases (by change l ≠ .gt; simp [hl]) (fun j => ?_) i
      exact fun hg => Ordering.noConfusion ((hall j).symm.trans hg)
    | eq =>
      have hm := ih u hru (leftA (by simp [hl]))
      exact Fin.lastCases (by change l ≠ .gt; simp [hl]) (fun j => hm j) i
    | gt =>
      obtain hA := leftA (by simp [hl])
      have hm := ih u hru hA
      obtain ⟨f, hf, _⟩ := realizes_with_bounded_end m u
      obtain ⟨j, hj⟩ := hA
      have hs := compare_lt_iff_lt.mp ((hf.2 j).trans hj)
      have hlast := mono_of_no_descent hf hm (Fin.le_last j.succ)
      have hp : 0 < (f (Fin.last m)).val := by
        have hs' := Fin.lt_def.mp hs; have hh := Fin.le_def.mp hlast; omega
      have hr' : Rigid (Fin.snoc u .gt) := hl ▸ hr
      have clash := hr' _ _ (realizes_cast hf 0 .gt (compare_gt_iff_gt.mpr hp)) (realizes_shift hf)
      have hc := congrFun clash (Fin.last m).castSucc
      simp only [Fin.snoc_castSucc, Function.comp_apply] at hc
      exact (Fin.castSucc_lt_succ.ne hc).elim

private def flipWord {m : ℕ} (w : Fin m → Ordering) (i : Fin m) : Ordering := (w i.rev).swap

private lemma flip_realizes {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)} {w : Fin m → Ordering}
    (hf : Realizes w f) : Realizes (flipWord w) (f ∘ Fin.rev) := by
  constructor
  · intro k
    have hc : (Finset.univ.filter (fun i : Fin (m + 1) => k ≤ f i.rev)).card =
        (Finset.univ.filter (fun i => k ≤ f i)).card :=
      Finset.card_equiv Fin.revPerm fun i => by simp
    exact hc.trans_le (hf.1 k)
  · intro i
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, flipWord]
    have h := hf.2 i.rev
    cases e : w i.rev with
    | lt => exact compare_gt_iff_gt.mpr (compare_lt_iff_lt.mp (h.trans e))
    | eq => exact compare_eq_iff_eq.mpr (compare_eq_iff_eq.mp (h.trans e)).symm
    | gt => exact compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp (h.trans e))

private lemma flip_flip {m : ℕ} (w : Fin m → Ordering) : flipWord (flipWord w) = w := by
  funext i
  simp [flipWord]

private lemma rigid_flip {m : ℕ} {w : Fin m → Ordering} (h : Rigid w) : Rigid (flipWord w) := by
  intro f g hf hg
  have a := flip_realizes hf
  have b := flip_realizes hg
  rw [flip_flip] at a b
  have e := h _ _ a b
  funext i
  simpa using congrFun e i.rev

-- Reversing the comparisons interchanges the two blocks and exchanges ascents and descents.
private lemma flip_shape {m : ℕ} {w : Fin m → Ordering} :
    (IsAstarTstar (flipWord w)) ↔ IsTstarDstar w := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨m - k, fun i => ?_⟩
    have hv := i.isLt
    have hr : i.rev.val = m - (i.val + 1) := rfl
    constructor
    · intro hi
      have e := (h i.rev).2 (by omega)
      simpa [flipWord] using congrArg Ordering.swap e
    · intro hi
      have e := (h i.rev).1 (by omega)
      simpa [flipWord] using congrArg Ordering.swap e
  · rintro ⟨k, h⟩
    refine ⟨m - k, fun i => ?_⟩
    have hv := i.isLt
    have hr : i.rev.val = m - (i.val + 1) := rfl
    constructor
    · intro hi
      simp [flipWord, (h i.rev).2 (by omega)]
    · intro hi
      simp [flipWord, (h i.rev).1 (by omega)]

-- A rigid word with no descents is a string of ascents followed by ties. An ascent
-- can be appended only to an all-ascent prefix; a final tie preserves the cut.
private lemma ascending_shape (m : ℕ) (w : Fin m → Ordering) (hr : Rigid w)
    (hd : ∀ j, w j ≠ .gt) : IsAstarTstar w := by
  induction m with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ m ih =>
    let u := Fin.init w
    let l := w (Fin.last m)
    have he : Fin.snoc u l = w := Fin.snoc_init_self (q := w)
    have h := he.symm ▸ hr
    cases hl : l with
    | gt => exact (hd (Fin.last m) hl).elim
    | lt =>
      have hall := rigid_ascent (hl ▸ h : Rigid (Fin.snoc u .lt))
      refine ⟨m + 1, fun i => ⟨fun _ => ?_, fun hi => (not_le_of_gt i.isLt hi).elim⟩⟩
      exact Fin.lastCases hl (fun j => hall j) i
    | eq =>
      obtain ⟨k, hk⟩ := ih u (rigid_init h) (fun j => hd j.castSucc)
      refine ⟨min m k, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact ⟨fun hlt => (not_lt_of_ge (Nat.min_le_left m k) hlt).elim, fun _ => hl⟩
      · change (j.val < min m k → u j = .lt) ∧ (min m k ≤ j.val → u j = .eq)
        have hj := j.isLt
        exact ⟨fun hlt => (hk j).1 (by omega), fun hle => (hk j).2 (by omega)⟩

-- In a sorted parking function the entry of rank i cannot exceed i: otherwise at most
-- the i earlier cars could prefer a spot at or below i.
private lemma monotone_parking_le {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : IsParkingFunction (m + 1) f) (hm : Monotone f) (i : Fin (m + 1)) : f i ≤ i := by
  by_contra! h
  have cap := (isParkingFunction_iff_card_filter_le _ _).mp hf i
  have sub : (Finset.univ.filter fun j => f j ≤ i) ⊆ Finset.Iio i := by
    intro j hj
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun hij =>
      (not_le_of_gt h) ((hm hij).trans (Finset.mem_filter.mp hj).2))
  have bound := Finset.card_le_card sub
  rw [Fin.card_Iio] at bound
  omega

private lemma ascending_values {m k : ℕ} {w : Fin m → Ordering}
    (hk : ∀ i : Fin m, (i.val < k → w i = .lt) ∧ (k ≤ i.val → w i = .eq))
    {f : Fin (m + 1) → Fin (m + 1)} (hf : Realizes w f) (i : Fin (m + 1)) :
    (f i).val = min i.val k := by
  have mono := mono_of_no_descent hf (fun j => by
    rcases lt_or_ge j.val k with h | h <;> simp [(hk j).1, (hk j).2, h])
  have bound := monotone_parking_le hf.1 mono
  induction i using Fin.induction with
  | zero =>
    have h := Fin.le_def.mp (bound 0)
    simpa using h
  | succ j ih =>
    have h := Fin.le_def.mp (bound j.succ)
    change (f j.castSucc).val = min j.val k at ih
    change (f j.succ).val = min (j.val + 1) k
    change (f j.succ).val ≤ j.val + 1 at h
    rcases lt_or_ge j.val k with hj | hj
    · have he := Fin.lt_def.mp (compare_lt_iff_lt.mp ((hf.2 j).trans ((hk j).1 hj)))
      omega
    · have he := congrArg Fin.val (compare_eq_iff_eq.mp ((hf.2 j).trans ((hk j).2 hj)))
      omega

/-- **Statistic encodings with a unique parking function.** The statistic encoding of a parking
function $(a_1, \dots, a_n)$ is the word $w_1 \cdots w_{n-1}$ over $\{A, D, T\}$ with $w_i = A$ if
$a_i < a_{i+1}$, $w_i = D$ if $a_i > a_{i+1}$ and $w_i = T$ if $a_i = a_{i+1}$. For every
$n \in \mathbb{N}$, a word over $\{A, D, T\}$ with one letter for each $1 \le i \le n - 1$ is the
statistic encoding of exactly one parking function of length $n$ if and only if it consists of
$A$'s followed by $T$'s or of $T$'s followed by $D$'s (either block may be empty).

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 52
(`jis-2024-24.8.6-thm-52`), for $n \ge 1$. The case $n = 0$, in which the empty comparison
word encodes the unique empty parking function, is derived here. -/
public theorem unique_parkingFunction_statEnc_iff (n : ℕ)
    (w : Fin (n - 1) → Ordering) :
    (∃! f : Fin n → Fin n, IsParkingFunction n f ∧ statEnc n f = w) ↔
      (IsAstarTstar w) ∨ IsTstarDstar w := by
  cases n with
  | zero =>
    constructor
    · exact fun _ => Or.inl ⟨0, fun i => i.elim0⟩
    · intro _
      exact ⟨id, ⟨fun k => k.elim0, funext fun i => i.elim0⟩,
        fun g _ => funext fun i => i.elim0⟩
  | succ m =>
    change (∃! f : Fin (m + 1) → Fin (m + 1), IsParkingFunction (m + 1) f ∧ _ = w) ↔ _
    have spec (f : Fin (m + 1) → Fin (m + 1)) :
        (IsParkingFunction (m + 1) f ∧ statEnc (m + 1) f = w) ↔ Realizes w f :=
      and_congr_right fun _ => ⟨fun h => congrFun h, fun h => funext h⟩
    constructor
    · rintro ⟨f, _, only⟩
      have hr : Rigid w := fun g g' hg hg' =>
        (only g ((spec g).mpr hg)).trans (only g' ((spec g').mpr hg')).symm
      by_cases ha : ∃ j, w j = .lt
      · exact Or.inl (ascending_shape m w hr (rigid_no_mixed m w hr ha))
      · apply Or.inr
        apply flip_shape.mp
        apply ascending_shape m _ (rigid_flip hr)
        intro j he
        apply ha
        refine ⟨j.rev, ?_⟩
        simpa [flipWord] using congrArg Ordering.swap he
    · intro shape
      obtain ⟨f, hf, _⟩ := realizes_with_bounded_end m w
      refine ⟨f, (spec f).mpr hf, fun g hg => ?_⟩
      have hg' := (spec g).mp hg
      rcases shape with ⟨k, hk⟩ | hd
      · funext i
        exact Fin.ext ((ascending_values hk hg' i).trans (ascending_values hk hf i).symm)
      · obtain ⟨k, hk⟩ := flip_shape.mpr hd
        funext i
        apply Fin.ext
        have h := (ascending_values hk (flip_realizes hg') i.rev).trans
          (ascending_values hk (flip_realizes hf) i.rev).symm
        simpa using h

end MetaMathlibExt

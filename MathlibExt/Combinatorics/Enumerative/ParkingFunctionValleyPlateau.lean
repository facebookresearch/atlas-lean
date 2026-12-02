/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction

/-!
# Valley plateaus and sorted rearrangements of uniquely encoded parking functions

## References

* Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton, Alex Moon,
  John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking Functions*,
  Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemmas 49–51, pp. 30–31.
  The sorted-rearrangement argument closes gaps and raises the maximum while preserving
  adjacent comparisons, as in the value modification for `unique_statEnc_valley_plateau_eq_one`.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- Statistic encoding of `f : Fin n → Fin n`: `compare a_i a_{i+1}` for `i ∈ [n-1]`. -/
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

/-- **Valley plateaus of a uniquely encoded parking function equal $1$.** For a map
$g : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$, its statistic encoding is the word of length
$n - 1$ whose $k$-th letter, for $1 \le k \le n - 1$, is $<$, $=$ or $>$ according as
$g(k-1) < g(k)$, $g(k-1) = g(k)$ or $g(k-1) > g(k)$. Let $f$ be a parking function of length $n$
such that every parking function of length $n$ with the same statistic encoding as $f$ equals
$f$, and write $\alpha_k = f(k-1) + 1$ for $1 \le k \le n$. If $2 \le i \le j \le n - 1$,
$\alpha_{i-1} > \alpha_i$, $\alpha_k = \alpha_i$ for every $k$ with $i \le k \le j$, and
$\alpha_j < \alpha_{j+1}$, then $\alpha_k = 1$ for every $k$ with $i \le k \le j$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 51
(`jis-2024-24.8.6-lem-51`). -/
public theorem unique_statEnc_valley_plateau_eq_one (n : ℕ) (f : Fin n → Fin n)
    (hf : IsParkingFunction n f)
    (huniq : ∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f)
    (a b c d : Fin n) (hab : a.val + 1 = b.val) (hbc : b ≤ c) (hcd : c.val + 1 = d.val)
    (hfa : f b < f a) (hconst : ∀ k : Fin n, b ≤ k → k ≤ c → f k = f b) (hfd : f c < f d) :
    ∀ k : Fin n, b ≤ k → k ≤ c → (f k : ℕ) = 0 := by
  let zero : Fin n := ⟨0, Nat.zero_lt_of_lt b.isLt⟩
  let g (k : Fin n) : Fin n := if b.val ≤ k.val ∧ k.val ≤ c.val then zero else f k
  have hdown (k : Fin n) : g k ≤ f k := by
    by_cases hk : b.val ≤ k.val ∧ k.val ≤ c.val
    · rw [show g k = zero from ite_eq_left hk]
      exact Nat.zero_le _
    · rw [show g k = f k from ite_eq_right hk]
  have hg : IsParkingFunction n g := by
    rw [isParkingFunction_iff_card_filter_ge] at hf ⊢
    intro k
    refine (Finset.card_le_card ?_).trans (hf k)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hdown i)
  have hencode : statEnc n g = statEnc n f := by
    funext k
    let i : Fin n := ⟨k.val, by have := k.isLt; omega⟩
    let j : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    change compare (g i).val (g j).val = compare (f i).val (f j).val
    have hij : i.val + 1 = j.val := rfl
    by_cases hi : b.val ≤ i.val ∧ i.val ≤ c.val
    · by_cases hj : b.val ≤ j.val ∧ j.val ≤ c.val
      · rw [show g i = zero from ite_eq_left hi, show g j = zero from ite_eq_left hj,
          hconst i hi.1 hi.2, hconst j hj.1 hj.2]
        rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
      · have hic : i = c := Fin.ext (by omega)
        have hjd : j = d := Fin.ext (by omega)
        rw [hjd] at hj
        rw [hic, hjd]
        have hgcd : g c < g d := by
          rw [show g d = f d from ite_eq_right hj]
          exact lt_of_le_of_lt (hdown c) hfd
        exact (Nat.compare_eq_lt.mpr hgcd).trans (Nat.compare_eq_lt.mpr hfd).symm
    · by_cases hj : b.val ≤ j.val ∧ j.val ≤ c.val
      · have hia : i = a := Fin.ext (by omega)
        have hjb : j = b := Fin.ext (by omega)
        rw [hia] at hi
        rw [hia, hjb]
        have hgba : g b < g a := by
          rw [show g a = f a from ite_eq_right hi]
          exact lt_of_le_of_lt (hdown b) hfa
        exact (Nat.compare_eq_gt.mpr hgba).trans (Nat.compare_eq_gt.mpr hfa).symm
      · rw [show g i = f i from ite_eq_right hi, show g j = f j from ite_eq_right hj]
  have hb : f b = zero :=
    (congrFun (huniq g hg hencode) b).symm.trans (ite_eq_left ⟨le_rfl, hbc⟩)
  intro k hk hkc
  rw [hconst k hk hkc, hb]

set_option quotPrecheck false in
local notation "IsAstarTstar" w:max =>
  ∃ k : ℕ, ∀ i, (i.val < k → w i = Ordering.lt) ∧ (k ≤ i.val → w i = Ordering.eq)

-- Only the ordering on the occupied values matters for the statistic encoding.
private lemma statEnc_comp_of_strictMonoOn {n : ℕ} (f φ : Fin n → Fin n)
    (hφ : StrictMonoOn φ (Set.range f)) : statEnc n (φ ∘ f) = statEnc n f := by
  funext k
  let i : Fin n := ⟨k.val, by have := k.isLt; omega⟩
  let j : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  change compare (φ (f i)) (φ (f j)) = compare (f i) (f j)
  rcases lt_trichotomy (f i) (f j) with hij | hij | hji
  · rw [compare_lt_iff_lt.mpr hij, compare_lt_iff_lt.mpr (hφ ⟨i, rfl⟩ ⟨j, rfl⟩ hij)]
  · rw [hij, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr hji, compare_gt_iff_gt.mpr (hφ ⟨j, rfl⟩ ⟨i, rfl⟩ hji)]

-- Closing a gap improves the parking inequalities without changing any comparison.
private lemma downwardClosed_range_of_unique_statEnc {n : ℕ} {f : Fin n → Fin n}
    (hf : IsParkingFunction n f)
    (huniq : ∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f)
    {p q : Fin n} (hqp : q < p) (hp : p ∈ Set.range f) : q ∈ Set.range f := by
  by_contra hq
  let φ (x : Fin n) : Fin n := if q < x then ⟨x.val - 1, by have := x.isLt; omega⟩ else x
  have hφ : StrictMonoOn φ (Set.range f) := by
    intro x hx y _ hxy
    have hxq : x ≠ q := fun he => hq (he ▸ hx)
    by_cases hqy : q < y
    · rw [show φ y = _ from ite_eq_left hqy]
      by_cases hqx : q < x
      · rw [show φ x = _ from ite_eq_left hqx]
        change x.val - 1 < y.val - 1
        omega
      · rw [show φ x = x from ite_eq_right hqx]
        change x.val < y.val - 1
        have hxne : x.val ≠ q.val := fun he => hxq (Fin.ext he)
        omega
    · have hqx : ¬ q < x := fun h => hqy (h.trans hxy)
      simpa only [φ, ite_eq_right hqx, ite_eq_right hqy] using hxy
  have hg : IsParkingFunction n (φ ∘ f) := by
    rw [isParkingFunction_iff_card_filter_le] at hf ⊢
    intro k
    refine (hf k).trans (Finset.card_le_card ?_)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    have hdown (x : Fin n) : φ x ≤ x := by
      by_cases hx : q < x
      · rw [show φ x = _ from ite_eq_left hx]
        exact Nat.sub_le ..
      · rw [show φ x = x from ite_eq_right hx]
    exact (hdown _).trans hi
  obtain ⟨i, hi⟩ := hp
  have he := congrFun (huniq _ hg (statEnc_comp_of_strictMonoOn f φ hφ)) i
  change φ (f i) = f i at he
  rw [hi, show φ p = _ from ite_eq_left hqp] at he
  have := congrArg Fin.val he
  change p.val - 1 = p.val at this
  omega

-- If enough cars are strictly below a maximum, raising it is another valid encoding.
private lemma not_unique_statEnc_of_large_lower_tail {n : ℕ} {f : Fin n → Fin n}
    (hf : IsParkingFunction n f) {m : Fin n} (hm : m ∈ Set.range f) (hmax : ∀ i, f i ≤ m)
    (hcard : m.val + 1 ≤ (Finset.univ.filter fun i => f i < m).card) :
    ¬ (∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f) := by
  intro huniq
  obtain ⟨j, hj⟩ := hm
  have hjnot : j ∉ (Finset.univ.filter fun i => f i < m) := by simp [hj]
  have hn := Finset.card_le_univ (insert j (Finset.univ.filter fun i => f i < m))
  rw [Finset.card_insert_of_notMem hjnot, Fintype.card_fin] at hn
  let m' : Fin n := ⟨m.val + 1, by omega⟩
  let φ (x : Fin n) : Fin n := if x = m then m' else x
  have hφ : StrictMonoOn φ (Set.range f) := by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy
    have hx : f i ≠ m := ((hxy.trans_le (hmax j))).ne
    by_cases hy : f j = m
    · simp only [φ, ite_eq_right hx, ite_eq_left hy]
      exact (hxy.trans_le (hmax j)).trans (show m < m' from Nat.lt_succ_self _)
    · simpa only [φ, ite_eq_right hx, ite_eq_right hy] using hxy
  have hg : IsParkingFunction n (φ ∘ f) := by
    refine (isParkingFunction_iff_card_filter_le _ _).2 fun k => ?_
    rcases lt_trichotomy k m with hk | rfl | hk
    · have he (i : Fin n) : φ (f i) ≤ k ↔ f i ≤ k := by
        by_cases hi : f i = m
        · simp [φ, hi, not_le.mpr hk, not_le.mpr (hk.trans (show m < m' from Nat.lt_succ_self _))]
        · simp [φ, hi]
      simpa only [Function.comp_apply, he] using
        (isParkingFunction_iff_card_filter_le _ _).1 hf k
    · refine hcard.trans (Finset.card_le_card ?_)
      intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [Function.comp_apply, φ, ite_eq_right hlt.ne] using hlt.le⟩
    · have hall (i : Fin n) : φ (f i) ≤ k := by
        by_cases hi : f i = m
        · simp only [φ, ite_eq_left hi]
          exact hk
        · simpa only [φ, ite_eq_right hi] using (hmax i).trans hk.le
      simpa only [Function.comp_apply, hall, Finset.filter_true, Finset.card_univ,
        Fintype.card_fin] using Nat.succ_le_of_lt k.isLt
  have he := congrFun (huniq _ hg (statEnc_comp_of_strictMonoOn f φ hφ)) j
  change φ (f j) = f j at he
  rw [hj, show φ m = m' from ite_eq_left rfl] at he
  exact (show m < m' from Nat.lt_succ_self _).ne he.symm

/-- **The sorted rearrangement of a uniquely encoded parking function.** The statistic encoding
of $f : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$ is the word over $\{A, D, T\}$ whose letter at
each position $0 \le i \le n - 2$ is $A$, $D$ or $T$ according as $f(i) < f(i+1)$,
$f(i) > f(i+1)$ or $f(i) = f(i+1)$. Let $f$ be a parking function of length $n$ such that every
parking function of length $n$ with the same statistic encoding equals $f$, and let
$\beta : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$ be nondecreasing and take each value as often
as $f$ does. Then the statistic encoding of $\beta$ consists of $A$'s followed by $T$'s (either
block may be empty).

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 50
(`jis-2024-24.8.6-lem-50`). -/
public theorem unique_statEnc_sorted_form (n : ℕ) (f : Fin n → Fin n)
    (hf : IsParkingFunction n f)
    (huniq : ∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f)
    (β : Fin n → Fin n) (hβ : Monotone β)
    (hβf : Finset.univ.val.map β = Finset.univ.val.map f) :
    IsAstarTstar (statEnc n β) := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨0, fun i => i.elim0⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let m := β last
  have hmaxβ (i : Fin n) : β i ≤ m := hβ (show i.val ≤ last.val by
    have := i.isLt
    change i.val ≤ n - 1
    omega)
  have hrange (x : Fin n) : x ∈ Set.range β ↔ x ∈ Set.range f := by
    have he := Iff.of_eq (congrArg (fun s : Multiset (Fin n) => x ∈ s) hβf)
    simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range]
      using he
  have hm : m ∈ Set.range f := (hrange m).mp ⟨last, rfl⟩
  have hmaxf (i : Fin n) : f i ≤ m := by
    obtain ⟨j, hj⟩ := (hrange (f i)).mpr ⟨i, rfl⟩
    exact hj ▸ hmaxβ j
  let lower (g : Fin n → Fin n) := Finset.univ.filter fun i => g i < m
  have himage : (lower β).image β = Finset.Iio m := by
    ext x
    simp only [lower, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Iio]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := (hrange x).mpr (downwardClosed_range_of_unique_statEnc hf huniq hx hm)
      exact ⟨i, hx, rfl⟩
  have hcount (g : Fin n → Fin n) : (lower g).card =
      ((Finset.univ.val.map g).filter (· < m)).card := by
    simp only [Multiset.filter_map, Multiset.card_map]
    rfl
  -- A repeated value below the maximum would leave room to raise that maximum.
  have hinj : Set.InjOn β (lower β) := by
    apply Finset.card_image_iff.mp
    have hle := Finset.card_image_le (s := lower β) (f := β)
    rw [himage, Fin.card_Iio] at hle ⊢
    by_contra! hne
    have hlarge : m.val + 1 ≤ (lower f).card := by
      rw [hcount f, ← hβf, ← hcount β]
      omega
    exact not_unique_statEnc_of_large_lower_tail hf hm hmaxf hlarge huniq
  let left (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let right (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  have hle (i : Fin (n - 1)) : β (left i) ≤ β (right i) := hβ (Nat.le_succ _)
  have htie (i : Fin (n - 1)) (he : β (left i) = β (right i)) : β (left i) = m := by
    apply (hmaxβ _).eq_or_lt.resolve_right
    intro hlt
    have hi : left i ∈ lower β := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hj : right i ∈ lower β := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hlt⟩
    exact (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val (hinj hi hj he))
  by_cases ht : ∃ k : ℕ, ∃ i : Fin (n - 1), i.val = k ∧ β (left i) = β (right i)
  · obtain ⟨j, hj, he⟩ := Nat.find_spec ht
    refine ⟨Nat.find ht, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · apply compare_lt_iff_lt.mpr ((hle i).lt_of_ne ?_)
      exact fun h => (Nat.not_lt_of_ge (Nat.find_min' ht ⟨i, rfl, h⟩)) hi
    · have hjle : left j ≤ left i := by
        change j.val ≤ i.val
        omega
      have hfull := (htie j he).symm.trans_le (hβ hjle)
      exact compare_eq_iff_eq.mpr (le_antisymm (hle i) ((hmaxβ _).trans hfull))
  · refine ⟨n, fun i => ⟨fun _ => ?_, fun hi => ?_⟩⟩
    · exact compare_lt_iff_lt.mpr ((hle i).lt_of_ne fun h => ht ⟨i.val, i, rfl, h⟩)
    · have := i.isLt
      omega

end MetaMathlibExt

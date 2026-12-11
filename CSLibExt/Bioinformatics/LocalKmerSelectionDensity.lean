/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.MinHash
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local selection of word occurrences

A selection method returns positions, rather than word values: two equal words at different
positions are different occurrences. Shifting the finite sets returned on windows models the
union in Shaw and Yu, *Theory of local k-mer selection with applications to long-read alignment*,
§2. The deterministic results apply to supplied rankings, breaking ties at the leftmost position.
Density estimates for syncmers use an independent uniform random order, not a lexicographic order.
All positions in this module start at zero.

## References

* J. Shaw and Y. W. Yu, *Theory of local k-mer selection with applications to long-read
  alignment*, Bioinformatics 38 (2022), 4659–4669, Definitions 1–7, Theorems 1–2 and Table 2.
* S. Schleimer, D. S. Wilkerson and A. Aiken, *Winnowing: local algorithms for document
  fingerprinting*, Proceedings of ACM SIGMOD (2003), 76–85 (charging argument).

The coordinate-marginal and overlapping-repeat counts adapt the corresponding finite-word
arguments of the `ModMinimizer` module. The permutation count uses `MinHash.card_minHash_collision`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.LocalKmerSelectionDensity

open Finset Filter Topology
open scoped BigOperators

variable {α β : Type*} {k s d n : ℕ}

/-- The length-`l` substring at zero-based start `i` in a word of length `n`, given `i+l ≤ n`.
This is `S[i,l]` in Shaw and Yu, §2.1, with zero-based indexing. -/
def subword {l n : ℕ} (S : Fin n → α) (i : ℕ) (h : i + l ≤ n) : Fin l → α :=
  fun j => S ⟨i + j, by have := j.isLt; omega⟩

private theorem subword_self (S : Fin n → α) : subword S 0 (l := n) (by omega) = S := by
  funext j
  simp [subword]

private theorem subword_subword {a b i j : ℕ} (S : Fin n → α) (hi : i + a ≤ n)
    (hj : j + b ≤ a) : subword (subword S i hi) j hj = subword S (i + j) (by omega) := by
  funext t
  simp [subword, Nat.add_assoc]

/-- A method of positive word length `k` assigns each finite string a finite set of starts `i`
with `i+k ≤ n`. The pair at a start has word `subword S i`; it is therefore determined by `i`.
This is the positional representation of Shaw and Yu, Definition 1. -/
structure Method (α : Type*) (k : ℕ) where
  positive : 0 < k
  positions : {n : ℕ} → (Fin n → α) → Finset ℕ
  valid : ∀ {n : ℕ} (S : Fin n → α) {i}, i ∈ positions S → i + k ≤ n

/-- For positive `q`, on every string of length at least `k+(q-1)`, selection is precisely
membership in a shifted selection on one such window. Shaw and Yu, Definition 2. -/
def IsLocal (f : Method α k) (q : ℕ) : Prop :=
  0 < q ∧ ∀ {n} (S : Fin n → α), k + (q - 1) ≤ n → ∀ p, p ∈ f.positions S ↔
    ∃ i, ∃ h : i + (k + (q - 1)) ≤ n, ∃ z ∈ f.positions (subword S i h), i + z = p

/-- For a positive window size `r`, every word with exactly `r` consecutive `k`-mers has a
selected position. Shaw and Yu, Definition 3 (the nonempty-selection condition). -/
def WindowGuarantee (f : Method α k) (r : ℕ) : Prop :=
  0 < r ∧ ∀ S : Fin (k + (r - 1)) → α, (f.positions S).Nonempty

/-- Two valid, equal length-`k+q-1` windows in possibly different strings preserve every start
selected on the common window, at the corresponding translated positions in both strings, for
a `q`-local method. Shaw and Yu, Theorem 1, retaining the positions. -/
theorem common_window {q m i j z : ℕ} {f : Method α k} (hf : IsLocal f q)
    (S : Fin n → α) (T : Fin m → α) (hi : i + (k + (q - 1)) ≤ n)
    (hj : j + (k + (q - 1)) ≤ m) (same : subword S i hi = subword T j hj)
    (hz : z ∈ f.positions (subword S i hi)) :
    i + z ∈ f.positions S ∧ j + z ∈ f.positions T :=
  ⟨(hf.2 S (by omega) _).2 ⟨i, hi, z, hz, rfl⟩,
   (hf.2 T (by omega) _).2 ⟨j, hj, z, same ▸ hz, rfl⟩⟩


/-- If a `q`-local method has the `r`-window guarantee and `q ≤ r`, every full `r`-window
embedded at `i` contains a selected occurrence of the ambient string, wholly inside that window.
Derived here from Shaw and Yu, Definitions 2 and 3; `q ≤ r` lets locality apply to the window. -/
theorem selected_in_window {q r i : ℕ} {f : Method α k} (hl : IsLocal f q)
    (hg : WindowGuarantee f r) (hqr : q ≤ r) (S : Fin n → α)
    (hi : i + (k + (r - 1)) ≤ n) :
    ∃ p ∈ f.positions S, i ≤ p ∧ p + k ≤ i + (k + (r - 1)) := by
  let W := subword S i hi
  obtain ⟨z, hz⟩ := hg.2 W
  have hz' := f.valid W hz
  obtain ⟨u, hu, j, hj, he⟩ := (hl.2 W (by omega) z).mp hz
  refine ⟨i + z, (hl.2 S (by omega) _).mpr ⟨i + u, by omega, j, ?_, by omega⟩,
    by omega, by omega⟩
  simpa only [W, subword_subword] using hj

/-- A one-local method selects `p` in any input exactly when the `k`-mer at `p` fits and its
isolated word selects position zero. Shaw and Yu, Definition 2 with `q=1`; the short-input case
follows from validity of selected starts. -/
theorem oneLocal_iff_at {f : Method α k} (hf : IsLocal f 1) (S : Fin n → α) (p : ℕ) :
    p ∈ f.positions S ↔ ∃ h : p + k ≤ n, 0 ∈ f.positions (subword S p h) := by
  by_cases hkn : k ≤ n
  · have H := hf.2 S (by simpa using hkn) p
    simp only [Nat.sub_self, Nat.add_zero] at H
    rw [H]
    constructor
    · rintro ⟨i, hi, z, hz, rfl⟩
      have := f.valid (subword S i hi) hz
      obtain rfl : z = 0 := by omega
      simpa using ⟨hi, hz⟩
    · rintro ⟨h, hz⟩
      exact ⟨p, h, 0, hz, by simp⟩
  · constructor
    · intro h; have := f.valid S h; omega
    · rintro ⟨h, _⟩; omega


/-- Extend a rule on words of length `k+d` by shifting and taking the union over all full windows;
its outputs are offsets `0,…,d`. There are no selected positions before a full window fits.
This construction implements Shaw and Yu, Definition 2, with `q=d+1` and positive `k`. -/
def extend (hk : 0 < k) (d : ℕ) (rule : (Fin (k + d) → α) → Finset (Fin (d + 1))) : Method α k where
  positive := hk
  positions {n} S := univ.biUnion fun i : Fin (n + 1 - (k + d)) =>
    (rule (subword S i (by have := i.isLt; omega))).image fun j => i.val + j.val
  valid S := by
    intro p hp
    simp only [mem_biUnion, mem_univ, true_and, mem_image] at hp
    obtain ⟨i, j, _, rfl⟩ := hp
    have := i.isLt
    have := j.isLt
    omega

private theorem mem_extend {hk : 0 < k} {rule : (Fin (k + d) → α) → Finset (Fin (d + 1))}
    {S : Fin n → α} {p : ℕ} : p ∈ (extend hk d rule).positions S ↔
    ∃ i, ∃ h : i + (k + d) ≤ n, ∃ j ∈ rule (subword S i h), i + j.val = p := by
  simp only [extend, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    exact ⟨i, by have := i.isLt; omega, j, hj, rfl⟩
  · rintro ⟨i, h, j, hj, rfl⟩
    exact ⟨⟨i, by omega⟩, j, hj, rfl⟩

private theorem mem_exact {hk : 0 < k} {rule : (Fin (k + d) → α) → Finset (Fin (d + 1))}
    {S : Fin (k + d) → α} {p : ℕ} : p ∈ (extend hk d rule).positions S ↔
    ∃ j ∈ rule S, j.val = p := by
  rw [mem_extend]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨j, by simpa only [subword_self] using hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨0, by omega, j, by simpa only [subword_self] using hj, by simp⟩

/-- For positive `k`, the extension of any set-valued rule on `k+d` letters is `(d+1)`-local.
Derived from the shifted-union construction of Shaw and Yu, Definition 2. -/
theorem isLocal_extend (hk : 0 < k) (d : ℕ) (rule : (Fin (k + d) → α) → Finset (Fin (d + 1))) :
    IsLocal (extend hk d rule) (d + 1) := by
  refine ⟨by omega, ?_⟩
  intro n S _ p
  simp only [Nat.add_sub_cancel, mem_extend (S := S), mem_exact]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, hi, j.val, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨i, hi, _, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩

/-- For a positive word length `k`, select exactly the occurrences whose own `k`-mer satisfies
`P`. This is the one-local construction in Shaw and Yu, §2.1. -/
def pointwise (hk : 0 < k) (P : (Fin k → α) → Prop) [DecidablePred P] : Method α k :=
  extend hk 0 fun S => if P S then {0} else ∅

private theorem mem_pointwise (hk : 0 < k) (P : (Fin k → α) → Prop) [DecidablePred P]
    (S : Fin n → α) (i : ℕ) : i ∈ (pointwise hk P).positions S ↔
    ∃ h : i + k ≤ n, P (subword S i h) := by
  unfold pointwise
  rw [mem_extend]
  constructor
  · rintro ⟨j, hj, z, hz, rfl⟩
    obtain rfl : z = 0 := Fin.ext (by have := z.isLt; omega)
    simp only [Fin.val_zero, Nat.add_zero]
    exact ⟨hj, by split at hz <;> simp_all⟩
  · rintro ⟨hi, hP⟩
    exact ⟨i, hi, 0, by simp [hP], by simp⟩

/-- In a nonempty finite list of scores indexed by `Fin n`, choose the first index attaining the
smallest score. This realizes the leftmost convention in Shaw and Yu, §2.2.1. -/
def firstMin [LinearOrder β] {n : ℕ} (hn : 0 < n) (a : Fin n → β) : Fin n :=
  (univ.filter fun i => ∀ j, a i ≤ a j).min' (by
    obtain ⟨i, _, hi⟩ := univ.exists_min_image a ⟨⟨0, hn⟩, mem_univ _⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, fun j => hi j (mem_univ _)⟩⟩)

private theorem firstMin_spec [LinearOrder β] {l : ℕ} (hl : 0 < l) (a : Fin l → β) :
    (∀ j, a (firstMin hl a) ≤ a j) ∧ (∀ j < firstMin hl a, a (firstMin hl a) < a j) := by
  let A := univ.filter fun i => ∀ j, a i ≤ a j
  have hm : firstMin hl a ∈ A := Finset.min'_mem _ _
  have h := (mem_filter.mp hm).2
  refine ⟨h, fun j hj => lt_of_le_of_ne (h j) ?_⟩
  intro he
  have hjA : j ∈ A := mem_filter.mpr ⟨mem_univ _, fun t => he ▸ h t⟩
  exact (not_le_of_gt hj) (Finset.min'_le _ _ hjA)

private theorem firstMin_eq [LinearOrder β] {l : ℕ} {hl : 0 < l} {a : Fin l → β} {i : Fin l}
    (hle : ∀ j, a i ≤ a j) (hlt : ∀ j < i, a i < a j) : firstMin hl a = i := by
  obtain ⟨h, hs⟩ := firstMin_spec hl a
  rcases lt_trichotomy (firstMin hl a) i with h' | h' | h'
  · exact False.elim ((not_lt_of_ge (h i)) (hlt _ h'))
  · exact h'
  · exact False.elim ((not_lt_of_ge (hle _)) (hs i h'))

/-- The array of the `d+1` overlapping `s`-mers in `s+d` letters, indexed by their starts.
Shaw and Yu, §2.2.2; it also supplies the array of words in a minimizer window. -/
def mers (s d : ℕ) (S : Fin (s + d) → α) (j : Fin (d + 1)) : Fin s → α :=
  subword S j (by have := j.isLt; omega)

/-- For positive `k`, collect the absolute starts of the leftmost lowest-scoring `k`-mers in all
windows of `d+1` consecutive `k`-mers. Injective scores induce a total order on `k`-mers; scores
preserving a given strict total order recover its minimizer (Shaw and Yu, Definition 5). This
definition also allows distinct `k`-mers to tie, choosing the leftmost occurrence. -/
def minimizer [LinearOrder β] (hk : 0 < k) (d : ℕ) (rank : (Fin k → α) → β) : Method α k :=
  extend hk d fun S => {firstMin (Nat.succ_pos d) (rank ∘ mers k d S)}

/-- For positive `k` and width `d+1`, the minimizer is `(d+1)`-local and selects a position on
every word of length `k+d`. Shaw and Yu, §2.2.1, give these properties for a total order on
`k`-mers. They are proved here for any scoring function into a linearly ordered type, including
ties between distinct `k`-mers, resolved at the leftmost position. -/
theorem minimizer_local_guarantee [LinearOrder β] (hk : 0 < k) (d : ℕ)
    (rank : (Fin k → α) → β) : IsLocal (minimizer hk d rank) (d + 1) ∧
      WindowGuarantee (minimizer hk d rank) (d + 1) := by
  refine ⟨isLocal_extend hk d _, Nat.succ_pos _, ?_⟩
  intro S
  exact ⟨_, mem_exact.mpr ⟨_, mem_singleton_self _, rfl⟩⟩

/-- For positive `s,d`, select an `s+d`-mer exactly when the leftmost minimum among its `d+1`
ranked `s`-mers starts at an offset in the given set. Edgar (2021) introduced syncmers; Shaw and
Yu, §2.2.2 and Definition 7, describe the open (singleton) and closed (`{0,d}`) rules. The
arbitrary offset set and scores allowing ties between distinct `s`-mers are used here. -/
def syncmer [LinearOrder β] (hs : 0 < s) (hd : 0 < d) (rank : (Fin s → α) → β)
    (offsets : Finset (Fin (d + 1))) : Method α (s + d) :=
  pointwise (by omega) fun S => firstMin (Nat.succ_pos d) (rank ∘ mers s d S) ∈ offsets

/-- For positive `s,d`, syncmer selection on `s+d` letters is one-local for every ranking and
every set of offsets. Shaw and Yu, §2.2.2, describe one-locality for the open and closed syncmers
of Edgar (2021); the result for arbitrary offset sets and leftmost score ties is derived here. -/
theorem syncmer_isLocal [LinearOrder β] (hs : 0 < s) (hd : 0 < d) (rank : (Fin s → α) → β)
    (offsets : Finset (Fin (d + 1))) : IsLocal (syncmer hs hd rank offsets) 1 :=
  isLocal_extend (k := s + d) (by omega) 0 (fun S =>
    if firstMin (Nat.succ_pos d) (rank ∘ mers s d S) ∈ offsets then {0} else ∅)

private theorem min_restrict [LinearOrder β] {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (a : Fin l → β) (e : Fin m → Fin l) (he : StrictMono e) (j : Fin m)
    (hj : e j = firstMin hl a) : firstMin hm (a ∘ e) = j := by
  obtain ⟨h, hs⟩ := firstMin_spec hl a
  apply firstMin_eq
  · intro t
    simpa only [Function.comp_apply, hj] using h (e t)
  · intro t ht
    have ht' := he ht
    rw [hj] at ht'
    simpa only [Function.comp_apply, hj] using hs _ ht'

/-- For positive `s,d`, under any ranking the closed syncmer on `s+d` letters has window
guarantee `d`: among `d` consecutive words one selects its first or last `s`-mer. Shaw and Yu,
§2.2.2, state this guarantee for an ordering on `s`-mers; the result for any ranking, with ties
between distinct `s`-mers resolved at the leftmost position, is derived here. The proof restricts
the first minimum of the combined `2d` scores. -/
theorem closed_windowGuarantee [LinearOrder β] (hs : 0 < s) (hd : 0 < d)
    (rank : (Fin s → α) → β) : WindowGuarantee (syncmer hs hd rank {0, Fin.last d}) d := by
  refine ⟨hd, fun S => ?_⟩
  let a (j : Fin (d + d)) := rank (subword S j (l := s) (by have := j.isLt; omega))
  let z := firstMin (by omega : 0 < d + d) a
  let i := if z.val < d then z.val else z.val - d
  have hz := z.isLt
  have hi : i < d := by dsimp [i]; split <;> omega
  have hi' : i + (s + d) ≤ s + d + (d - 1) := by omega
  let e (j : Fin (d + 1)) : Fin (d + d) := ⟨i + j, by have := j.isLt; omega⟩
  have he : StrictMono e := fun _ _ h => Nat.add_lt_add_left h i
  have eqscores : rank ∘ mers s d (subword S i hi') = a ∘ e := by
    funext j
    simp only [Function.comp_apply, mers, subword_subword, a, e]
  refine ⟨i, (mem_pointwise _ _ _ _).mpr ⟨hi', ?_⟩⟩
  change firstMin _ (rank ∘ mers s d (subword S i hi')) ∈ _
  rw [eqscores]
  by_cases hz' : z.val < d
  · have h0 : e 0 = z := by apply Fin.ext; simp [e, i, hz']
    rw [min_restrict _ _ a e he 0 h0]
    simp
  · have hlast : e (Fin.last d) = z := by
      apply Fin.ext
      simp only [e, i, ite_eq_right hz', Fin.val_last]
      omega
    rw [min_restrict _ _ a e he (Fin.last d) hlast]
    simp

/-- On a nonempty alphabet, for positive `s,d` an open syncmer with any nonfirst target `t`
has no positive window guarantee for any ranking: the constant word always breaks ties at zero.
Shaw and Yu, §2.2.2, generalized from the second position. -/
theorem open_no_windowGuarantee [LinearOrder β] (letter : α) (hs : 0 < s) (hd : 0 < d)
    (rank : (Fin s → α) → β) {t : Fin (d + 1)} (ht : t ≠ 0) (r : ℕ) :
    ¬ WindowGuarantee (syncmer hs hd rank {t}) r := by
  rintro ⟨_, h⟩
  obtain ⟨i, hi⟩ := h (fun _ => letter)
  obtain ⟨hi', hsel⟩ := (mem_pointwise _ _ _ _).mp hi
  change firstMin _ (fun _ : Fin (d + 1) => rank (fun _ => letter)) ∈ ({t} : Finset _) at hsel
  have hzero : firstMin (Nat.succ_pos d) (fun _ : Fin (d + 1) => rank (fun _ => letter)) = 0 :=
    firstMin_eq (fun _ => le_rfl) (fun j hj => False.elim (Fin.not_lt_zero j hj))
  exact ht ((mem_singleton.mp hsel).symm.trans hzero)

/-- For a finite nonempty alphabet and a finite nonempty family of methods of the same positive
word length, the mean selected fraction on uniform length-`n` words, also averaging the method
uniformly, tends to `D` as `n` grows. A singleton family gives Shaw and Yu, Definition 4; the
additional independent average models a random order (§2.2). Below length `k`, division by zero
uses the real-field convention. -/
def HasDensity [Fintype α] [Nonempty α] {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : ι → Method α k) (D : ℝ) : Prop :=
  Tendsto (fun n : ℕ => 𝔼 u : ι, 𝔼 S : Fin n → α,
    (((F u).positions S).card : ℝ) / (n + 1 - k : ℕ)) atTop (𝓝 D)

/-! ### Uniform ranks and density of one-local rules -/

/-- For a finite type `U` and a supplied permutation `π` of its enumeration indices, the rank of
`x` is `π (Fintype.equivFin U x)`. This deterministic map represents one ordering in Shaw and Yu,
§2.2, using a fixed enumeration of `U`. -/
noncomputable def randomRank {U : Type*} [Fintype U] (π : Equiv.Perm (Fin (Fintype.card U)))
    (x : U) : Fin (Fintype.card U) := π (Fintype.equivFin U x)

open Sketching.MinHash in
/-- For `l > 0` distinct members of a finite universe, under a uniform order on the universe
any set `T` of offsets contains the first minimum with probability `|T|/l`. The single-offset
and two-endpoint cases of Shaw and Yu, §2.2, are derived here using Broder's MinHash count. -/
theorem expect_firstMin_mem {U : Type*} [Fintype U] {l : ℕ} (hl : 0 < l)
    (x : Fin l → U) (hx : Function.Injective x) (T : Finset (Fin l)) :
    (𝔼 π : Equiv.Perm (Fin (Fintype.card U)),
      if firstMin hl (randomRank π ∘ x) ∈ T then (1 : ℝ) else 0) = T.card / (l : ℝ) := by
  classical
  let v := (Fintype.equivFin U) ∘ x
  have hv : Function.Injective v := (Fintype.equivFin U).injective.comp hx
  let A := T.image v
  let B := univ.image v
  have hAB : A ⊆ B := image_subset_image (subset_univ T)
  have hcount := card_minHash_collision A B
    ⟨_, mem_union_right _ (mem_image_of_mem v (mem_univ (⟨0, hl⟩ : Fin l)))⟩
  rw [union_eq_right.mpr hAB, inter_eq_left.mpr hAB, card_image_of_injective _ hv,
    card_image_of_injective _ hv, card_univ, Fintype.card_fin] at hcount
  have hevent (π : Equiv.Perm (Fin (Fintype.card U))) :
      firstMin hl (randomRank π ∘ x) ∈ T ↔ minHash π A = minHash π B := by
    let z := firstMin hl (randomRank π ∘ x)
    have hmin : ∀ j, π (v z) ≤ π (v j) := (firstMin_spec hl (randomRank π ∘ x)).1
    have least (D : Finset (Fin l)) (hz : z ∈ D) : minHash π (D.image v) = ↑(π (v z)) := by
      refine le_antisymm (Finset.min_le (mem_image_of_mem π (mem_image_of_mem v hz)))
        (Finset.le_min fun b hb => ?_)
      obtain ⟨_, h, rfl⟩ := mem_image.mp hb
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact WithTop.coe_le_coe.mpr (hmin j)
    rw [show minHash π B = ↑(π (v z)) from least univ (mem_univ _)]
    constructor
    · exact least T
    · intro h
      obtain ⟨a, ha, heq⟩ := mem_image.mp (Finset.mem_of_min h)
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      change z ∈ T
      rwa [← hv (π.injective heq)]
  simp_rw [hevent]
  rw [expect_eq_sum_div_card, sum_boole, card_univ, div_eq_div_iff (by positivity)
    (by positivity)]
  exact_mod_cast hcount

-- Split the letters of a word into a specified set of coordinates and its complement. The
-- finite-coordinate argument is adapted from `ModMinimizer`'s proof for a single context.
private theorem expect_subword [Fintype α] [Nonempty α] {l i : ℕ} (h : i + l ≤ n)
    (g : (Fin l → α) → ℝ) : (𝔼 S : Fin n → α, g (subword S i h)) = 𝔼 W, g W := by
  classical
  let e : Fin l ↪ Fin n := ⟨fun j => ⟨i + j, by have := j.isLt; omega⟩,
    fun a b hab => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
  let T := univ.map e
  let E := Equiv.piEquivPiSubtypeProd (fun z => z ∈ T) (fun _ => α)
  have hι : Function.Bijective (fun j : Fin l => (⟨e j, by simp [T]⟩ : {z // z ∈ T})) := by
    refine ⟨fun a b he => e.injective (congrArg Subtype.val he), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    exact ⟨j, rfl⟩
  let b := Equiv.ofBijective _ hι
  have hin (u : {z // z ∈ T} → α) (v : {z // z ∉ T} → α) :
      subword (E.symm (u, v)) i h = u ∘ b := by
    change (E.symm (u, v)) ∘ e = u ∘ b
    funext j
    simp [E, b, T, Equiv.piEquivPiSubtypeProd_symm_apply]
  have hsum : ∑ S : Fin n → α, g (subword S i h) =
      (Fintype.card α : ℝ) ^ (n - l) * ∑ W, g W := by
    rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
    simp only [hin, sum_const, card_univ, nsmul_eq_mul]
    have hcard : Fintype.card ({z // z ∉ T} → α) = Fintype.card α ^ (n - l) := by
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, card_map,
        card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [← mul_sum, hcard, Nat.cast_pow]
    congr 1
    exact Fintype.sum_equiv (Equiv.arrowCongr b (Equiv.refl α)).symm _ _ (fun _ => rfl)
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, hsum, card_univ, card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hσ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [show (Fintype.card α : ℝ) ^ n = (Fintype.card α : ℝ) ^ (n - l) *
    (Fintype.card α : ℝ) ^ l by rw [← pow_add]; congr 1; omega]
  field_simp

private theorem pointwise_count (hk : 0 < k) (P : (Fin k → α) → Prop) [DecidablePred P]
    (S : Fin n → α) : (((pointwise hk P).positions S).card : ℝ) =
      ∑ i : Fin (n + 1 - k), if P (subword S i (by have := i.isLt; omega)) then (1 : ℝ) else 0 := by
  let T := univ.filter fun i : Fin (n + 1 - k) => P (subword S i (by have := i.isLt; omega))
  have he : (pointwise hk P).positions S = T.image Fin.val := by
    ext i
    simp only [mem_pointwise, T, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hP⟩
      exact ⟨⟨i, by omega⟩, hP, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by have := j.isLt; omega, hj⟩
  rw [he, card_image_of_injective _ Fin.val_injective, sum_boole]

/-- For a finite nonempty alphabet and a uniform finite nonempty family of predicates on
positive-length `k`-mers, the limiting expected fraction for their one-local methods is the
mean selection probability of one uniform `k`-mer. Derived from Shaw and Yu, Definitions 2, 4,
by linearity; overlapping `k`-mers need not be independent. -/
theorem hasDensity_pointwise [Fintype α] [Nonempty α] {ι : Type*} [Fintype ι] [Nonempty ι]
    (hk : 0 < k) (P : ι → (Fin k → α) → Prop) [∀ u, DecidablePred (P u)] :
    HasDensity (fun u => pointwise hk (P u))
      (𝔼 u : ι, 𝔼 W : Fin k → α, if P u W then (1 : ℝ) else 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  refine expect_congr rfl fun u _ => ?_
  rw [← expect_div, expect_congr rfl (fun S _ => pointwise_count hk (P u) S), expect_sum_comm]
  simp_rw [expect_subword (g := fun W => if P u W then (1 : ℝ) else 0)]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (0 : ℝ) < (n + 1 - k : ℕ) := by exact_mod_cast (by omega : 0 < n + 1 - k)
  field_simp

/-! ### Charging changes of the sliding minimum -/

/-- For a stream of scores, the absolute position of the leftmost minimum in the width-`d+1`
window starting at `i`. This is the score-array form of the selection in Shaw and Yu, Theorem 2. -/
def pick [LinearOrder β] (a : ℕ → β) (d i : ℕ) : ℕ :=
  i + (firstMin (Nat.succ_pos d) fun j => a (i + j) : Fin (d + 1)).val

/-- For any score stream and width `d+1`, the absolute minimum cannot move left on a shift.
It changes exactly when the first minimum in the combined width-`d+2` context is at an endpoint.
This is the charged-context step of Shaw and Yu, Theorem 2 (after Schleimer, Wilkerson and Aiken);
no distinctness is needed with leftmost ties. -/
theorem pick_step [LinearOrder β] (a : ℕ → β) (d i : ℕ) :
    pick a d i ≤ pick a d (i + 1) ∧ (pick a d i ≠ pick a d (i + 1) ↔
      firstMin (Nat.succ_pos (d + 1)) (fun j => a (i + j)) ∈
        ({0, Fin.last (d + 1)} : Finset _)) := by
  let b (j : Fin (d + 2)) := a (i + j)
  let z := firstMin (Nat.succ_pos (d + 1)) b
  have hL (h : z.val < d + 1) : pick a d i = i + z.val := by
    let t : Fin (d + 1) := ⟨z, h⟩
    have ht := min_restrict (Nat.succ_pos _) (Nat.succ_pos d) b Fin.castSucc
      (fun _ _ h => h) t (by rfl)
    exact congrArg (fun x : Fin (d + 1) => i + x.val) ht
  have hR (h : 0 < z.val) : pick a d (i + 1) = i + z.val := by
    let t : Fin (d + 1) := ⟨z.val - 1, by have := z.isLt; omega⟩
    have ht := min_restrict (Nat.succ_pos _) (Nat.succ_pos d) b Fin.succ
      (fun _ _ h => Nat.succ_lt_succ h) t
      (by apply Fin.ext; change z.val - 1 + 1 = z.val; omega)
    have hfun : b ∘ Fin.succ = fun j : Fin (d + 1) => a (i + 1 + j) := by
      funext j; change a (i + (j.val + 1)) = _; congr 1; omega
    rw [hfun] at ht
    simp only [pick, ht, t]
    omega
  have hleft : pick a d i ≤ i + d := by
    unfold pick; have h := (firstMin (Nat.succ_pos d) (fun j => a (i + j))).isLt; omega
  have hright : i < pick a d (i + 1) := by unfold pick; omega
  change _ ∧ (_ ↔ z ∈ ({0, Fin.last (d + 1)} : Finset _))
  simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  have := z.isLt
  by_cases h0 : z.val = 0
  · have := hL (by omega); omega
  · have := hR (by omega)
    by_cases hlast : z.val = d + 1
    · omega
    · have := hL (by omega); omega

private theorem card_picks [LinearOrder β] (a : ℕ → β) (d m : ℕ) :
    ((range (m + 1)).image (pick a d)).card = 1 +
      ∑ i ∈ range m, if pick a d i ≠ pick a d (i + 1) then 1 else 0 := by
  have hmono := monotone_nat_of_le_succ (fun i => (pick_step a d i).1)
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : pick a d (m + 1) ∈ (range (m + 1)).image (pick a d) ↔
        pick a d m = pick a d (m + 1) := by
      constructor
      · rintro h
        obtain ⟨j, hj, h⟩ := mem_image.mp h
        exact le_antisymm (hmono (Nat.le_succ _))
          (h ▸ hmono (Nat.le_of_lt_succ (mem_range.mp hj)))
      · exact fun h => mem_image.mpr ⟨m, by simp, h⟩
    rw [range_add_one (n := m + 1), image_insert, sum_range_succ]
    by_cases h : pick a d m = pick a d (m + 1)
    · simp [Finset.card_insert_of_mem (hm.mpr h), ih, h]
    · rw [Finset.card_insert_of_notMem (fun h' => h (hm.mp h')), ih]
      simp [h, Nat.add_assoc]

private def scoreAt [LinearOrder β] (rank : (Fin k → α) → β) (S : Fin n → α) (hk : k ≤ n)
    (i : ℕ) : β := rank (if h : i + k ≤ n then subword S i h else subword S 0 (by omega))

private theorem scores_window [LinearOrder β] (rank : (Fin k → α) → β) (S : Fin n → α)
    {d i : ℕ} (hi : i + (k + d) ≤ n) :
    rank ∘ mers k d (subword S i hi) = fun j : Fin (d + 1) =>
      scoreAt rank S (by omega) (i + j) := by
  funext j
  have hj : i + j.val + k ≤ n := by have := j.isLt; omega
  simp [scoreAt, mers, subword_subword, hj]

/-- On a string with `m+1` full width-`d+1` windows and positive word length `k`, the number
of distinct positions selected by the minimizer is one plus the number of charged contexts:
those with first minimum at the first or last of the `d+2` overlapping `k`-mers. This is the
finite count in Shaw and Yu, Theorem 2, with leftmost ties and no distinctness assumption. -/
theorem minimizer_count [LinearOrder β] (hk : 0 < k) (rank : (Fin k → α) → β)
    (d m : ℕ) (S : Fin (k + d + m) → α) :
    ((minimizer hk d rank).positions S).card = 1 + ∑ i : Fin m,
      if firstMin (Nat.succ_pos (d + 1))
        (rank ∘ mers k (d + 1) (subword S i (by have := i.isLt; omega))) ∈
          ({0, Fin.last (d + 1)} : Finset _) then 1 else 0 := by
  let a := scoreAt rank S (by omega)
  have he : (minimizer hk d rank).positions S = (range (m + 1)).image (pick a d) := by
    ext p
    rw [minimizer, mem_extend, mem_image]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      rw [mem_singleton, scores_window] at hj
      exact ⟨i, mem_range.mpr (by omega), by rw [hj]; rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i + (k + d) ≤ k + d + m := by have := mem_range.mp hi; omega
      refine ⟨i, hi', _, mem_singleton_self _, ?_⟩
      rw [scores_window]; rfl
  rw [he, card_picks, Finset.sum_range]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [scores_window]
  exact if_congr (pick_step a d i).2 rfl rfl

/-- Fix positive `k` and width `w=d+1` over a finite alphabet. In a family of words with `m+1`
full windows, suppose the `w+1` overlapping `k`-mers in every combined context of every word are
distinct. The expected fraction selected under a uniform order tends to `2/(w+1)` as `m` grows.
This is the winnowing density of Schleimer, Wilkerson, and Aiken (2003), as stated in Shaw and Yu,
Theorem 2. Here distinctness is a hypothesis on the input words. -/
theorem randomMinimizer_density [Fintype α] (hk : 0 < k) (d : ℕ)
    (S : (m : ℕ) → Fin (k + d + m) → α)
    (distinct : ∀ m (i : Fin m), Function.Injective
      (mers k (d + 1) (subword (S m) i (by have := i.isLt; omega)))) :
    Tendsto (fun m : ℕ => 𝔼 π : Equiv.Perm (Fin (Fintype.card (Fin k → α))),
      (((minimizer hk d (randomRank π)).positions (S m)).card : ℝ) / (m + (d + 1 : ℕ)))
      atTop (𝓝 (2 / (d + 2 : ℝ))) := by
  let T : Finset (Fin (d + 2)) := {0, Fin.last (d + 1)}
  have hT : T.card = 2 := by simp [T, Fin.ext_iff]
  let b : ℝ := 2 / (d + 2 : ℝ)
  have form (m : ℕ) : (𝔼 π : Equiv.Perm (Fin (Fintype.card (Fin k → α))),
      (((minimizer hk d (randomRank π)).positions (S m)).card : ℝ) / (m + (d + 1 : ℕ))) =
      ((m : ℝ) + (d + 1 : ℕ))⁻¹ + b * ((m : ℝ) / (m + (d + 1 : ℕ))) := by
    rw [← expect_div]
    simp only [minimizer_count, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, expect_add_distrib, expect_const univ_nonempty, expect_sum_comm]
    have hprob (i : Fin m) := expect_firstMin_mem (Nat.succ_pos (d + 1)) _ (distinct m i) T
    simp only [hT, Nat.cast_ofNat] at hprob
    change (1 + ∑ i : Fin m, (𝔼 π : Equiv.Perm (Fin (Fintype.card (Fin k → α))),
      if firstMin _ (randomRank π ∘ mers k (d + 1) (subword (S m) i _)) ∈ T
        then (1 : ℝ) else 0)) / _ = _
    simp only [hprob, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, b]
    push_cast
    ring
  simp_rw [form]
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + (d + 1 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [b] using h1.add ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) (d + 1 : ℕ)).const_mul b)

/-- For a finite nonempty alphabet, positive `k` and width `d+1`, the independently random
minimizer has as its i.i.d. density the probability that a uniform length-`k+d+1` context is
charged under the uniform order. No duplicate exclusion is assumed. This is the limiting
charged-context identity in Shaw and Yu, Theorem 2, before evaluating the probability. -/
theorem hasDensity_randomMinimizer [Fintype α] [Nonempty α] (hk : 0 < k) (d : ℕ) :
    HasDensity (fun π : Equiv.Perm (Fin (Fintype.card (Fin k → α))) =>
      minimizer hk d (randomRank π))
      (𝔼 π : Equiv.Perm (Fin (Fintype.card (Fin k → α))), 𝔼 W : Fin (k + (d + 1)) → α,
        if firstMin (Nat.succ_pos (d + 1)) (randomRank π ∘ mers k (d + 1) W) ∈
          ({0, Fin.last (d + 1)} : Finset _) then (1 : ℝ) else 0) := by
  let X (π : Equiv.Perm (Fin (Fintype.card (Fin k → α)))) (W : Fin (k + (d + 1)) → α) : ℝ :=
    if firstMin (Nat.succ_pos (d + 1)) (randomRank π ∘ mers k (d + 1) W) ∈
      ({0, Fin.last (d + 1)} : Finset _) then 1 else 0
  let D := 𝔼 π, 𝔼 W, X π W
  let F (n : ℕ) := 𝔼 π : Equiv.Perm (Fin (Fintype.card (Fin k → α))), 𝔼 S : Fin n → α,
    (((minimizer hk d (randomRank π)).positions S).card : ℝ) / (n + 1 - k : ℕ)
  have fm (m : ℕ) : F (k + d + m) = ((m : ℝ) + (d + 1 : ℕ))⁻¹ +
      D * ((m : ℝ) / (m + (d + 1 : ℕ))) := by
    dsimp only [F]
    simp only [show k + d + m + 1 - k = m + (d + 1) by omega, minimizer_count, Nat.cast_add,
      Nat.cast_one, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, ← expect_div, expect_add_distrib,
      expect_const univ_nonempty, expect_sum_comm]
    change (1 + ∑ i : Fin m, (𝔼 π, 𝔼 S : Fin (k + d + m) → α,
      X π (subword S i (by have := i.isLt; omega)))) / _ = _
    simp_rw [expect_subword]
    simp [D, nsmul_eq_mul, div_eq_mul_inv]
    ring
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + (d + 1 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hm : Tendsto (fun m => F (k + d + m)) atTop (𝓝 D) := by
    simp_rw [fm]
    simpa using h1.add ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) (d + 1 : ℕ)).const_mul D)
  have hg : Tendsto (fun n : ℕ => n - (k + d)) atTop atTop := by
    rw [tendsto_atTop]; intro b; filter_upwards [eventually_ge_atTop (b + k + d)] with n hn; omega
  change Tendsto F atTop (𝓝 D)
  apply (hm.comp hg).congr'
  filter_upwards [eventually_ge_atTop (k + d)] with n hn
  change F (k + d + (n - (k + d))) = F n
  congr 1; omega

/-! ### Effect of repeated subwords -/

-- The compression and union count below adapt the proof of `uniformProb_hasRepeatedTmer_le`
-- in `ModMinimizer`. Delete the later copy: even when the copies overlap, scanning left to
-- right reconstructs every deleted letter from one at a strictly smaller coordinate.
private def repeated {n : ℕ} (S : Fin n → α) (t : ℕ) : Prop :=
  ∃ x y, ∃ hx : x + t ≤ n, ∃ hy : y + t ≤ n, x ≠ y ∧ subword S x hx = subword S y hy

private theorem card_pair_le [Fintype α] {n t x y : ℕ} (hxy : x < y) (hy : y + t ≤ n) :
    Nat.card {s : Fin n → α // ∀ j : Fin t, ∀ h₁ h₂, s ⟨x + j, h₁⟩ = s ⟨y + j, h₂⟩} ≤
      Fintype.card α ^ (n - t) := by
  classical
  let g : Fin (n - t) → Fin n := fun q =>
    if h : (q : ℕ) < y then ⟨q, by omega⟩ else ⟨q + t, by omega⟩
  rw [Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun s : {s : Fin n → α //
      ∀ j : Fin t, ∀ h₁ h₂, s ⟨x + j, h₁⟩ = s ⟨y + j, h₂⟩} => fun q => s.1 (g q)) := by
    intro s s' hss
    apply Subtype.ext
    have key : ∀ v : ℕ, ∀ hv : v < n, s.1 ⟨v, hv⟩ = s'.1 ⟨v, hv⟩ := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro hv
        by_cases h1 : v < y
        · have := congrFun hss ⟨v, by omega⟩
          simpa [g, h1] using this
        by_cases h2 : y + t ≤ v
        · have := congrFun hss ⟨v - t, by omega⟩
          have hg : g ⟨v - t, by omega⟩ = ⟨v, hv⟩ := by
            simp only [g, show ¬ (v - t < y) by omega, ↓reduceDIte]
            ext
            simp only
            omega
          simpa [hg] using this
        · have e1 : s.1 ⟨x + (v - y), by omega⟩ = s.1 ⟨y + (v - y), by omega⟩ :=
            s.2 ⟨v - y, by omega⟩ _ _
          have e2 : s'.1 ⟨x + (v - y), by omega⟩ = s'.1 ⟨y + (v - y), by omega⟩ :=
            s'.2 ⟨v - y, by omega⟩ _ _
          have hp : (⟨v, hv⟩ : Fin n) = ⟨y + (v - y), by omega⟩ := Fin.ext (by simp; omega)
          rw [hp, ← e1, ← e2]
          exact ih _ (by omega) _
    funext p
    exact key p.1 p.2
  simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

private theorem card_repeated_le [Fintype α] (n t : ℕ) :
    Nat.card {s : Fin n → α // repeated s t} ≤
      (n + 1 - t) ^ 2 * Fintype.card α ^ (n - t) := by
  classical
  let P : Finset (ℕ × ℕ) := ((range (n + 1 - t)) ×ˢ (range (n + 1 - t))).filter
    (fun p => p.1 < p.2)
  let Q : ℕ × ℕ → Finset (Fin n → α) := fun p =>
    univ.filter fun s => ∀ j : Fin t, ∀ h₁ h₂, s ⟨p.1 + j, h₁⟩ = s ⟨p.2 + j, h₂⟩
  have hsub : (univ.filter fun s : Fin n → α => repeated s t) ⊆ P.biUnion Q := by
    intro s hs
    obtain ⟨x, y, hx, hy, hne, heq⟩ := (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_biUnion, P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, true_and]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨(x, y), ⟨⟨by omega, by omega⟩, h⟩, fun j h₁ h₂ => ?_⟩
      exact congrFun heq j
    · refine ⟨(y, x), ⟨⟨by omega, by omega⟩, h⟩, fun j h₁ h₂ => ?_⟩
      exact (congrFun heq j).symm
  have hQ : ∀ p ∈ P, (Q p).card ≤ Fintype.card α ^ (n - t) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have := card_pair_le (α := α) (n := n) (t := t) hp.2 (by omega)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have hP : P.card ≤ (n + 1 - t) ^ 2 := by
    calc P.card ≤ ((range (n + 1 - t)) ×ˢ (range (n + 1 - t))).card := Finset.card_filter_le _ _
      _ = (n + 1 - t) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (univ.filter fun s : Fin n → α => repeated s t).card
      ≤ (P.biUnion Q).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (Q p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, Fintype.card α ^ (n - t) := Finset.sum_le_sum hQ
    _ = P.card * Fintype.card α ^ (n - t) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1 - t) ^ 2 * Fintype.card α ^ (n - t) := Nat.mul_le_mul_right _ hP

open scoped Classical in
private theorem repeat_probability [Fintype α] [Nonempty α] (s d : ℕ) :
    (𝔼 S : Fin (s + d) → α, if repeated S s then (1 : ℝ) else 0) ≤
      (d + 1 : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ s := by
  have hc := card_repeated_le (α := α) (s + d) s
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show s + d + 1 - s = d + 1 by omega, show s + d - s = d by omega] at hc
  have hσ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc' : ((univ.filter fun S : Fin (s + d) → α => repeated S s).card : ℝ) ≤
      (d + 1 : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ d := by exact_mod_cast hc
  calc _ ≤ ((d + 1 : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ d) * (Fintype.card α : ℝ) ^ s := by gcongr
    _ = _ := by ring

/-- For a finite nonempty alphabet, positive `s,d` and offsets `T`, length-`s+d` syncmers have a
limiting expected selected fraction `D` within `(d+1)²/|α|ˢ` of `|T|/(d+1)` when the word and
order are independently uniform. For open and closed syncmers, Shaw and Yu, §2.2.2, credit Edgar
(2021) and Zheng et al. (2020), §2.3.1, for the repeated-subword argument. The explicit finite
bound for arbitrary `T` is derived here. -/
theorem syncmer_density [Fintype α] [Nonempty α] (hs : 0 < s) (hd : 0 < d)
    (T : Finset (Fin (d + 1))) : ∃ D : ℝ,
      HasDensity (fun π : Equiv.Perm (Fin (Fintype.card (Fin s → α))) =>
        syncmer hs hd (randomRank π) T) D ∧
      |D - T.card / (d + 1 : ℝ)| ≤ (d + 1 : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ s := by
  classical
  let X (π : Equiv.Perm (Fin (Fintype.card (Fin s → α)))) (W : Fin (s + d) → α) : ℝ :=
    if firstMin (Nat.succ_pos d) (randomRank π ∘ mers s d W) ∈ T then 1 else 0
  let b := (T.card : ℝ) / (d + 1 : ℝ)
  refine ⟨𝔼 π, 𝔼 W, X π W, hasDensity_pointwise _ _, ?_⟩
  have hT : T.card ≤ d + 1 := by simpa using T.card_le_univ
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hT)
  have point (W : Fin (s + d) → α) :
      |(𝔼 π, X π W) - b| ≤ (if repeated W s then (1 : ℝ) else 0) := by
    by_cases hr : repeated W s
    · rw [ite_eq_left hr, abs_le]
      have h0 : 0 ≤ 𝔼 π, X π W := expect_nonneg (fun π _ => by dsimp [X]; split <;> norm_num)
      have h1 : (𝔼 π, X π W) ≤ 1 := by
        calc _ ≤ 𝔼 _π : Equiv.Perm (Fin (Fintype.card (Fin s → α))), (1 : ℝ) :=
                expect_le_expect fun π _ => by dsimp [X]; split <;> norm_num
          _ = _ := expect_const univ_nonempty _
      constructor <;> linarith
    · have hinj : Function.Injective (mers s d W) := by
        intro i j hij
        by_contra h
        exact hr ⟨i, j, by have := i.isLt; omega, by have := j.isLt; omega,
          fun e => h (Fin.ext e), hij⟩
      have he := expect_firstMin_mem (Nat.succ_pos d) _ hinj T
      change (𝔼 π, X π W) = _ at he
      simp [hr, he, b]
  rw [expect_comm]
  change |(𝔼 W, 𝔼 π, X π W) - b| ≤ _
  have herr := repeat_probability (α := α) s d
  have hdiff : (𝔼 W : Fin (s + d) → α, ((𝔼 π, X π W) - b)) = (𝔼 W, 𝔼 π, X π W) - b := by
    rw [expect_sub_distrib, expect_const univ_nonempty]
  rw [← hdiff, abs_le]
  constructor
  · have hlo := expect_le_expect (s := (univ : Finset (Fin (s + d) → α)))
          (fun W _ => (abs_le.mp (point W)).1)
    rw [expect_neg_distrib] at hlo
    linarith
  · exact (expect_le_expect (fun W _ => (abs_le.mp (point W)).2)).trans herr

/-- For positive `s,d` over a finite nonempty alphabet, the random open syncmer at any one offset
has density within `(d+1)²/|α|ˢ` of `1/(d+1)`; the random closed syncmer has density within the
same error of `2/(d+1)`. Here `k=s+d`, and the order and word are independently uniform. Shaw and
Yu, §2.2.2 and Table 2, give the densities for the syncmers of Edgar (2021) and credit Edgar
(2021) and Zheng et al. (2020), §2.3.1, for the repeat-error argument. The explicit bounds here
specialize the arbitrary-offset estimate. -/
theorem open_closed_densities [Fintype α] [Nonempty α] (hs : 0 < s) (hd : 0 < d)
    (t : Fin (d + 1)) :
    (∃ D : ℝ, HasDensity (fun π : Equiv.Perm (Fin (Fintype.card (Fin s → α))) =>
      syncmer hs hd (randomRank π) {t}) D ∧
      |D - 1 / (d + 1 : ℝ)| ≤ (d + 1 : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ s) ∧
    (∃ D : ℝ, HasDensity (fun π : Equiv.Perm (Fin (Fintype.card (Fin s → α))) =>
      syncmer hs hd (randomRank π) {0, Fin.last d}) D ∧
      |D - 2 / (d + 1 : ℝ)| ≤ (d + 1 : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ s) := by
  constructor
  · simpa using syncmer_density (α := α) hs hd {t}
  · have h : (0 : Fin (d + 1)) ≠ Fin.last d := fun he => hd.ne (congrArg Fin.val he)
    simpa [h] using syncmer_density (α := α) hs hd {0, Fin.last d}

/-! ### Two global selection rules -/

/-- For a positive word length, keep valid zero-based starts divisible by `period`. This is
the position-dependent sampling example of Shaw and Yu, §2.1, with the phase starting at zero. -/
def periodic (α : Type*) (hk : 0 < k) (period : ℕ) : Method α k where
  positive := hk
  positions {n} _ := (range (n + 1 - k)).filter (period ∣ ·)
  valid _ := by
    intro i h
    have := mem_range.mp (mem_filter.mp h).1
    omega

/-- For every period greater than one and positive word length over an inhabited alphabet,
periodic sampling at phase zero is not `q`-local for any positive `q`. This is the every-`n`th
example of Shaw and Yu, §2.1, proved by shifting a constant window one position. -/
theorem periodic_not_local (letter : α) (hk : 0 < k) {period : ℕ} (hp : 1 < period) (q : ℕ) :
    ¬ IsLocal (periodic α hk period) q := by
  rintro ⟨hq, hl⟩
  let L := k + (q - 1)
  let S : Fin (1 + L) → α := fun _ => letter
  have hw : 0 ∈ (periodic α hk period).positions (subword S 1 (l := L) (by omega)) := by
    simp only [periodic, mem_filter, mem_range, dvd_zero, and_true, L]; omega
  have h := (hl S (by omega) 1).mpr ⟨1, by omega, 0, hw, rfl⟩
  exact (not_le_of_gt hp) (Nat.le_of_dvd Nat.one_pos (mem_filter.mp h).2)

/-- On words of single natural-number letters, keep each occurrence of a letter among the `b`
smallest distinct letters present: fewer than `b` distinct letters have smaller rank. This is
the bottom-`b` MinHash example of Shaw and Yu, §2.1, with identity ranks and `k=1`. -/
def bottomLetters (b : ℕ) : Method ℕ 1 where
  positive := Nat.one_pos
  positions S := (univ.filter fun i => ((univ.image S).filter (· < S i)).card < b).image Fin.val
  valid _ := by
    intro p h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact i.isLt

/-- For every positive sketch size `b`, globally retaining the bottom `b` distinct letters on the
natural-number alphabet is not `q`-local for any positive `q`. Derived here for Shaw and Yu's
MinHash example (§2.1): appending `b` smaller distinct letters removes the original letter. -/
theorem bottomLetters_not_local {b : ℕ} (hb : 0 < b) (q : ℕ) : ¬ IsLocal (bottomLetters b) q := by
  rintro ⟨hq, hl⟩
  let L := 1 + (q - 1)
  have hL : 0 < L := by dsimp [L]; omega
  let S (i : Fin (L + b)) := if i.val < L then b else i.val - L
  let W := subword S 0 (l := L) (by omega)
  have hW (i : Fin L) : W i = b := by simp [W, subword, S, i.isLt]
  have hw : 0 ∈ (bottomLetters b).positions W := by
    refine mem_image.mpr ⟨⟨0, hL⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hempty : ((univ.image W).filter (· < W ⟨0, hL⟩)) = ∅ := by
      ext v
      simp only [mem_filter, mem_image, mem_univ, true_and, hW, notMem_empty, iff_false]
      rintro ⟨⟨_, rfl⟩, h⟩; exact lt_irrefl _ h
    rw [hempty]; exact hb
  have h := (hl S (by dsimp [L] at *; omega) 0).mpr ⟨0, by omega, 0, hw, rfl⟩
  obtain ⟨i, hi, hi0⟩ := mem_image.mp h
  have hi' : S i = b := by simp [S, hi0, hL]
  have hsub : range b ⊆ (univ.image S).filter (· < S i) := by
    intro v hv
    have hlt := mem_range.mp hv
    refine mem_filter.mpr ⟨mem_image.mpr ⟨⟨L + v, by omega⟩, mem_univ _, ?_⟩, hi' ▸ hlt⟩
    simp [S]
  have hc := card_le_card hsub
  rw [card_range] at hc
  exact (not_lt_of_ge hc) (mem_filter.mp hi).2

end Cslib.Bioinformatics.LocalKmerSelectionDensity

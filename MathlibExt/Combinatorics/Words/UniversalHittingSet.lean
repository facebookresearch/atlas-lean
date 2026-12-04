/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal hitting sets with short remaining path length

Over an alphabet `α`, a `k`-mer is a word `x : Fin k → α`. A set `A` of `k`-mers hits a string `s`
when one of its `k`-mers occurs in `s`, and it is a universal hitting set for length `L` when it
hits every string of length `L`. In the de Bruijn graph of order `k`, with an arc from `x` to every
word `x₁ ⋯ x_{k-1} a`, a walk of `l` vertices spells a string of `l + k - 1` letters. Over a finite
alphabet of size `σ`, the relative size of `A` is `|A| / σ ^ k`, and `A` is an `(r, l)`-universal
hitting set when its relative size is `r` and it meets every walk of `l` vertices.

For a letter `a` and lengths `d` and `w`, the forbidden-word set is the set of `w`-mers that start
with the run `a ^ d` or do not contain it. For an alphabet of size `σ ≥ 2` and
`d = ⌊log_σ (w / ln w)⌋ - 1 ≥ 1`, as in the source, it meets every walk of `w` vertices and its
relative size is at most `σ ^ 2 ln w / w + 3 / w`, which is `O(ln w / w)`.

## Main definitions

* `kmerAt`, `Hits`, `IsUniversalHittingSet`: substrings, hitting a string and universal hitting
  sets for a length.
* `IsDeBruijnArc`, `IsDeBruijnWalk`, `HitsWalks`: arcs and walks of the de Bruijn graph, and sets
  that meet every walk with a given number of vertices.
* `relativeSize`, `IsRelativeSizeUHS`: the relative size and `(r, l)`-universal hitting sets.
* `HasRunAt`, `ContainsRun`, `forbiddenWordSet`, `forbiddenRunLength`: runs of a letter, the
  forbidden-word set and its run length `⌊log_σ (w / ln w)⌋ - 1`.

## Main results

* `hitsWalks_iff_isUniversalHittingSet`: for `k ≥ 1` and `l ≥ 1`, a set meets every walk of `l`
  vertices if and only if it is a universal hitting set for length `l + k - 1`.
* `HitsWalks.mono`, `HitsWalks.exists_mem_tupleRotationOrbit`: meeting all walks of `l` vertices
  passes to longer walks, and forces a member in every rotation class.
* `hitsWalks_forbiddenWordSet`, `not_hitsWalks_forbiddenWordSet` (Lemma 2): for `1 ≤ d ≤ w` and a
  second letter, the longest walk avoiding the forbidden-word set has `w - d` vertices.
* `ncard_hasRunAt_zero`: `σ ^ (w - d)` words of length `w ≥ d` start with `a ^ d`.
* `ncard_not_containsRun_le`: for `σ ≥ 2` and `d ≥ 1`, at most
  `3 σ ^ n (1 - σ ^ (-(d + 1))) ^ n` words of length `n` avoid `a ^ d`.
* `forbiddenWordSet_hitsWalks_relativeSize_le` (Theorem 2): for `σ ≥ 2` and
  `d = ⌊log_σ (w / ln w)⌋ - 1 ≥ 1`, the forbidden-word set meets every walk of `w` vertices and has
  relative size at most `σ ^ 2 ln w / w + 3 / w`.

## References

* H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting
  sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409,
  Sections 2.1.1, 2.1.2, 2.2.2 and 3.2. https://doi.org/10.1089/cmb.2020.0432
-/

namespace MetaMathlibExt.UniversalHittingSet

open Finset

variable {α : Type*}

@[expose] public section

/-- **`k`-mer of a string at a position.** For a string `s : Fin n → α`, a position `i` and
`h : i + k ≤ n`, this is the substring of length `k` starting at `i`, the map `j ↦ s (i + j)` on
`Fin k`. Positions start at `0`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.1 (substrings `S[n, l]`). https://doi.org/10.1089/cmb.2020.0432 -/
def kmerAt {n k : ℕ} (s : Fin n → α) (i : ℕ) (h : i + k ≤ n) : Fin k → α :=
  fun j => s ⟨i + j, by have := j.2; omega⟩

/-- **A set of `k`-mers hits a string.** A set `A` of words `Fin k → α` hits a string
`s : Fin n → α` when `kmerAt s i h ∈ A` for some position `i` with `h : i + k ≤ n`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.1. https://doi.org/10.1089/cmb.2020.0432 -/
def Hits {n k : ℕ} (A : Set (Fin k → α)) (s : Fin n → α) : Prop :=
  ∃ i, ∃ h : i + k ≤ n, kmerAt s i h ∈ A

/-- **Universal hitting set for a length.** A set `A` of `k`-mers is a universal hitting set for
length `L` when it hits every string `s : Fin L → α`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.1. https://doi.org/10.1089/cmb.2020.0432 -/
def IsUniversalHittingSet {k : ℕ} (A : Set (Fin k → α)) (L : ℕ) : Prop :=
  ∀ s : Fin L → α, Hits A s

/-- **Arc of the de Bruijn graph.** For `k`-mers `x y : Fin k → α`, there is an arc from `x` to `y`
when `y i = x ⟨i + 1, h⟩` for every index `i` with `h : i + 1 < k`, that is
`y = x₁ ⋯ x_{k-1} a` for the letter `a = y_{k-1}`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (the de Bruijn graph `B_{Σ,k}`). https://doi.org/10.1089/cmb.2020.0432 -/
def IsDeBruijnArc {k : ℕ} (x y : Fin k → α) : Prop :=
  ∀ (i : Fin k) (h : (i : ℕ) + 1 < k), y i = x ⟨i + 1, h⟩

/-- **Walk of the de Bruijn graph.** A sequence `v : Fin l → Fin k → α` of `l` vertices is a walk
when `IsDeBruijnArc (v i) (v (i + 1))` for every `i` with `i + 1 < l`. Vertices may repeat.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (walks of `l` vertices). https://doi.org/10.1089/cmb.2020.0432 -/
def IsDeBruijnWalk {k l : ℕ} (v : Fin l → Fin k → α) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < l), IsDeBruijnArc (v ⟨i, by omega⟩) (v ⟨i + 1, h⟩)

/-- **Set meeting every walk of `l` vertices.** A set `A` of `k`-mers meets every walk of `l`
vertices when every walk `v : Fin l → Fin k → α` (`IsDeBruijnWalk v`) has a vertex `v i ∈ A`.
For `l = 0` the empty walk has no vertex, so no set qualifies.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (hitting every walk of `l` vertices).
https://doi.org/10.1089/cmb.2020.0432 -/
def HitsWalks {k : ℕ} (A : Set (Fin k → α)) (l : ℕ) : Prop :=
  ∀ v : Fin l → Fin k → α, IsDeBruijnWalk v → ∃ i, v i ∈ A

/-- **Relative size of a set of `k`-mers.** Over a finite alphabet `α` of size `σ`, the relative
size of a set `A` of `k`-mers is `A.ncard / σ ^ k`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (relative size `α = |A| / σ^k`). https://doi.org/10.1089/cmb.2020.0432 -/
noncomputable def relativeSize [Fintype α] {k : ℕ} (A : Set (Fin k → α)) : ℝ :=
  (A.ncard : ℝ) / (Fintype.card α : ℝ) ^ k

/-- **`(r, l)`-universal hitting set.** Over a finite alphabet, a set `A` of `k`-mers is an
`(r, l)`-universal hitting set when `relativeSize A = r` and `A` meets every walk of `l` vertices
of the de Bruijn graph (`HitsWalks A l`).

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (`(α, l)`-UHS). https://doi.org/10.1089/cmb.2020.0432 -/
def IsRelativeSizeUHS [Fintype α] {k : ℕ} (A : Set (Fin k → α)) (r : ℝ) (l : ℕ) : Prop :=
  relativeSize A = r ∧ HitsWalks A l

/-- **Run of a letter at a position.** A word `x : Fin w → α` has the run `a ^ d` at position `c`
when `c + d ≤ w` and `x j = a` for every index `j` with `c ≤ j < c + d`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.1 (the word `a^k`) and Section 3.2.1, proof of Lemma 2
(`x₀[c, d] = 0^d`). https://doi.org/10.1089/cmb.2020.0432 -/
def HasRunAt {w : ℕ} (a : α) (d : ℕ) (x : Fin w → α) (c : ℕ) : Prop :=
  c + d ≤ w ∧ ∀ j : Fin w, c ≤ (j : ℕ) → (j : ℕ) < c + d → x j = a

/-- **Word containing a run.** A word `x : Fin w → α` contains `a ^ d` when it has this run at some
position `c` (`HasRunAt a d x c`).

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.2.1, Definition 2 (`0^d` is a substring of `x`).
https://doi.org/10.1089/cmb.2020.0432 -/
def ContainsRun {w : ℕ} (a : α) (d : ℕ) (x : Fin w → α) : Prop :=
  ∃ c, HasRunAt a d x c

/-- **Forbidden-word set.** For a letter `a` and lengths `d` and `w`, it is the set of words
`x : Fin w → α` that start with `a ^ d` (`HasRunAt a d x 0`) or do not contain `a ^ d`
(`¬ ContainsRun a d x`). The source takes `a = 0` and `d = ⌊log_σ (w / ln w)⌋ - 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.2.1, Definition 2 (Forbidden Word UHS). https://doi.org/10.1089/cmb.2020.0432 -/
def forbiddenWordSet (a : α) (d w : ℕ) : Set (Fin w → α) :=
  {x | HasRunAt a d x 0 ∨ ¬ ContainsRun a d x}

/-- **Run length of the forbidden-word set.** For an alphabet size `σ` and a word length `w`, it is
`⌊log_σ (w / ln w)⌋₊ - 1` with natural subtraction. For `w ≤ 1`, Lean's conventions
`Real.log 0 = Real.log 1 = 0`, `x / 0 = 0` and `Real.logb σ 0 = 0` give `0`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.2.1, Definition 2 (`d = ⌊log_σ(w / ln(w))⌋ - 1`).
https://doi.org/10.1089/cmb.2020.0432 -/
noncomputable def forbiddenRunLength (σ w : ℕ) : ℕ :=
  ⌊Real.logb σ ((w : ℝ) / Real.log w)⌋₊ - 1

end

private theorem congr_fin {k : ℕ} {β : Type*} (f : Fin k → β) {a b : ℕ} (ha : a < k)
    (hb : b < k) (h : a = b) : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h
  rfl

/-! ### Walks and strings -/

private theorem IsDeBruijnWalk.apply_shift {k l : ℕ} {v : Fin l → Fin k → α}
    (hv : IsDeBruijnWalk v) (c : ℕ) : ∀ (a b : ℕ) (ha : a + c < l) (hb : b + c < k),
      v ⟨a + c, ha⟩ ⟨b, by omega⟩ = v ⟨a, by omega⟩ ⟨b + c, hb⟩ := by
  induction c with
  | zero => intro a b ha hb; rfl
  | succ c ih =>
    intro a b ha hb
    have h1 := hv (a + c) (by omega) ⟨b, by omega⟩ (by simp only; omega)
    have h2 := ih a (b + 1) (by omega) (by omega)
    calc v ⟨a + (c + 1), ha⟩ ⟨b, _⟩ = v ⟨a + c + 1, by omega⟩ ⟨b, by omega⟩ := rfl
      _ = v ⟨a + c, by omega⟩ ⟨b + 1, by omega⟩ := h1
      _ = v ⟨a, by omega⟩ ⟨b + 1 + c, by omega⟩ := h2
      _ = v ⟨a, by omega⟩ ⟨b + (c + 1), hb⟩ := congr_fin _ _ _ (by omega)

/-- **Letters along a walk.** Along a walk `v` of the de Bruijn graph, for vertices `i ≤ i'` and
positions `j`, `j'` with `i' + j = i + j'`, the letter `j` of `v i'` equals the letter `j'` of
`v i`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (strings and walks correspond). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem IsDeBruijnWalk.apply_eq {k l : ℕ} {v : Fin l → Fin k → α} (hv : IsDeBruijnWalk v)
    {i i' : Fin l} {j j' : Fin k} (hii : (i : ℕ) ≤ i') (h : (i' : ℕ) + j = i + j') :
    v i' j = v i j' := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨i', hi'⟩ := i'
  obtain ⟨j, hj⟩ := j
  obtain ⟨j', hj'⟩ := j'
  simp only at hii h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hii
  obtain rfl : j' = j + c := by omega
  exact hv.apply_shift c i j hi' hj'

/-- **Walks and strings.** For `k ≥ 1` and `l ≥ 1`, a set `A` of `k`-mers meets every walk of `l`
vertices of the de Bruijn graph if and only if it is a universal hitting set for length
`l + k - 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (a path with `w` nodes corresponds to a string of `L = w + k - 1`
characters). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem hitsWalks_iff_isUniversalHittingSet {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (A : Set (Fin k → α)) : HitsWalks A l ↔ IsUniversalHittingSet A (l + k - 1) := by
  constructor
  · intro h s
    obtain ⟨i, hi⟩ := h (fun i => kmerAt s i (by have := i.2; omega)) (by
      intro i hi j hj
      exact congr_fin s _ _ (by simp only; omega))
    exact ⟨i, _, hi⟩
  · intro h v hv
    obtain ⟨i, hik, hi⟩ := h fun p =>
      v ⟨min (p : ℕ) (l - 1), by omega⟩ ⟨p - min (p : ℕ) (l - 1), by have := p.2; omega⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    have key : kmerAt (fun p : Fin (l + k - 1) =>
        v ⟨min (p : ℕ) (l - 1), by omega⟩ ⟨p - min (p : ℕ) (l - 1), by have := p.2; omega⟩) i hik =
        v ⟨i, by omega⟩ := by
      funext j
      exact hv.apply_eq (by simp only; omega) (by simp only; omega)
    rw [← key]
    exact hi

/-- **Longer walks.** If a set `A` of `k`-mers meets every walk of `l` vertices and `l ≤ l'`, then
it meets every walk of `l'` vertices.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.2 (hitting every walk of `l` vertices).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem HitsWalks.mono {k l l' : ℕ} {A : Set (Fin k → α)} (h : HitsWalks A l)
    (hl : l ≤ l') : HitsWalks A l' := by
  intro v hv
  obtain ⟨i, hi⟩ := h (fun i => v ⟨i, by omega⟩) (fun i hi j hj => hv i (by omega) j hj)
  exact ⟨_, hi⟩

/-- **Every rotation class is met.** If a set `A` of `k`-mers meets every walk of `l` vertices of
the de Bruijn graph, then every `k`-mer `x` has a rotation `y ∈ tupleRotationOrbit x` with
`y ∈ A`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2.2 (a universal hitting set must contain an element in each of the cycles
obtained by rotation). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem HitsWalks.exists_mem_tupleRotationOrbit {k l : ℕ} {A : Set (Fin k → α)}
    (h : HitsWalks A l) (x : Fin k → α) : ∃ y ∈ tupleRotationOrbit x, y ∈ A := by
  obtain ⟨i, hi⟩ := h (fun i => x ∘ ⇑(finRotate k ^ (i : ℕ))) (by
    intro i hi j hj
    simp only [Function.comp_apply, pow_succ, Equiv.Perm.mul_apply]
    congr 2
    rcases k with _ | n
    · exact j.elim0
    · refine Fin.ext ?_
      rw [coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega))])
  exact ⟨_, ⟨i, rfl⟩, hi⟩

/-! ### The forbidden-word set -/

/-- **Walks of `w - d + 1` vertices meet the forbidden-word set.** For a letter `a` and `d ≤ w`,
every walk of `w - d + 1` vertices of the de Bruijn graph of order `w` has a vertex in
`forbiddenWordSet a d w`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.2.1, Lemma 2 and its proof. https://doi.org/10.1089/cmb.2020.0432 -/
public theorem hitsWalks_forbiddenWordSet (a : α) {d w : ℕ} (hdw : d ≤ w) :
    HitsWalks (forbiddenWordSet a d w) (w - d + 1) := by
  intro v hv
  by_cases hc : ContainsRun a d (v ⟨0, by omega⟩)
  · obtain ⟨c, hcw, hca⟩ := hc
    refine ⟨⟨c, by omega⟩, Or.inl ⟨by omega, fun j _ hj => ?_⟩⟩
    rw [hv.apply_eq (i := ⟨0, by omega⟩) (j' := ⟨c + j, by omega⟩) (by simp)
      (by simp only; omega)]
    exact hca _ (by simp only; omega) (by simp only; omega)
  · exact ⟨⟨0, by omega⟩, Or.inr hc⟩

/-- **A walk of `w - d` vertices avoids the forbidden-word set.** For distinct letters `a ≠ b` and
`1 ≤ d ≤ w`, some walk of `w - d` vertices of the de Bruijn graph of order `w` avoids
`forbiddenWordSet a d w`: the windows of `b ^ (w - d) a ^ d b ^ (w - d - 1)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.2.1, Lemma 2 and its proof (`S = 1^{w-d} 0^d 1^{w-d-1}`).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem not_hitsWalks_forbiddenWordSet {a b : α} (hab : b ≠ a) {d w : ℕ} (hd : 1 ≤ d)
    (hdw : d ≤ w) : ¬ HitsWalks (forbiddenWordSet a d w) (w - d) := by
  intro h
  obtain ⟨i, hi⟩ := h (fun i j => if w - d ≤ (i : ℕ) + j ∧ (i : ℕ) + j < w then a else b) (by
    intro i hi j hj
    simp only
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega))
  rcases hi with hrun | hno
  · have := hrun.2 ⟨0, by omega⟩ (le_refl _) (by simp only; omega)
    simp only at this
    split_ifs at this with h1
    · exact absurd h1.1 (by have := i.2; omega)
    · exact hab this
  · refine hno ⟨w - d - i, by have := i.2; omega, fun j hj1 hj2 => ?_⟩
    simp only
    split_ifs with h1
    · rfl
    · exact absurd ⟨by omega, by have := i.2; omega⟩ h1

/-- **Words starting with a run.** For a finite alphabet `α` of size `σ`, a letter `a` and
`d ≤ w`, exactly `σ ^ (w - d)` words `x : Fin w → α` start with `a ^ d`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.2.1 (the number of `w`-mers satisfying clause 1 is `σ^{w-d}`).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem ncard_hasRunAt_zero [Fintype α] (a : α) {d w : ℕ} (hdw : d ≤ w) :
    {x : Fin w → α | HasRunAt a d x 0}.ncard = Fintype.card α ^ (w - d) := by
  let e : {x : Fin w → α | HasRunAt a d x 0} ≃ (Fin (w - d) → α) :=
    { toFun := fun x i => x.1 ⟨d + i, by have := i.2; omega⟩
      invFun := fun y => ⟨fun j => if h : (j : ℕ) < d then a else
          y ⟨j - d, by have := j.2; omega⟩, ⟨by omega, fun j _ hj => by
          simp only [show (j : ℕ) < d by omega, ↓reduceDIte]⟩⟩
      left_inv := fun x => by
        refine Subtype.ext (funext fun j => ?_)
        by_cases hj : (j : ℕ) < d
        · simp only [hj, ↓reduceDIte]
          exact (x.2.2 j (Nat.zero_le _) (by omega)).symm
        · simp only [hj, ↓reduceDIte]
          exact congr_fin _ _ _ (by omega)
      right_inv := fun y => by
        funext i
        simp only [show ¬ (d + (i : ℕ) < d) by omega, ↓reduceDIte]
        exact congr_fin _ _ _ (by omega) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-! ### Counting words that avoid a run -/

private theorem hasRunAt_mono {w : ℕ} {a : α} {x : Fin w → α} {i j : ℕ}
    (h : HasRunAt a j x 0) (hij : i ≤ j) : HasRunAt a i x 0 :=
  ⟨by have := h.1; omega, fun p hp1 hp2 => h.2 p hp1 (by omega)⟩

private theorem hasRunAt_cons_succ {n : ℕ} {a c : α} {t : Fin n → α} {i : ℕ} :
    HasRunAt a (i + 1) (Fin.cons c t : Fin (n + 1) → α) 0 ↔ c = a ∧ HasRunAt a i t 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h2 0 le_rfl (by simp), by omega, fun p _ hp => ?_⟩
    simpa using h2 p.succ (Nat.zero_le _) (by simp only [Fin.val_succ]; omega)
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨by omega, fun p _ hp => ?_⟩
    induction p using Fin.cases with
    | zero => simp
    | succ p => simpa using h2 p (Nat.zero_le _) (by simp only [Fin.val_succ] at hp; omega)

private theorem hasRunAt_cons_pos {n : ℕ} {a c : α} {t : Fin n → α} {d p : ℕ} :
    HasRunAt a d (Fin.cons c t : Fin (n + 1) → α) (p + 1) ↔ HasRunAt a d t p := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun j hj1 hj2 => ?_⟩
    simpa using h2 j.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun j hj1 hj2 => ?_⟩
    induction j using Fin.cases with
    | zero => simp at hj1
    | succ j =>
      simpa using h2 j (by simp only [Fin.val_succ] at hj1; omega)
        (by simp only [Fin.val_succ] at hj2; omega)

private theorem containsRun_cons {n : ℕ} {a c : α} {t : Fin n → α} {d : ℕ} :
    ContainsRun a d (Fin.cons c t : Fin (n + 1) → α) ↔
      HasRunAt a d (Fin.cons c t : Fin (n + 1) → α) 0 ∨ ContainsRun a d t := by
  constructor
  · rintro ⟨p, hp⟩
    rcases p with _ | p
    · exact Or.inl hp
    · exact Or.inr ⟨p, hasRunAt_cons_pos.1 hp⟩
  · rintro (h | ⟨p, hp⟩)
    · exact ⟨0, h⟩
    · exact ⟨p + 1, hasRunAt_cons_pos.2 hp⟩

/- Words avoiding `a ^ d` whose leading run of `a` has length exactly `i`. -/
private def exactRun (a : α) (d n i : ℕ) : Set (Fin n → α) :=
  {x | ¬ ContainsRun a d x ∧ HasRunAt a i x 0 ∧ ¬ HasRunAt a (i + 1) x 0}

/- Words avoiding `a ^ d` that start with `a ^ i`. -/
private def atLeastRun (a : α) (d n i : ℕ) : Set (Fin n → α) :=
  {x | ¬ ContainsRun a d x ∧ HasRunAt a i x 0}

private theorem ncard_avoid_eq_sum [Finite α] (a : α) (d n : ℕ) :
    {x : Fin n → α | ¬ ContainsRun a d x}.ncard = ∑ i ∈ range d, (exactRun a d n i).ncard := by
  have hstep : ∀ m, (atLeastRun a d n 0).ncard =
      ∑ i ∈ range m, (exactRun a d n i).ncard + (atLeastRun a d n m).ncard := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, sum_range_succ, add_assoc]
      congr 1
      have hsub : atLeastRun a d n (m + 1) ⊆ atLeastRun a d n m :=
        fun x hx => ⟨hx.1, hasRunAt_mono hx.2 (by omega)⟩
      have hdiff : exactRun a d n m = atLeastRun a d n m \ atLeastRun a d n (m + 1) :=
        Set.ext fun x => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun h => h3 h.2⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩⟩
      rw [hdiff, Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)]
  have h0 : atLeastRun a d n 0 = {x : Fin n → α | ¬ ContainsRun a d x} :=
    Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, by omega, fun j _ hj => by omega⟩⟩
  have hd : atLeastRun a d n d = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hx.1 ⟨0, hx.2⟩
  rw [← h0, hstep d, hd, Set.ncard_empty, add_zero]

private theorem exactRun_succ_succ (a : α) {d : ℕ} (n i : ℕ) (hi : i + 1 < d) :
    exactRun a d (n + 1) (i + 1) =
      (fun t : Fin n → α => (Fin.cons a t : Fin (n + 1) → α)) '' exactRun a d n i := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [← Fin.cons_self_tail y] at h1 h2 h3
    obtain ⟨hy0, h2⟩ := hasRunAt_cons_succ.1 h2
    refine ⟨Fin.tail y, ⟨fun h => h1 (containsRun_cons.2 (Or.inr h)), h2,
      fun h => h3 (hasRunAt_cons_succ.2 ⟨hy0, h⟩)⟩, ?_⟩
    rw [← hy0]
    exact Fin.cons_self_tail y
  · rintro ⟨t, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨fun h => ?_, hasRunAt_cons_succ.2 ⟨rfl, h2⟩,
      fun h => h3 (hasRunAt_cons_succ.1 h).2⟩
    rcases containsRun_cons.1 h with h | h
    · exact h3 (hasRunAt_mono (hasRunAt_cons_succ.1 h).2 (by omega))
    · exact h1 h

private theorem exactRun_succ_zero (a : α) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    exactRun a d (n + 1) 0 =
      (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α)) ''
        ({c | c ≠ a} ×ˢ {t | ¬ ContainsRun a d t}) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  ext y
  constructor
  · rintro ⟨h1, -, h3⟩
    rw [← Fin.cons_self_tail y] at h1 h3
    have hy0 : y 0 ≠ a := fun h =>
      h3 (hasRunAt_cons_succ.2 ⟨h, by omega, fun j _ hj => by omega⟩)
    refine ⟨(y 0, Fin.tail y), ⟨hy0, fun h => h1 (containsRun_cons.2 (Or.inr h))⟩, ?_⟩
    exact Fin.cons_self_tail y
  · rintro ⟨⟨c, t⟩, ⟨hc, ht⟩, rfl⟩
    refine ⟨fun h => ?_, ⟨by omega, fun j _ hj => by omega⟩,
      fun h => hc (hasRunAt_cons_succ.1 h).1⟩
    rcases containsRun_cons.1 h with h | h
    · exact hc (hasRunAt_cons_succ.1 h).1
    · exact ht h

private theorem ncard_exactRun_succ_zero [Fintype α] (a : α) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (exactRun a d (n + 1) 0).ncard =
      (Fintype.card α - 1) * {t : Fin n → α | ¬ ContainsRun a d t}.ncard := by
  have hinj : Function.Injective
      (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α)) :=
    fun p q h => Prod.ext (Fin.cons_injective2 h).1 (Fin.cons_injective2 h).2
  rw [exactRun_succ_zero a hd, Set.ncard_image_of_injective _ hinj, Set.ncard_prod]
  congr 1
  have hc : {c : α | c ≠ a} = {a}ᶜ := by ext c; simp
  have := Set.ncard_add_ncard_compl ({a} : Set α)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at this
  rw [hc]
  omega

private theorem geom_bound {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) {d : ℕ} (hd : 1 ≤ d) :
    (1 - μ) * ∑ i ∈ range d, (μ / (1 - μ ^ (d + 1))) ^ i ≤ 1 - μ ^ (d + 1) ∧
      ∑ i ∈ range d, (μ / (1 - μ ^ (d + 1))) ^ i ≤ 3 := by
  set lam := 1 - μ ^ (d + 1) with hlam
  set s := μ / lam with hs
  have hpow : μ ^ (d + 1) ≤ 1 / 4 := by
    calc μ ^ (d + 1) ≤ μ ^ 2 := pow_le_pow_of_le_one hμ0.le (by linarith) (by omega)
      _ ≤ (1 / 2) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  have hpow0 : 0 < μ ^ (d + 1) := pow_pos hμ0 _
  have hlam0 : 3 / 4 ≤ lam := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  have hlampos : 0 < lam := by linarith
  have hs0 : 0 < s := div_pos hμ0 hlampos
  have hs1 : s ≤ 2 / 3 := by
    rw [hs, div_le_iff₀ hlampos]
    linarith
  have hgeom : (∑ i ∈ range d, s ^ i) * (1 - s) = 1 - s ^ d := geom_sum_mul_neg s d
  have hsd0 : 0 ≤ s ^ d := pow_nonneg hs0.le _
  have h1s : 0 < 1 - s := by linarith
  refine ⟨?_, ?_⟩
  · -- `(1 - μ) (1 - s ^ d) ≤ lam (1 - s)`, then divide by `1 - s`.
    have hlamd : lam ^ d ≤ 1 := pow_le_one₀ hlampos.le hlam1
    have hsd : s ^ d * lam ^ d = μ ^ d := by
      rw [← mul_pow, hs, div_mul_cancel₀ _ hlampos.ne']
    have hkey : μ ^ (d + 1) ≤ (1 - μ) * s ^ d := by
      have h1 : μ ^ (d + 1) * lam ^ d ≤ (1 - μ) * μ ^ d := by
        rw [pow_succ]
        have hmd : 0 ≤ μ ^ d := pow_nonneg hμ0.le _
        nlinarith [mul_le_mul_of_nonneg_left hlamd hmd]
      have hlamdpos : 0 < lam ^ d := pow_pos hlampos _
      rw [← hsd] at h1
      nlinarith
    have hmain : (1 - μ) * (1 - s ^ d) ≤ lam * (1 - s) := by
      have : lam * s = μ := by rw [hs, mul_div_cancel₀ _ hlampos.ne']
      nlinarith
    have := mul_le_mul_of_nonneg_left (le_refl (1 - s)) (le_refl (0 : ℝ))
    rw [← hgeom] at hmain
    exact le_of_mul_le_mul_right (by linarith) h1s
  · have hle : (∑ i ∈ range d, s ^ i) * (1 - s) ≤ 1 := by rw [hgeom]; linarith
    have : (∑ i ∈ range d, s ^ i) * (1 / 3) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith)
        (sum_nonneg fun i _ => pow_nonneg hs0.le i)) hle
    linarith

private theorem ncard_exactRun_le [Fintype α] (hσ : 2 ≤ Fintype.card α) (a : α) {d : ℕ}
    (hd : 1 ≤ d) (n : ℕ) : ∀ i < d, ((exactRun a d n i).ncard : ℝ) ≤
      ((Fintype.card α : ℝ) * (1 - ((Fintype.card α : ℝ)⁻¹) ^ (d + 1))) ^ n *
        ((Fintype.card α : ℝ)⁻¹ / (1 - ((Fintype.card α : ℝ)⁻¹) ^ (d + 1))) ^ i := by
  set σ : ℝ := (Fintype.card α : ℝ) with hσdef
  set μ : ℝ := σ⁻¹ with hμdef
  have hσ2 : (2 : ℝ) ≤ σ := by rw [hσdef]; exact_mod_cast hσ
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 < μ := inv_pos.2 hσ0
  have hμ : μ ≤ 1 / 2 := by
    rw [hμdef]
    exact inv_anti₀ (by norm_num) hσ2 |>.trans_eq (by norm_num)
  obtain ⟨hK, -⟩ := geom_bound hμ0 hμ hd
  set lam := 1 - μ ^ (d + 1) with hlam
  have hlampos : 0 < lam := by
    have : μ ^ (d + 1) ≤ μ := pow_le_of_le_one hμ0.le (by linarith) (by omega)
    linarith
  have hσμ : σ * μ = 1 := mul_inv_cancel₀ hσ0.ne'
  induction n with
  | zero =>
    intro i hi
    rcases i with _ | i
    · have : exactRun a d 0 0 = Set.univ := Set.eq_univ_of_forall fun x =>
        ⟨fun ⟨c, hc, _⟩ => by omega, ⟨by omega, fun j _ hj => by omega⟩,
          fun h => by have := h.1; omega⟩
      rw [this, Set.ncard_univ, Nat.card_unique]
      simp
    · have : exactRun a d 0 (i + 1) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => by have := hx.2.1.1; omega
      rw [this, Set.ncard_empty, Nat.cast_zero]
      positivity
  | succ n ih =>
    intro i hi
    rcases i with _ | i
    · rw [ncard_exactRun_succ_zero a hd, ncard_avoid_eq_sum, Nat.cast_mul, Nat.cast_sum,
        Nat.cast_sub (by omega), Nat.cast_one, pow_zero, mul_one]
      have hsum : ∑ i ∈ range d, ((exactRun a d n i).ncard : ℝ) ≤
          (σ * lam) ^ n * ∑ i ∈ range d, (μ / lam) ^ i := by
        rw [mul_sum]
        exact sum_le_sum fun i hi => ih i (mem_range.1 hi)
      have hσ1 : (0 : ℝ) ≤ σ - 1 := by linarith
      calc (σ - 1) * ∑ i ∈ range d, ((exactRun a d n i).ncard : ℝ)
          ≤ (σ - 1) * ((σ * lam) ^ n * ∑ i ∈ range d, (μ / lam) ^ i) :=
            mul_le_mul_of_nonneg_left hsum hσ1
        _ = (σ * lam) ^ n * (σ * ((1 - μ) * ∑ i ∈ range d, (μ / lam) ^ i)) := by
            have : σ - 1 = σ * (1 - μ) := by rw [mul_sub, hσμ, mul_one]
            rw [this]; ring
        _ ≤ (σ * lam) ^ n * (σ * lam) := by
            gcongr
        _ = (σ * lam) ^ (n + 1) := (pow_succ _ _).symm
    · have hinj : Function.Injective (fun t : Fin n → α => (Fin.cons a t : Fin (n + 1) → α)) :=
        fun t₁ t₂ h => (Fin.cons_injective2 h).2
      rw [exactRun_succ_succ a n i hi, Set.ncard_image_of_injective _ hinj]
      calc ((exactRun a d n i).ncard : ℝ) ≤ (σ * lam) ^ n * (μ / lam) ^ i := ih i (by omega)
        _ = (σ * lam) ^ (n + 1) * (μ / lam) ^ (i + 1) := by
            have : σ * lam * (μ / lam) = 1 := by
              rw [mul_assoc, mul_div_cancel₀ _ hlampos.ne', hσμ]
            rw [pow_succ, pow_succ, mul_mul_mul_comm, this, mul_one]

/-- **Words avoiding a run.** For a finite alphabet `α` of size `σ ≥ 2`, a letter `a` and `d ≥ 1`,
at most `3 σ ^ n (1 - σ⁻¹ ^ (d + 1)) ^ n` words `x : Fin n → α` do not contain `a ^ d`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Sections 3.2.2–3.2.3, Lemmas 4–6 (the eigenvector `(1, s, …, s^{d-1})` with
`s = μ / λ₀`, `λ₀ < 1 - μ^{d+1}` and `‖ν₀‖₁ < 3`). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem ncard_not_containsRun_le [Fintype α] (hσ : 2 ≤ Fintype.card α) (a : α) {d : ℕ}
    (hd : 1 ≤ d) (n : ℕ) :
    ({x : Fin n → α | ¬ ContainsRun a d x}.ncard : ℝ) ≤
      3 * (Fintype.card α : ℝ) ^ n * (1 - ((Fintype.card α : ℝ)⁻¹) ^ (d + 1)) ^ n := by
  set σ : ℝ := (Fintype.card α : ℝ) with hσdef
  set μ : ℝ := σ⁻¹ with hμdef
  have hσ2 : (2 : ℝ) ≤ σ := by rw [hσdef]; exact_mod_cast hσ
  have hσ0 : 0 < σ := by linarith
  have hμ0 : 0 < μ := inv_pos.2 hσ0
  have hμ : μ ≤ 1 / 2 := by
    rw [hμdef]
    exact inv_anti₀ (by norm_num) hσ2 |>.trans_eq (by norm_num)
  obtain ⟨-, hS⟩ := geom_bound hμ0 hμ hd
  have hlampos : 0 < 1 - μ ^ (d + 1) := by
    have : μ ^ (d + 1) ≤ μ := pow_le_of_le_one hμ0.le (by linarith) (by omega)
    linarith
  rw [ncard_avoid_eq_sum, Nat.cast_sum]
  calc ∑ i ∈ range d, ((exactRun a d n i).ncard : ℝ)
      ≤ ∑ i ∈ range d, (σ * (1 - μ ^ (d + 1))) ^ n * (μ / (1 - μ ^ (d + 1))) ^ i :=
        sum_le_sum fun i hi => ncard_exactRun_le hσ a hd n i (mem_range.1 hi)
    _ = (σ * (1 - μ ^ (d + 1))) ^ n * ∑ i ∈ range d, (μ / (1 - μ ^ (d + 1))) ^ i := by
        rw [mul_sum]
    _ ≤ (σ * (1 - μ ^ (d + 1))) ^ n * 3 := by gcongr
    _ = 3 * σ ^ n * (1 - μ ^ (d + 1)) ^ n := by rw [mul_pow]; ring

/-- **The forbidden-word set is a small universal hitting set.** Let `α` be a finite alphabet of
size `σ ≥ 2`, `a` a letter and `w` a length with `d = ⌊log_σ (w / ln w)⌋₊ - 1 ≥ 1`
(`forbiddenRunLength σ w`). Then `forbiddenWordSet a d w` meets every walk of `w` vertices of the
de Bruijn graph of order `w`, and its relative size is at most `σ ^ 2 ln w / w + 3 / w`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2.2, Theorem 2 (the `(O(ln(w)/w), w)`-UHS), and Section 3.2, Lemmas 2 and 6.
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem forbiddenWordSet_hitsWalks_relativeSize_le [Fintype α]
    (hσ : 2 ≤ Fintype.card α) (a : α) {w : ℕ} (hd : 1 ≤ forbiddenRunLength (Fintype.card α) w) :
    HitsWalks (forbiddenWordSet a (forbiddenRunLength (Fintype.card α) w) w) w ∧
      relativeSize (forbiddenWordSet a (forbiddenRunLength (Fintype.card α) w) w) ≤
        (Fintype.card α : ℝ) ^ 2 * Real.log w / w + 3 / w := by
  set d := forbiddenRunLength (Fintype.card α) w with hddef
  set σ : ℝ := (Fintype.card α : ℝ) with hσdef
  have hσ2 : (2 : ℝ) ≤ σ := by rw [hσdef]; exact_mod_cast hσ
  have hσ0 : 0 < σ := by linarith
  have hσ1 : (1 : ℝ) < σ := by linarith
  -- `w ≥ 2`, since `w ≤ 1` gives `d = 0`.
  have hw2 : 2 ≤ w := by
    by_contra hw
    interval_cases w <;> simp [hddef, forbiddenRunLength] at hd
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hlog : 0 < Real.log w := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  set L := Real.logb σ ((w : ℝ) / Real.log w) with hL
  have hfl : ⌊L⌋₊ = d + 1 := by
    have : d = ⌊L⌋₊ - 1 := rfl
    omega
  have hx : 0 < (w : ℝ) / Real.log w := div_pos hwpos hlog
  have hL1 : 1 ≤ L := Nat.floor_pos.1 (by omega)
  have hσL : σ ^ L = (w : ℝ) / Real.log w := Real.rpow_logb hσ0 hσ1.ne' hx
  have hup : σ ^ (d + 1) ≤ (w : ℝ) / Real.log w := by
    rw [← hσL, ← hfl, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hσ1.le (Nat.floor_le (by linarith))
  have hlow : (w : ℝ) / Real.log w < σ ^ (d + 2) := by
    rw [← hσL, show d + 2 = ⌊L⌋₊ + 1 by omega, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hσ1 (by exact_mod_cast Nat.lt_floor_add_one L)
  refine ⟨?_, ?_⟩
  · by_cases hdw : d ≤ w
    · exact (hitsWalks_forbiddenWordSet a hdw).mono (by omega)
    · intro v hv
      exact ⟨⟨0, by omega⟩, Or.inr fun ⟨c, hc, _⟩ => hdw (by omega)⟩
  · -- the two clauses of the definition
    have hunion : forbiddenWordSet a d w =
        {x : Fin w → α | HasRunAt a d x 0} ∪ {x | ¬ ContainsRun a d x} := rfl
    have h1 : ({x : Fin w → α | HasRunAt a d x 0}.ncard : ℝ) ≤ σ ^ w / σ ^ d := by
      by_cases hdw : d ≤ w
      · rw [ncard_hasRunAt_zero a hdw, Nat.cast_pow, ← hσdef, pow_sub₀ _ hσ0.ne' hdw,
          div_eq_mul_inv]
      · have : {x : Fin w → α | HasRunAt a d x 0} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx => hdw (by have := hx.1; omega)
        rw [this, Set.ncard_empty, Nat.cast_zero]
        positivity
    have h2 : ({x : Fin w → α | ¬ ContainsRun a d x}.ncard : ℝ) ≤ 3 * σ ^ w / w := by
      have hb := ncard_not_containsRun_le hσ a hd w
      rw [← hσdef] at hb
      set t := (σ⁻¹) ^ (d + 1) with ht
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hσ1.le)
      have hwt : Real.log w ≤ w * t := by
        have : Real.log w / w ≤ t := by
          rw [ht, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
          calc Real.log w / w * σ ^ (d + 1) ≤ Real.log w / w * ((w : ℝ) / Real.log w) := by
                gcongr
            _ = 1 := by field_simp
        rwa [div_le_iff₀ hwpos, mul_comm] at this
      have hexp : (1 - t) ^ w ≤ (w : ℝ)⁻¹ := by
        calc (1 - t) ^ w ≤ (Real.exp (-t)) ^ w :=
              pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg t) w
          _ = Real.exp (-(w * t)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-Real.log w) := Real.exp_le_exp.2 (by linarith)
          _ = (w : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hwpos]
      calc ({x : Fin w → α | ¬ ContainsRun a d x}.ncard : ℝ) ≤ 3 * σ ^ w * (1 - t) ^ w := hb
        _ ≤ 3 * σ ^ w * (w : ℝ)⁻¹ := by gcongr
        _ = 3 * σ ^ w / w := by rw [div_eq_mul_inv]
    have hσw : 0 < σ ^ w := pow_pos hσ0 w
    have hsplit : ((forbiddenWordSet a d w).ncard : ℝ) ≤ σ ^ w / σ ^ d + 3 * σ ^ w / w := by
      rw [hunion]
      calc (({x : Fin w → α | HasRunAt a d x 0} ∪ {x | ¬ ContainsRun a d x}).ncard : ℝ)
          ≤ ({x : Fin w → α | HasRunAt a d x 0}.ncard + {x : Fin w → α |
              ¬ ContainsRun a d x}.ncard : ℕ) := by exact_mod_cast Set.ncard_union_le _ _
        _ ≤ σ ^ w / σ ^ d + 3 * σ ^ w / w := by push_cast; linarith
    have hd2 : 1 / σ ^ d ≤ σ ^ 2 * Real.log w / w := by
      have hσd : 0 < σ ^ d := pow_pos hσ0 d
      rw [div_le_div_iff₀ hσd hwpos, one_mul]
      have : (w : ℝ) < σ ^ (d + 2) * Real.log w := by
        rwa [div_lt_iff₀ hlog] at hlow
      rw [pow_add] at this
      nlinarith
    calc relativeSize (forbiddenWordSet a d w)
        = ((forbiddenWordSet a d w).ncard : ℝ) / σ ^ w := rfl
      _ ≤ (σ ^ w / σ ^ d + 3 * σ ^ w / w) / σ ^ w := by gcongr
      _ = 1 / σ ^ d + 3 / w := by field_simp
      _ ≤ σ ^ 2 * Real.log w / w + 3 / w := by linarith

end MetaMathlibExt.UniversalHittingSet

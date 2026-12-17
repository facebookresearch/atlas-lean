/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ModMinimizer
public import Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
public import MathlibExt.Combinatorics.Words.UniversalHittingSet
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selection schemes, universal hitting sets and Mykkeltveit sets

A selection scheme with window `w` over an alphabet `α` is a map `f : (Fin w → α) → Fin w`; in a
string it selects, in the window starting at `i`, the position `i + f W_i`. It is the sampling
scheme of `Domains.Biology.ComputationalBiology.ModMinimizer` with `k = 1`, and its density is
the limit `HasDensity` of the expected fraction of distinct selected positions. A context is a
string of `2 w - 1` letters, and the window ending a context selects a new position when its
selected position differs from those of the `w - 1` windows before it in the context.

Over a finite nonempty alphabet and for `w ≥ 1`, the set of such contexts is a universal hitting
set whose relative size is the density of `f`, and for a forward scheme the contexts of `w + 1`
letters whose two windows select different positions form one too. Over a finite nonempty
alphabet, every density of a sampling scheme with `w ≥ 1` lies in `[1 / w, 1]`.

For Mykkeltveit remaining paths, alphabet complement preserves de Bruijn arcs and walks at every
word length. It negates the modified embedding at length zero and at lengths `w ≥ 2`, but not in
general at length one. An avoiding walk crosses from the open upper half-plane to the closed lower
half-plane at most once, so separate bounds on the two parts compose into a bound on the whole walk.
This is the reduction used before the source's polynomial local-trajectory estimates; those
estimates are not proved here.

Over the alphabet `{0, …, σ - 1}`, the modified Mykkeltveit embedding sends a word `x` of length `w`
to `P(x) = ∑ x_i r^{i+1}` with `r = e^{2πi/w}`. A Mykkeltveit set contains exactly one word of each
rotation class on which `P` vanishes, and contains a word `x` with `P(x) ≠ 0` exactly when `P(x)`
lies on the negative real axis or `Im P(x) < 0 < Im P(x₁ ⋯ x_{w-1} x₀)`.

## Main definitions

* `newContexts`: the contexts `S_f` whose last window selects a new position.
* `unitRoot`, `mykkeltveitPosition`, `rotateLeft`, `successor`, `wordComplement`: the root `r`,
  the embedding `P`, rotation `R(x) = x₁ ⋯ x_{w-1} x₀`, successor
  `S_a(x) = x₁ ⋯ x_{w-1} a`, and alphabet complement.
* `IsMykkeltveitSet`: Mykkeltveit sets.

## Main results

* `hitsWalks_newContexts` (Lemma 1), `hasDensity_relativeSize_newContexts` and
  `isRelativeSizeUHS_newContexts` (Theorem 1, local schemes): for `w ≥ 1`, `S_f` meets every walk of
  `w` vertices of the de Bruijn graph of order `2 w - 1`, the density of `f` is the relative size of
  `S_f`, and `S_f` is a `(d, w)`-universal hitting set when `f` has density `d`.
* `hitsWalks_charged` and `isRelativeSizeUHS_charged` (Theorem 1, forward schemes): the contexts of
  `w + 1` letters whose two windows select different positions meet every walk of `w` vertices, and
  for a forward scheme of density `d` they form a `(d, w)`-universal hitting set.
* `HasDensity.one_div_le` and `HasDensity.le_one`: every density of a sampling scheme with `w ≥ 1`
  over a nonempty alphabet lies in `[1 / w, 1]`.
* `unitRoot_mul_mykkeltveitPosition_rotateLeft`, `mykkeltveitPosition_successor` (Lemma 7) and
  `IsMykkeltveitSet.im_nonpos_of_isDeBruijnWalk` (Lemma 8).
* `IsDeBruijnArc.wordComplement`, `IsDeBruijnWalk.wordComplement` and
  `mykkeltveitPosition_wordComplement`: complement preserves the graph structure at every length and
  negates the embedding at length zero and at lengths `w ≥ 2` (corrected Supplementary Definition
  S8).
* `IsMykkeltveitSet.exists_halfPlane_cut` and
  `IsMykkeltveitSet.hitsWalks_of_halfPlane_bounds`: an avoiding walk has one upper/lower cut, and
  separate bounds on the two parts compose into a whole-walk bound (Section 3.4 and Supplementary
  Section S2).
* `isMykkeltveitSet_mykkeltveitSet` and `IsMykkeltveitSet.existsUnique_mem_orbit`: for `w ≥ 3`, the
  set `mykkeltveitSet σ w` is a Mykkeltveit set, and every Mykkeltveit set has exactly one word in
  each rotation class.

## References

* H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting
  sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409,
  Sections 2.1.3, 2.1.4, 2.2, 3.1, 3.3–3.4, and Supplementary Section S2 and Definition S8.
  https://doi.org/10.1089/cmb.2020.0432
-/

namespace Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

open Finset Filter Topology MetaMathlibExt MetaMathlibExt.UniversalHittingSet
open scoped BigOperators
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet

variable {α : Type*}

@[expose] public section

/-- **Contexts selecting a new position.** For a selection scheme `f : (Fin w → α) → Fin w`, a
context is a string `c` of `2 w - 1` letters, whose windows `c[i, w]` (`kmerAt c i _`) start at
`i = 0, …, w - 1`. The context selects a new position when
`f (c[w - 1, w]) + (w - 1) ≠ f (c[i, w]) + i` for every `i < w - 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.1.1, Definition 1 (`S_f`). https://doi.org/10.1089/cmb.2020.0432 -/
def newContexts {w : ℕ} (f : (Fin w → α) → Fin w) : Set (Fin (2 * w - 1) → α) :=
  {c | ∀ i (hi : i < w - 1),
    (f (kmerAt c (w - 1) (by omega)) : ℕ) + (w - 1) ≠ f (kmerAt c i (by omega)) + i}

/-- **Primitive `w`-th root of unity.** For a length `w`, it is `r = e^{2πi/w}`, written
`Complex.exp ((2 π / w) i)`; for `w = 0`, Lean's convention `x / 0 = 0` gives `r = 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Definition 3 (`r_w = e^{2πi/w}`). https://doi.org/10.1089/cmb.2020.0432 -/
noncomputable def unitRoot (w : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / w : ℝ) : ℂ) * Complex.I)

/-- **Modified Mykkeltveit embedding.** For a word `x : Fin w → Fin σ`, with letters read as the
numbers `0, …, σ - 1`, it is the complex number `P(x) = ∑_{i < w} x_i r^{i + 1}` with
`r = unitRoot w`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Definition 3 (Modified Mykkeltveit Embedding).
https://doi.org/10.1089/cmb.2020.0432 -/
noncomputable def mykkeltveitPosition {σ w : ℕ} (x : Fin w → Fin σ) : ℂ :=
  ∑ i : Fin w, ((x i : ℕ) : ℂ) * unitRoot w ^ ((i : ℕ) + 1)

/-- **Pure rotation of a word.** For a word `x : Fin w → Fin σ`, it is `R(x) = x₁ ⋯ x_{w-1} x₀`,
the composite `x ∘ finRotate w`, whose letter `i` is `x (i + 1)` with indices modulo `w`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3 (pure rotation `R(x) = S_{x₀}(x)`). https://doi.org/10.1089/cmb.2020.0432 -/
def rotateLeft {σ w : ℕ} (x : Fin w → Fin σ) : Fin w → Fin σ :=
  x ∘ ⇑(finRotate w)

/-- **Successor of a word.** For a word `x : Fin w → Fin σ` and a letter `a`, it is
`S_a(x) = x₁ ⋯ x_{w-1} a`: its letter `i` is `x (i + 1)` when `i + 1 < w` and `a` otherwise.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3 (successor function `S_a(x)`). https://doi.org/10.1089/cmb.2020.0432 -/
def successor {σ w : ℕ} (x : Fin w → Fin σ) (a : Fin σ) : Fin w → Fin σ :=
  fun i => if h : (i : ℕ) + 1 < w then x ⟨i + 1, h⟩ else a

/-- **Range-preserving alphabet complement of a word.** For a word `x : Fin w → Fin σ`, its
complement replaces its letter `a` by `σ - 1 - a`, and therefore remains in the alphabet
`{0, …, σ - 1}`. This operation preserves the de Bruijn graph; its embedding behavior is stated
below for length zero and for `w ≥ 2`.

Supplementary Definition S8 prints the letter complement as `σ - a`, which is outside that alphabet
when `a = 0`. This definition corrects the evident endpoint error to `σ - 1 - a`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Supplementary Definition S8 (Complements of `w`-mers), with the correction above.
https://doi.org/10.1089/cmb.2020.0432 -/
def wordComplement {σ w : ℕ} (x : Fin w → Fin σ) : Fin w → Fin σ :=
  fun i => (x i).rev

@[simp] public theorem wordComplement_apply {σ w : ℕ} (x : Fin w → Fin σ) (i : Fin w) :
    wordComplement x i = (x i).rev := rfl

/-- Complementing every letter twice recovers the original word.

Source: derived here from the range-preserving correction of Zheng, Kingsford and Marçais (2021),
Supplementary Definition S8. -/
@[simp] public theorem wordComplement_wordComplement {σ w : ℕ} (x : Fin w → Fin σ) :
    wordComplement (wordComplement x) = x := by
  funext i
  simp [wordComplement]

/-- Alphabet complement preserves arcs of the de Bruijn graph.

Source: Zheng, Kingsford and Marçais (2021), Supplementary Definition S8, third property, applied
to the range-preserving correction above. -/
public theorem IsDeBruijnArc.wordComplement {σ w : ℕ} {x y : Fin w → Fin σ}
    (h : IsDeBruijnArc x y) : IsDeBruijnArc (wordComplement x) (wordComplement y) := by
  intro i hi
  change (y i).rev = (x ⟨i + 1, hi⟩).rev
  rw [h i hi]

/-- Pointwise alphabet complement preserves walks of the de Bruijn graph.

Source: Zheng, Kingsford and Marçais (2021), Supplementary Definition S8, third property, applied
to the range-preserving correction above. -/
public theorem IsDeBruijnWalk.wordComplement {σ w l : ℕ} {v : Fin l → Fin w → Fin σ}
    (h : IsDeBruijnWalk v) : IsDeBruijnWalk fun i => wordComplement (v i) := by
  intro i hi
  exact IsDeBruijnArc.wordComplement (h i hi)

/-- **Mykkeltveit set.** A set `M` of words `Fin w → Fin σ` is a Mykkeltveit set when, writing
`P = mykkeltveitPosition` and `R = rotateLeft`:

* every word `x` with `P x = 0` has exactly one rotation `y ∈ tupleRotationOrbit x` with `y ∈ M`;
* every word `x` with `P x ≠ 0` lies in `M` if and only if `Im P(x) = 0` and `Re P(x) < 0`, or
  `Im P(x) < 0` and `0 < Im P(R(x))`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Definition 4 (Mykkeltveit set). https://doi.org/10.1089/cmb.2020.0432 -/
def IsMykkeltveitSet {σ w : ℕ} (M : Set (Fin w → Fin σ)) : Prop :=
  (∀ x, mykkeltveitPosition x = 0 → ∃! y, y ∈ tupleRotationOrbit x ∧ y ∈ M) ∧
    ∀ x, mykkeltveitPosition x ≠ 0 →
      (x ∈ M ↔ ((mykkeltveitPosition x).im = 0 ∧ (mykkeltveitPosition x).re < 0) ∨
        ((mykkeltveitPosition x).im < 0 ∧ 0 < (mykkeltveitPosition (rotateLeft x)).im))

end

private theorem congr_fin {k : ℕ} {β : Type*} (f : Fin k → β) {a b : ℕ} (ha : a < k)
    (hb : b < k) (h : a = b) : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h
  rfl

private theorem kmerAt_congr {n k : ℕ} (s : Fin n → α) {i i' : ℕ} (h : i + k ≤ n)
    (h' : i' + k ≤ n) (hi : i = i') : kmerAt s i h = kmerAt s i' h' := by
  subst hi
  rfl

private theorem kmerAt_kmerAt {n m k : ℕ} (s : Fin n → α) (i : ℕ) (h : i + m ≤ n) (j : ℕ)
    (h' : j + k ≤ m) : kmerAt (kmerAt s i h) j h' = kmerAt s (i + j) (by omega) := by
  funext p
  exact congr_fin s _ _ (by simp only; omega)

/-! ### Contexts of local schemes -/

/-- **New-position contexts hit every walk of `w` vertices.** For `w ≥ 1` and every selection
scheme `f : (Fin w → α) → Fin w`, the set `newContexts f` meets every walk of `w` vertices of the
de Bruijn graph of order `2 w - 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.1.2, Lemma 1. https://doi.org/10.1089/cmb.2020.0432 -/
public theorem hitsWalks_newContexts {w : ℕ} (hw : 0 < w) (f : (Fin w → α) → Fin w) :
    HitsWalks (newContexts f) w := by
  classical
  rw [hitsWalks_iff_isUniversalHittingSet (by omega) hw]
  intro s
  let p : ℕ → ℕ := fun t =>
    if ht : t + w ≤ w + (2 * w - 1) - 1 then t + f (kmerAt s t ht) else 0
  have hp : ∀ t (ht : t + w ≤ w + (2 * w - 1) - 1), p t = t + f (kmerAt s t ht) :=
    fun t ht => by simp only [p, ht, ↓reduceDIte]
  have hex : ∃ t, t + w ≤ w + (2 * w - 1) - 1 ∧ p t = p (2 * w - 2) :=
    ⟨2 * w - 2, by omega, rfl⟩
  obtain ⟨m, ⟨hmN, hmp⟩, hmin⟩ : ∃ m, (m + w ≤ w + (2 * w - 1) - 1 ∧ p m = p (2 * w - 2)) ∧
      ∀ t < m, ¬ (t + w ≤ w + (2 * w - 1) - 1 ∧ p t = p (2 * w - 2)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hlast := hp (2 * w - 2) (by omega)
  have hmval := hp m hmN
  have hfm := (f (kmerAt s m hmN)).2
  have hm1 : w - 1 ≤ m := by omega
  refine ⟨m - (w - 1), by omega, fun j hj heq => ?_⟩
  rw [kmerAt_kmerAt, kmerAt_kmerAt,
    kmerAt_congr s (i := m - (w - 1) + (w - 1)) (i' := m) _ hmN (by omega)] at heq
  have hjN : m - (w - 1) + j + w ≤ w + (2 * w - 1) - 1 := by omega
  have := hp _ hjN
  exact hmin (m - (w - 1) + j) (by omega) ⟨hjN, by omega⟩

/-- **Contexts with two different selections hit every walk of `w` vertices.** For `w ≥ 1` and
every selection scheme `f` on windows of `w` letters (a sampling scheme with `k = 1`), the
contexts `c` of `w + 1` letters with `Charged f c`, whose two windows select different positions,
meet every walk of `w` vertices of the de Bruijn graph of order `w + 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.1.2, proof of Theorem 4 (forward schemes look back one window).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem hitsWalks_charged {w : ℕ} (hw : 0 < w) (f : (Fin (w + 1 - 1) → α) → Fin w) :
    HitsWalks {c : Fin (w + 1) → α | Charged f c} w := by
  rw [hitsWalks_iff_isUniversalHittingSet (by omega) hw]
  intro s
  by_contra hno
  have hstep : ∀ t (ht : t < w), (f (kmerAt (k := w + 1 - 1) s t (by omega)) : ℕ) =
      f (kmerAt (k := w + 1 - 1) s (t + 1) (by omega)) + 1 := by
    intro t ht
    by_contra hne
    refine hno ⟨t, by omega, ?_⟩
    change (f (firstWindow _) : ℕ) ≠ f (secondWindow _) + 1
    have h1 : firstWindow (kmerAt (k := w + 1) s t (by omega)) =
        kmerAt (k := w + 1 - 1) s t (by omega) := rfl
    have h2 : secondWindow (kmerAt (k := w + 1) s t (by omega)) =
        kmerAt (k := w + 1 - 1) s (t + 1) (by omega) := by
      funext j
      exact congr_fin s _ _ (by simp only; omega)
    rw [h1, h2]
    exact hne
  have hsum : ∀ t (ht : t ≤ w), (f (kmerAt (k := w + 1 - 1) s 0 (by omega)) : ℕ) =
      f (kmerAt (k := w + 1 - 1) s t (by omega)) + t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [ih (by omega), hstep t (by omega)]
      ring
  have := hsum w le_rfl
  have := (f (kmerAt (k := w + 1 - 1) s 0 (by omega))).2
  omega

private theorem relativeSize_setOf_eq_uniformProb [Fintype α] {n : ℕ}
    (P : (Fin n → α) → Prop) : relativeSize {c | P c} = uniformProb n P := by
  rw [relativeSize, uniformProb, ← Nat.card_coe_set_eq]
  rfl

/-- **Forward schemes give universal hitting sets.** For a finite nonempty alphabet, `w ≥ 1` and a
forward selection scheme `f` on windows of `w` letters (`IsForward f` with `k = 1`) of density
`d`, the set of contexts `c` of `w + 1` letters with `Charged f c` is a `(d, w)`-universal hitting
set.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2.1, Theorem 1 (forward schemes), and Section 3.1.2, Theorem 4.
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem isRelativeSizeUHS_charged [Fintype α] [Nonempty α] {w : ℕ} (hw : 0 < w)
    {f : (Fin (w + 1 - 1) → α) → Fin w} (hf : IsForward f) {d : ℝ} (hd : HasDensity f d) :
    IsRelativeSizeUHS {c : Fin (w + 1) → α | Charged f c} d w :=
  ⟨by rw [relativeSize_setOf_eq_uniformProb]; exact tendsto_nhds_unique hf.hasDensity hd,
    hitsWalks_charged hw f⟩

/-! ### Density of local schemes -/

private theorem card_image_range_eq_card_filter (a : ℕ → ℕ) (m : ℕ) :
    ((range (m + 1)).image a).card =
      ((range (m + 1)).filter (fun i => ∀ j < i, a j ≠ a i)).card := by
  induction m with
  | zero => simp [Finset.filter_singleton]
  | succ m ih =>
    rw [range_add_one (n := m + 1), image_insert, filter_insert]
    by_cases hmem : a (m + 1) ∈ (range (m + 1)).image a
    · have hn : ¬ ∀ j < m + 1, a j ≠ a (m + 1) := by
        obtain ⟨j, hj, hja⟩ := mem_image.1 hmem
        exact fun h => h j (mem_range.1 hj) hja
      rw [insert_eq_of_mem hmem, ih]
      split_ifs
      rfl
    · have hy : ∀ j < m + 1, a j ≠ a (m + 1) := fun j hj hja =>
        hmem (mem_image.2 ⟨j, mem_range.2 hj, hja⟩)
      rw [card_insert_of_notMem hmem, ih]
      split_ifs
      rw [card_insert_of_notMem (by simp)]

private def ctxEmb {n p : ℕ} (r : ℕ) (h : r + p ≤ n) : Fin p ↪ Fin n :=
  ⟨fun j => ⟨r + j, by have := j.2; omega⟩, fun a b hab => by
    simp only [Fin.mk.injEq] at hab; exact Fin.ext (by omega)⟩

private theorem sum_comp_emb [Fintype α] {n p : ℕ} (e : Fin p ↪ Fin n)
    (g : (Fin p → α) → ℝ) :
    ∑ s : Fin n → α, g (s ∘ e) = (Fintype.card α : ℝ) ^ (n - p) * ∑ c : Fin p → α, g c := by
  classical
  set T : Finset (Fin n) := Finset.univ.map e
  let E := Equiv.piEquivPiSubtypeProd (fun x => x ∈ T) (fun _ => α)
  have hι : Function.Bijective (fun j : Fin p => (⟨e j, by simp [T]⟩ : {x // x ∈ T})) := by
    constructor
    · intro a b h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨j, rfl⟩
  let ιe := Equiv.ofBijective _ hι
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  have hinner : ∀ u : {x // x ∈ T} → α, ∀ v : {x // x ∉ T} → α,
      g (E.symm (u, v) ∘ e) = g (u ∘ ιe) := by
    intro u v
    congr 1
    funext j
    simp [E, ιe, T, Equiv.piEquivPiSubtypeProd_symm_apply]
  simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card ({x // x ∉ T} → α) = Fintype.card α ^ (n - p) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [← Finset.mul_sum, hcard]
  push_cast
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr ιe (Equiv.refl α)).symm _ _ (fun u => by
    congr 1)

private theorem expect_comp_emb [Fintype α] [Nonempty α] {n p : ℕ}
    (e : Fin p ↪ Fin n) (g : (Fin p → α) → ℝ) :
    𝔼 s : Fin n → α, g (s ∘ e) = 𝔼 c : Fin p → α, g c := by
  have hpn : p ≤ n := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpn
  have hσ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.card_univ, sum_comp_emb, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  field_simp

private theorem expect_indicator_eq_relativeSize [Fintype α] [Nonempty α] {p : ℕ}
    (S : Set (Fin p → α)) [DecidablePred (· ∈ S)] :
    𝔼 c : Fin p → α, (if c ∈ S then (1 : ℝ) else 0) = relativeSize S := by
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ, relativeSize,
    Fintype.card_fun, Fintype.card_fin, Set.ncard_eq_toFinset_card']
  push_cast
  congr 2
  simp

open Classical in
/- The indicator that the context of `2 w - 1` letters starting at `r` lies in `newContexts f`. -/
private noncomputable def ctxIndicator {w n : ℕ} (f : (Fin w → α) → Fin w) (s : Fin n → α)
    (r : ℕ) : ℕ :=
  if h : r + (2 * w - 1) ≤ n then (if kmerAt s r h ∈ newContexts f then 1 else 0) else 0

/-- **Density of a local scheme from its contexts.** For a finite nonempty alphabet, `w ≥ 1` and
every selection scheme `f : (Fin w → α) → Fin w` (a sampling scheme with `k = 1`), the density of
`f` exists and equals the relative size `|S_f| / σ ^ (2 w - 1)` of `newContexts f`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.1.4 and Section 3.1.1 (the expected density is `|S_f| / σ^{2w-1}`).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem hasDensity_relativeSize_newContexts [Fintype α] [Nonempty α] {w : ℕ}
    (hw : 0 < w) (f : (Fin w → α) → Fin w) :
    HasDensity (k := 1) f (relativeSize (newContexts f)) := by
  classical
  set ρ := relativeSize (newContexts f) with hρ
  -- the count of distinct selected positions, split at window `w - 1`
  have hcount : ∀ m, w - 1 ≤ m → ∀ s : Fin (m + (w + 1 - 1)) → α,
      ∃ X : ℕ, X ≤ w - 1 ∧ ((range (m + 1)).image (selPos (k := 1) f s)).card =
        X + ∑ r ∈ range (m + 2 - w), ctxIndicator f s r := by
    intro m hm s
    have hsel : ∀ i (hi : i ≤ m), selPos (k := 1) f s i =
        i + f (kmerAt (k := w) s i (by omega)) := fun i hi => by
      simp only [selPos, hi, ↓reduceDIte]
      rfl
    have hfirst : ∀ r (hr : r ≤ m + 1 - w),
        (∀ j < r + (w - 1), selPos (k := 1) f s j ≠ selPos (k := 1) f s (r + (w - 1))) ↔
          kmerAt (k := 2 * w - 1) s r (by omega) ∈ newContexts f := by
      intro r hr
      constructor
      · intro h t ht heq
        rw [kmerAt_kmerAt, kmerAt_kmerAt] at heq
        refine h (r + t) (by omega) ?_
        rw [hsel (r + t) (by omega), hsel (r + (w - 1)) (by omega)]
        omega
      · intro h j hj heq
        rw [hsel j (by omega), hsel (r + (w - 1)) (by omega)] at heq
        by_cases hjr : r ≤ j
        · refine h (j - r) (by omega) ?_
          rw [kmerAt_kmerAt, kmerAt_kmerAt,
            kmerAt_congr s (i := r + (j - r)) (i' := j) _ (by omega) (by omega)]
          omega
        · have := (f (kmerAt s j (by omega))).2
          omega
    rw [card_image_range_eq_card_filter, card_filter]
    have hsplit : m + 1 = (w - 1) + (m + 2 - w) := by omega
    rw [hsplit, sum_range_add]
    refine ⟨∑ x ∈ range (w - 1), if ∀ j < x, selPos (k := 1) f s j ≠ selPos (k := 1) f s x
      then 1 else 0, ?_, ?_⟩
    · calc _ ≤ ∑ x ∈ range (w - 1), 1 := sum_le_sum fun x _ => by split_ifs <;> simp
        _ = w - 1 := by simp
    · congr 1
      refine sum_congr rfl fun r hr => ?_
      have hr' : r ≤ m + 1 - w := by have := mem_range.1 hr; omega
      simp only [ctxIndicator, show r + (2 * w - 1) ≤ m + (w + 1 - 1) by omega, ↓reduceDIte]
      rw [show w - 1 + r = r + (w - 1) by omega]
      exact if_congr (hfirst r hr') rfl rfl
  -- bounds on the expected density
  have hρ0 : 0 ≤ ρ := by rw [hρ, relativeSize]; positivity
  have hbounds : ∀ m, w - 1 ≤ m →
      ρ * ((m : ℝ) / (m + w)) + ρ * (2 - w) * ((m : ℝ) + w)⁻¹ ≤ expectedDensity (k := 1) f m ∧
      expectedDensity (k := 1) f m ≤
        ρ * ((m : ℝ) / (m + w)) + ρ * (2 - w) * ((m : ℝ) + w)⁻¹ +
          (w - 1) * ((m : ℝ) + w)⁻¹ := by
    intro m hm
    choose X hX hXc using hcount m hm
    have hmw : (0 : ℝ) < m + w := by positivity
    have hpd : ∀ s : Fin (m + (w + 1 - 1)) → α, particularDensity (k := 1) f s =
        ((X s : ℝ) + ∑ r ∈ range (m + 2 - w), (ctxIndicator f s r : ℝ)) / ((m : ℝ) + w) := by
      intro s
      rw [particularDensity, hXc s]
      push_cast
      rfl
    have hEr : ∀ r ∈ range (m + 2 - w),
        𝔼 s : Fin (m + (w + 1 - 1)) → α, (ctxIndicator f s r : ℝ) = ρ := by
      intro r hr
      have hr' := mem_range.1 hr
      have hb : r + (2 * w - 1) ≤ m + (w + 1 - 1) := by omega
      have h := expect_comp_emb (α := α) (ctxEmb (n := m + (w + 1 - 1)) (p := 2 * w - 1) r hb)
        (fun c => if c ∈ newContexts f then (1 : ℝ) else 0)
      rw [expect_indicator_eq_relativeSize] at h
      rw [hρ, ← h]
      refine Finset.expect_congr rfl fun s _ => ?_
      simp only [ctxIndicator, hb, ↓reduceDIte]
      push_cast
      rfl
    have hE : expectedDensity (k := 1) f m =
        ((𝔼 s : Fin (m + (w + 1 - 1)) → α, (X s : ℝ)) + (m + 2 - w : ℕ) * ρ) /
          ((m : ℝ) + w) := by
      rw [expectedDensity, Finset.expect_congr rfl (fun s _ => hpd s), ← Finset.expect_div,
        Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.sum_congr rfl hEr,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hX0 : (0 : ℝ) ≤ 𝔼 s : Fin (m + (w + 1 - 1)) → α, (X s : ℝ) :=
      Finset.expect_nonneg fun s _ => by positivity
    have hX1 : 𝔼 s : Fin (m + (w + 1 - 1)) → α, (X s : ℝ) ≤ (w : ℝ) - 1 := by
      calc 𝔼 s : Fin (m + (w + 1 - 1)) → α, (X s : ℝ)
          ≤ 𝔼 _s : Fin (m + (w + 1 - 1)) → α, ((w : ℝ) - 1) :=
            Finset.expect_le_expect fun s _ => by
              have h1 : ((X s : ℕ) : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast hX s
              rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
        _ = (w : ℝ) - 1 := Finset.expect_const Finset.univ_nonempty _
    have hcast : ((m + 2 - w : ℕ) : ℝ) = (m : ℝ) - w + 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hlowEq : ρ * ((m : ℝ) / (m + w)) + ρ * (2 - w) * ((m : ℝ) + w)⁻¹ =
        ((m : ℝ) - w + 2) * ρ / ((m : ℝ) + w) := by
      field_simp
      ring
    have hupEq : ρ * ((m : ℝ) / (m + w)) + ρ * (2 - w) * ((m : ℝ) + w)⁻¹ +
        (w - 1) * ((m : ℝ) + w)⁻¹ = (((m : ℝ) - w + 2) * ρ + (w - 1)) / ((m : ℝ) + w) := by
      field_simp
      ring
    rw [hE, hcast, hupEq, hlowEq]
    exact ⟨(div_le_div_iff_of_pos_right hmw).2 (by linarith),
      (div_le_div_iff_of_pos_right hmw).2 (by linarith)⟩
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + w)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (w : ℝ))))
  have h2 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (w : ℝ)
  have hlow : Tendsto (fun m : ℕ => ρ * ((m : ℝ) / (m + w)) + ρ * (2 - w) * ((m : ℝ) + w)⁻¹)
      atTop (𝓝 ρ) := by
    simpa using (h2.const_mul ρ).add (h1.const_mul (ρ * (2 - w)))
  have hup : Tendsto (fun m : ℕ => ρ * ((m : ℝ) / (m + w)) + ρ * (2 - w) * ((m : ℝ) + w)⁻¹ +
      (w - 1) * ((m : ℝ) + w)⁻¹) atTop (𝓝 ρ) := by
    simpa using hlow.add (h1.const_mul ((w : ℝ) - 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    (eventually_atTop.2 ⟨w - 1, fun m hm => (hbounds m hm).1⟩)
    (eventually_atTop.2 ⟨w - 1, fun m hm => (hbounds m hm).2⟩)

/-- **Local schemes give universal hitting sets.** For a finite nonempty alphabet, `w ≥ 1` and a
selection scheme `f : (Fin w → α) → Fin w` of density `d`, the set `newContexts f` of contexts of
`2 w - 1` letters is a `(d, w)`-universal hitting set.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2.1, Theorem 1 (local schemes), and Section 3.1.2, Theorem 4.
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem isRelativeSizeUHS_newContexts [Fintype α] [Nonempty α] {w : ℕ} (hw : 0 < w)
    {f : (Fin w → α) → Fin w} {d : ℝ} (hd : HasDensity (k := 1) f d) :
    IsRelativeSizeUHS (newContexts f) d w :=
  ⟨tendsto_nhds_unique (hasDensity_relativeSize_newContexts hw f) hd, hitsWalks_newContexts hw f⟩

/-! ### The density range -/

private theorem particularDensity_bounds {w k m : ℕ} (hw : 0 < w)
    (f : (Fin (w + k - 1) → α) → Fin w) (s : Fin (m + (w + k - 1)) → α) :
    ((m : ℝ) + 1) / (w * ((m : ℝ) + w)) ≤ particularDensity f s ∧
      particularDensity f s ≤ ((m : ℝ) + 1) / ((m : ℝ) + w) := by
  classical
  have hmw : (0 : ℝ) < m + w := by positivity
  have hup : ((range (m + 1)).image (selPos f s)).card ≤ m + 1 := by
    simpa using card_image_le (s := range (m + 1)) (f := selPos f s)
  have hlow : m + 1 ≤ w * ((range (m + 1)).image (selPos f s)).card := by
    have := card_le_mul_card_image (range (m + 1)) w (f := selPos f s) (fun b _ => by
      calc ((range (m + 1)).filter (fun i => selPos f s i = b)).card
          ≤ (Icc (b + 1 - w) b).card := card_le_card fun i hi => by
            obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
            have him := mem_range.1 hi1
            simp only [selPos, show i ≤ m by omega, ↓reduceDIte] at hi2
            have := (f (window s i (by omega))).2
            exact mem_Icc.2 ⟨by omega, by omega⟩
        _ ≤ w := by simp; omega)
    simpa using this
  rw [particularDensity]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hmw]
    have : ((m : ℝ) + 1) ≤ w * (((range (m + 1)).image (selPos f s)).card : ℝ) := by
      exact_mod_cast hlow
    nlinarith
  · gcongr
    exact_mod_cast hup

/-- **The density is at least `1 / w`.** For a finite nonempty alphabet, `w ≥ 1` and a sampling
scheme `f` with windows of `w + k - 1` letters, every density `d` of `f` (`HasDensity f d`)
satisfies `1 / w ≤ d`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2 (the density of a local scheme is in the range `[1/w, 1]`).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem HasDensity.one_div_le [Fintype α] [Nonempty α] {w k : ℕ} (hw : 0 < w)
    {f : (Fin (w + k - 1) → α) → Fin w} {d : ℝ} (h : HasDensity f d) : 1 / (w : ℝ) ≤ d := by
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (w * ((m : ℝ) + w))) atTop (𝓝 (1 / w)) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + w)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (w : ℝ))))
    have h2 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (w : ℝ)
    have := ((h2.add h1).const_mul (1 / (w : ℝ)))
    simp only [add_zero, mul_one] at this
    refine this.congr fun m => ?_
    have : (0 : ℝ) < m + w := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  refine le_of_tendsto_of_tendsto' hlim h fun m => ?_
  rw [expectedDensity]
  calc ((m : ℝ) + 1) / (w * ((m : ℝ) + w))
      = 𝔼 _s : Fin (m + (w + k - 1)) → α, ((m : ℝ) + 1) / (w * ((m : ℝ) + w)) :=
        (Finset.expect_const Finset.univ_nonempty _).symm
    _ ≤ _ := Finset.expect_le_expect fun s _ => (particularDensity_bounds hw f s).1

/-- **The density is at most `1`.** For a finite nonempty alphabet, `w ≥ 1` and a sampling scheme
`f` with windows of `w + k - 1` letters, every density `d` of `f` (`HasDensity f d`) satisfies
`d ≤ 1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2 (the density of a local scheme is in the range `[1/w, 1]`).
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem HasDensity.le_one [Fintype α] [Nonempty α] {w k : ℕ} (hw : 0 < w)
    {f : (Fin (w + k - 1) → α) → Fin w} {d : ℝ} (h : HasDensity f d) : d ≤ 1 := by
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + w)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (w : ℝ))))
  have h2 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (w : ℝ)
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + w)) atTop (𝓝 1) := by
    have := h2.add h1
    simp only [add_zero] at this
    refine this.congr fun m => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  refine le_of_tendsto_of_tendsto' h hlim fun m => ?_
  rw [expectedDensity]
  calc _ ≤ 𝔼 _s : Fin (m + (w + k - 1)) → α, ((m : ℝ) + 1) / ((m : ℝ) + w) :=
        Finset.expect_le_expect fun s _ => (particularDensity_bounds hw f s).2
    _ = _ := Finset.expect_const Finset.univ_nonempty _

/-! ### Mykkeltveit sets -/

private theorem unitRoot_pow_self {w : ℕ} (hw : 0 < w) : unitRoot w ^ w = 1 := by
  rw [unitRoot, ← Complex.exp_nat_mul]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have : (w : ℂ) * (((2 * Real.pi / w : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

private theorem unitRoot_pow_mod {w : ℕ} (hw : 0 < w) (n : ℕ) :
    unitRoot w ^ (n % w) = unitRoot w ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n w, pow_add, pow_mul, unitRoot_pow_self hw, one_pow,
    mul_one]

private theorem unitRoot_ne_zero (w : ℕ) : unitRoot w ≠ 0 := Complex.exp_ne_zero _

/-- At word length zero both the original and complemented embeddings are the empty sum.

Source: derived here from the modified embedding definition and the range-preserving correction of
Zheng, Kingsford and Marçais (2021), Supplementary Definition S8. -/
@[simp] public theorem mykkeltveitPosition_wordComplement_zero {σ : ℕ} (x : Fin 0 → Fin σ) :
    mykkeltveitPosition (wordComplement x) = -mykkeltveitPosition x := by
  simp [mykkeltveitPosition]

/-- **Complement negates the modified Mykkeltveit embedding.** For `w ≥ 2`, replacing every letter
`a` by the range-preserving complement `σ - 1 - a` sends `P(x)` to `-P(x)`. No lower bound on `σ`
is needed. At length one this identity is false in general; at length zero both embeddings are the
empty sum, as stated separately.

Supplementary Definition S8 prints `σ - a` and states the negation identity without a restriction on
`w`. This theorem proves the corrected complement and the valid restriction `w ≥ 2`; these changes
are derived here.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Supplementary Definition S8, first property, with the corrections above.
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem mykkeltveitPosition_wordComplement {σ w : ℕ} (hw : 2 ≤ w)
    (x : Fin w → Fin σ) :
    mykkeltveitPosition (wordComplement x) = -mykkeltveitPosition x := by
  have hσ : 0 < σ := by
    have := (x ⟨0, by omega⟩).isLt
    omega
  have hroot : IsPrimitiveRoot (unitRoot w) w := by
    simpa [unitRoot, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      Complex.isPrimitiveRoot_exp w (by omega)
  have hsum : ∑ i : Fin w, unitRoot w ^ ((i : ℕ) + 1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => unitRoot w ^ (i + 1)) w]
    calc
      ∑ i ∈ Finset.range w, unitRoot w ^ (i + 1) =
          unitRoot w * ∑ i ∈ Finset.range w, unitRoot w ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      _ = 0 := by rw [hroot.geom_sum_eq_zero (by omega), mul_zero]
  rw [mykkeltveitPosition, mykkeltveitPosition]
  calc
    ∑ i : Fin w, (((wordComplement x i : Fin σ) : ℕ) : ℂ) *
        unitRoot w ^ ((i : ℕ) + 1) =
        ∑ i : Fin w, ((((σ - 1 : ℕ) : ℂ) - ((x i : ℕ) : ℂ)) *
          unitRoot w ^ ((i : ℕ) + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hnat : ((x i).rev : ℕ) + (x i : ℕ) = σ - 1 := by
        simp only [Fin.val_rev]
        omega
      have hcast : (((((x i).rev : ℕ) : ℂ)) + ((x i : ℕ) : ℂ)) =
          ((σ - 1 : ℕ) : ℂ) := by exact_mod_cast hnat
      have hletter : ((((x i).rev : ℕ) : ℂ)) =
          ((σ - 1 : ℕ) : ℂ) - ((x i : ℕ) : ℂ) := by
        linear_combination hcast
      rw [wordComplement_apply, hletter]
    _ = ((σ - 1 : ℕ) : ℂ) * (∑ i : Fin w, unitRoot w ^ ((i : ℕ) + 1)) -
        ∑ i : Fin w, ((x i : ℕ) : ℂ) * unitRoot w ^ ((i : ℕ) + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = -mykkeltveitPosition x := by
      rw [hsum, mul_zero, zero_sub, mykkeltveitPosition]

/-- For `w ≥ 2`, the imaginary part of the modified embedding changes sign under alphabet
complement.

Source: derived here from the corrected and restricted form of Zheng, Kingsford and Marçais (2021),
Supplementary Definition S8, first property. -/
public theorem mykkeltveitPosition_wordComplement_im {σ w : ℕ} (hw : 2 ≤ w)
    (x : Fin w → Fin σ) :
    (mykkeltveitPosition (wordComplement x)).im = -(mykkeltveitPosition x).im := by
  rw [mykkeltveitPosition_wordComplement hw]
  simp

/-- For `w ≥ 2`, complement transports the open lower half-plane to the open upper half-plane.

Source: derived here from the corrected and restricted form of Zheng, Kingsford and Marçais (2021),
Supplementary Definition S8, first property. -/
@[simp] public theorem mykkeltveitPosition_wordComplement_im_pos_iff {σ w : ℕ} (hw : 2 ≤ w)
    (x : Fin w → Fin σ) :
    0 < (mykkeltveitPosition (wordComplement x)).im ↔
      (mykkeltveitPosition x).im < 0 := by
  rw [mykkeltveitPosition_wordComplement_im hw]
  exact neg_pos

/-- For `w ≥ 2`, complement transports the closed upper half-plane to the closed lower
half-plane.

Source: derived here from the corrected and restricted form of Zheng, Kingsford and Marçais (2021),
Supplementary Definition S8, first property. -/
@[simp] public theorem mykkeltveitPosition_wordComplement_im_nonpos_iff {σ w : ℕ} (hw : 2 ≤ w)
    (x : Fin w → Fin σ) :
    (mykkeltveitPosition (wordComplement x)).im ≤ 0 ↔
      0 ≤ (mykkeltveitPosition x).im := by
  rw [mykkeltveitPosition_wordComplement_im hw]
  exact neg_nonpos

/-- For `w ≥ 2`, alphabet complement preserves exactly the zero-embedding words.

Source: derived here from the corrected and restricted form of Zheng, Kingsford and Marçais (2021),
Supplementary Definition S8, first property. -/
@[simp] public theorem mykkeltveitPosition_wordComplement_eq_zero_iff {σ w : ℕ} (hw : 2 ≤ w)
    (x : Fin w → Fin σ) :
    mykkeltveitPosition (wordComplement x) = 0 ↔ mykkeltveitPosition x = 0 := by
  rw [mykkeltveitPosition_wordComplement hw]
  simp

private theorem finRotate_val {w : ℕ} (i : Fin w) :
    ((finRotate w i : Fin w) : ℕ) = ((i : ℕ) + 1) % w := by
  rcases w with _ | n
  · exact i.elim0
  · have := i.neZero
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- **Rotation turns the embedding clockwise.** For `w ≥ 1` and a word `x : Fin w → Fin σ`,
`r · P(R(x)) = P(x)` with `r = unitRoot w`, `P = mykkeltveitPosition` and `R = rotateLeft`; that
is, `P(R(x))` is `P(x)` turned clockwise by `2π / w` around the origin.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Lemma 7 (Rotations and Embeddings). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem unitRoot_mul_mykkeltveitPosition_rotateLeft {σ w : ℕ} (hw : 0 < w)
    (x : Fin w → Fin σ) : unitRoot w * mykkeltveitPosition (rotateLeft x) =
      mykkeltveitPosition x := by
  rw [mykkeltveitPosition, mykkeltveitPosition, mul_sum,
    ← Equiv.sum_comp (finRotate w) (fun j => ((x j : ℕ) : ℂ) * unitRoot w ^ ((j : ℕ) + 1))]
  refine sum_congr rfl fun i _ => ?_
  rw [rotateLeft, Function.comp_apply, finRotate_val, pow_succ _ ((i + 1) % w), unitRoot_pow_mod hw]
  ring

/-- **Successors shift the embedding horizontally.** For `w ≥ 1`, a word `x : Fin w → Fin σ` and a
letter `a`, `P(S_a(x)) = P(R(x)) + (a - x₀)`, with `P = mykkeltveitPosition`, `S_a = successor`,
`R = rotateLeft` and letters read as numbers.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Lemma 7 (Rotations and Embeddings). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem mykkeltveitPosition_successor {σ w : ℕ} (hw : 0 < w) (x : Fin w → Fin σ)
    (a : Fin σ) : mykkeltveitPosition (successor x a) =
      mykkeltveitPosition (rotateLeft x) + (((a : ℕ) : ℂ) - ((x ⟨0, hw⟩ : ℕ) : ℂ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have hdiff : mykkeltveitPosition (successor x a) - mykkeltveitPosition (rotateLeft x) =
      ((a : ℕ) : ℂ) - ((x ⟨0, hw⟩ : ℕ) : ℂ) := by
    rw [mykkeltveitPosition, mykkeltveitPosition, ← sum_sub_distrib,
      sum_eq_single (Fin.last n)]
    · rw [← sub_mul, Fin.val_last, unitRoot_pow_self hw, mul_one]
      simp only [successor, Fin.val_last, lt_irrefl, ↓reduceDIte, rotateLeft,
        Function.comp_apply, finRotate_last]
      rfl
    · intro i _ hi
      have hi' : (i : ℕ) + 1 < n + 1 := by
        have := Fin.val_lt_last hi
        omega
      simp only [successor, hi', ↓reduceDIte, rotateLeft, Function.comp_apply]
      have : finRotate (n + 1) i = ⟨i + 1, hi'⟩ :=
        Fin.ext (by rw [finRotate_val, Nat.mod_eq_of_lt hi'])
      rw [this]
      simp
    · intro h; exact absurd (mem_univ _) h
  linear_combination hdiff

private theorem isDeBruijnArc_eq_successor {σ w : ℕ} (hw : 0 < w) {x y : Fin w → Fin σ}
    (h : IsDeBruijnArc x y) : y = successor x (y ⟨w - 1, by omega⟩) := by
  funext i
  simp only [successor]
  split_ifs with hi
  · exact h i hi
  · exact congr_fin y _ _ (by omega)

private theorem im_unitRoot_inv_mul_ofReal {w : ℕ} (hw : 0 < w) (t : ℝ) (ht : 0 ≤ t) :
    ((unitRoot w)⁻¹ * (t : ℂ)).im ≤ 0 := by
  rw [unitRoot, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have : 0 ≤ Real.sin (2 * Real.pi / w) := by
    rcases Nat.lt_or_ge w 2 with h | h
    · obtain rfl : w = 1 := by omega
      simp
    · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ w := by exact_mod_cast h
      nlinarith [Real.pi_pos]
  nlinarith

private theorem IsMykkeltveitSet.im_nonpos_succ {σ w : ℕ} (hw : 0 < w)
    {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M) {x y : Fin w → Fin σ}
    (hxy : IsDeBruijnArc x y) (hx : x ∉ M) (him : (mykkeltveitPosition x).im ≤ 0) :
    (mykkeltveitPosition y).im ≤ 0 := by
  rw [isDeBruijnArc_eq_successor hw hxy, mykkeltveitPosition_successor hw]
  simp only [Complex.add_im, Complex.sub_im, Complex.natCast_im, sub_zero, add_zero]
  have hrot : mykkeltveitPosition (rotateLeft x) =
      (unitRoot w)⁻¹ * mykkeltveitPosition x := by
    rw [← unitRoot_mul_mykkeltveitPosition_rotateLeft hw x, ← mul_assoc,
      inv_mul_cancel₀ (unitRoot_ne_zero w), one_mul]
  by_cases h0 : mykkeltveitPosition x = 0
  · rw [hrot, h0, mul_zero, Complex.zero_im]
  have hnot := (hM.2 x h0).not.1 hx
  push Not at hnot
  rcases him.lt_or_eq with hneg | hzero
  · exact hnot.2 hneg
  · have hre : 0 ≤ (mykkeltveitPosition x).re := hnot.1 hzero
    have hP : mykkeltveitPosition x = ((mykkeltveitPosition x).re : ℂ) :=
      Complex.ext (by simp) (by simp [hzero])
    rw [hrot, hP]
    exact im_unitRoot_inv_mul_ofReal hw _ hre

/-- **Avoiding walks stay in the closed lower half-plane.** Let `M` be a Mykkeltveit set of words
`Fin w → Fin σ` with `w ≥ 1`, and `v` a walk of the de Bruijn graph of order `w` with no vertex in
`M`. If `Im P(v i) ≤ 0` for `P = mykkeltveitPosition` and `i ≤ j`, then `Im P(v j) ≤ 0`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Lemma 8. https://doi.org/10.1089/cmb.2020.0432 -/
public theorem IsMykkeltveitSet.im_nonpos_of_isDeBruijnWalk {σ w l : ℕ} (hw : 0 < w)
    {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M) {v : Fin l → Fin w → Fin σ}
    (hv : IsDeBruijnWalk v) (hav : ∀ i, v i ∉ M) {i j : Fin l} (hij : i ≤ j)
    (hi : (mykkeltveitPosition (v i)).im ≤ 0) : (mykkeltveitPosition (v j)).im ≤ 0 := by
  obtain ⟨i, hil⟩ := i
  obtain ⟨j, hjl⟩ := j
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Fin.mk_le_mk.1 hij)
  induction c with
  | zero => exact hi
  | succ c ih =>
    exact hM.im_nonpos_succ hw (hv (i + c) hjl) (hav _) (ih (by omega) (Fin.mk_le_mk.2 (by omega)))

/-- **An avoiding walk has one half-plane cut.** For `w ≥ 1`, every walk avoiding a
Mykkeltveit set has an index
`t` such that the vertices before `t` have embeddings in the open upper half-plane and the vertices
from `t` onward have embeddings in the closed lower half-plane. The cut can be `0` or the walk
length; this covers walks wholly in either half-plane and the empty walk. A zero embedding belongs
to the closed-lower suffix.

This is the path decomposition implicit in Lemma 8 and used to split the remaining-path analysis
into its upper- and lower-half-plane parts.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Lemma 8, and Section 3.4; Supplementary Section S2.
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem IsMykkeltveitSet.exists_halfPlane_cut {σ w l : ℕ} (hw : 0 < w)
    {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M) {v : Fin l → Fin w → Fin σ}
    (hv : IsDeBruijnWalk v) (hav : ∀ i, v i ∉ M) :
    ∃ t ≤ l,
      (∀ i : Fin l, (i : ℕ) < t → 0 < (mykkeltveitPosition (v i)).im) ∧
      ∀ i : Fin l, t ≤ (i : ℕ) → (mykkeltveitPosition (v i)).im ≤ 0 := by
  by_cases hex : ∃ i, (mykkeltveitPosition (v i)).im ≤ 0
  · have hex' : ∃ n : ℕ, ∃ hn : n < l, (mykkeltveitPosition (v ⟨n, hn⟩)).im ≤ 0 := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, i.isLt, hi⟩
    let t := Nat.find hex'
    obtain ⟨htlen, ht⟩ := Nat.find_spec hex'
    refine ⟨t, htlen.le, ?_, ?_⟩
    · intro i hit
      have hmin := Nat.find_min hex' hit
      exact lt_of_not_ge fun hnonpos => hmin ⟨i.isLt, hnonpos⟩
    · intro i hti
      exact hM.im_nonpos_of_isDeBruijnWalk hw hv hav
        (i := ⟨t, htlen⟩) (j := i) (by omega) ht
  · refine ⟨l, le_rfl, ?_, ?_⟩
    · intro i _
      exact lt_of_not_ge fun hi => hex ⟨i, hi⟩
    · intro i hi
      exact absurd hi (Nat.not_le_of_lt i.isLt)

/-- **Compose upper- and lower-half-plane bounds.** Let `M` be a Mykkeltveit set and suppose every
walk avoiding `M` that stays in the open upper half-plane has at most `upper` vertices, while every
such walk in the closed lower half-plane has at most `lower` vertices. Then `M` meets every walk of
`upper + lower + 1` vertices. Here `upper` and `lower` may be zero, `w ≥ 1` is explicit, and no
nonemptiness assumption on the alphabet is required.

The proof splits at the first vertex whose modified Mykkeltveit embedding has nonpositive imaginary
part. Lemma 8 (`IsMykkeltveitSet.im_nonpos_of_isDeBruijnWalk`) keeps the suffix in the closed lower
half-plane, so the two assumed bounds apply to the prefix and suffix. This is the abstract
upper/lower-half-plane composition used before the local-trajectory estimates; it does not supply
those estimates.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Lemma 8, Section 3.4, Lemma 11, and Supplementary Section S2.
https://doi.org/10.1089/cmb.2020.0432 -/
public theorem IsMykkeltveitSet.hitsWalks_of_halfPlane_bounds {σ w upper lower : ℕ}
    (hw : 0 < w) {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M)
    (hupper : ∀ {l : ℕ} (v : Fin l → Fin w → Fin σ), IsDeBruijnWalk v →
      (∀ i, v i ∉ M) → (∀ i, 0 < (mykkeltveitPosition (v i)).im) → l ≤ upper)
    (hlower : ∀ {l : ℕ} (v : Fin l → Fin w → Fin σ), IsDeBruijnWalk v →
      (∀ i, v i ∉ M) → (∀ i, (mykkeltveitPosition (v i)).im ≤ 0) → l ≤ lower) :
    HitsWalks M (upper + lower + 1) := by
  intro v hv
  by_contra hhit
  push Not at hhit
  obtain ⟨t, htlen, hbefore, hafter⟩ := hM.exists_halfPlane_cut hw hv hhit
  let before : Fin t → Fin w → Fin σ := fun i => v ⟨i, by omega⟩
  have hbefore_walk : IsDeBruijnWalk before := by
    intro i hi
    simpa [before] using hv i (by omega)
  have hbefore_avoid : ∀ i, before i ∉ M := fun i => hhit _
  have hbefore_pos : ∀ i, 0 < (mykkeltveitPosition (before i)).im := by
    intro i
    exact hbefore ⟨i, by omega⟩ i.isLt
  have htupper : t ≤ upper := hupper before hbefore_walk hbefore_avoid hbefore_pos
  let after : Fin (upper + lower + 1 - t) → Fin w → Fin σ :=
    fun i => v ⟨t + i, by omega⟩
  have hafter_walk : IsDeBruijnWalk after := by
    intro i hi
    simpa [after, Nat.add_assoc] using hv (t + i) (by omega)
  have hafter_avoid : ∀ i, after i ∉ M := fun i => hhit _
  have hafter_nonpos : ∀ i, (mykkeltveitPosition (after i)).im ≤ 0 := by
    intro i
    have hi : t + (i : ℕ) < upper + lower + 1 := by omega
    simpa [after] using hafter ⟨t + i, hi⟩ (show t ≤ t + (i : ℕ) by omega)
  have htlower : upper + lower + 1 - t ≤ lower :=
    hlower after hafter_walk hafter_avoid hafter_nonpos
  omega

private theorem mykkeltveitPosition_eq_embedding {σ w : ℕ} [NeZero w] (x : Fin w → Fin σ) :
    mykkeltveitPosition x = (embeddingRe (rotateRight x) : ℂ) +
      (embeddingIm (rotateRight x) : ℂ) * Complex.I := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  have hpow : ∀ n : ℕ, unitRoot w ^ n = (Real.cos (2 * Real.pi * n / w) : ℂ) +
      (Real.sin (2 * Real.pi * n / w) : ℂ) * Complex.I := by
    intro n
    rw [unitRoot, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    congr 3 <;> ring_nf
  rw [embeddingRe, embeddingIm, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul, ← sum_add_distrib,
    mykkeltveitPosition]
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin w)) _ _ fun j => ?_
  have hval : (((Equiv.addRight (1 : Fin w)) j : Fin w) : ℕ) = ((j : ℕ) + 1) % w := by
    obtain ⟨n, hn⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    subst hn
    simp only [Equiv.coe_addRight, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hEq := (hpow (((j : ℕ) + 1) % w)).symm.trans
    ((unitRoot_pow_mod hw ((j : ℕ) + 1)).trans (hpow ((j : ℕ) + 1)))
  have hcos : Real.cos (2 * Real.pi * (((j : ℕ) + 1) % w : ℕ) / w) =
      Real.cos (2 * Real.pi * ((j : ℕ) + 1 : ℕ) / w) := by
    have h := congrArg Complex.re hEq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one] at h
    exact h
  have hsin : Real.sin (2 * Real.pi * (((j : ℕ) + 1) % w : ℕ) / w) =
      Real.sin (2 * Real.pi * ((j : ℕ) + 1 : ℕ) / w) := by
    have h := congrArg Complex.im hEq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hrot : rotateRight x ((Equiv.addRight (1 : Fin w)) j) = x j := by
    simp [rotateRight]
  rw [hrot, hval, hcos, hsin, hpow]
  push_cast
  ring

private theorem rotateRight_rotateLeft {σ w : ℕ} [NeZero w] (x : Fin w → Fin σ) :
    rotateRight (rotateLeft x) = x := by
  funext i
  obtain ⟨n, hn⟩ : ∃ n, w = n + 1 := ⟨w - 1, by have := NeZero.ne w; omega⟩
  subst hn
  simp [rotateRight, rotateLeft, finRotate_apply]

private theorem rotateRight_mem_orbit {σ w : ℕ} [NeZero w] (x : Fin w → Fin σ) :
    rotateRight x ∈ tupleRotationOrbit x := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by have := NeZero.ne w; omega⟩
  rw [tupleRotationOrbit_eq_shifts (by omega)]
  refine ⟨n, by omega, fun i => congrArg x (Fin.ext ?_)⟩
  change ((i - 1 : Fin (n + 1)) : ℕ) = ((i : ℕ) + n) % (n + 1)
  rw [Fin.coe_sub_one]
  split_ifs with h
  · subst h
    simp
  · have h1 := i.2
    have h2 : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    rw [show (i : ℕ) + n = ((i : ℕ) - 1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private theorem mem_mykkeltveitSet_iff {σ w : ℕ} [NeZero w] (hw : 3 ≤ w) {x : Fin w → Fin σ}
    (hx : mykkeltveitPosition x ≠ 0) :
    x ∈ mykkeltveitSet σ w ↔
      ((mykkeltveitPosition x).im = 0 ∧ (mykkeltveitPosition x).re < 0) ∨
        ((mykkeltveitPosition x).im < 0 ∧ 0 < (mykkeltveitPosition (rotateLeft x)).im) := by
  have hP := mykkeltveitPosition_eq_embedding x
  have hPR : mykkeltveitPosition (rotateLeft x) =
      (embeddingRe x : ℂ) + (embeddingIm x : ℂ) * Complex.I := by
    rw [mykkeltveitPosition_eq_embedding, rotateRight_rotateLeft]
  have hre : (mykkeltveitPosition x).re = embeddingRe (rotateRight x) := by simp [hP]
  have him : (mykkeltveitPosition x).im = embeddingIm (rotateRight x) := by simp [hP]
  have himR : (mykkeltveitPosition (rotateLeft x)).im = embeddingIm x := by simp [hPR]
  have hrot := embedding_rotateRight x
  simp only [embedding, Prod.mk.injEq] at hrot
  obtain ⟨hR', hI'⟩ := hrot
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi / w)
  have hs : 0 < Real.sin (2 * Real.pi / w) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ w := by exact_mod_cast hw
    nlinarith [Real.pi_pos]
  have hI : embeddingIm x = Real.cos (2 * Real.pi / w) * embeddingIm (rotateRight x) -
      Real.sin (2 * Real.pi / w) * embeddingRe (rotateRight x) := by
    rw [hR', hI']
    linear_combination (-(embeddingIm x)) * hcs
  have hnz : ¬ ∀ y ∈ tupleRotationOrbit x, embeddingIm y = 0 := by
    intro h
    have h1 := h x (self_mem_tupleRotationOrbit x)
    have h2 := h _ (rotateRight_mem_orbit x)
    have h3 := hI'
    rw [h1, h2] at h3
    have hsR : Real.sin (2 * Real.pi / w) * embeddingRe x = 0 := by linarith
    have hR0 : embeddingRe x = 0 := by
      rcases mul_eq_zero.1 hsR with h | h
      · exact absurd h hs.ne'
      · exact h
    apply hx
    rw [hP, hR', hI', hR0, h1]
    simp
  have hmem : x ∈ mykkeltveitSet σ w ↔
      (0 < embeddingIm x ∧ embeddingIm (rotateRight x) ≤ 0) ∨
        ((∀ y ∈ tupleRotationOrbit x, embeddingIm y = 0) ∧
          ∀ y ∈ tupleRotationOrbit x, toLex x ≤ toLex y) := Iff.rfl
  rw [hmem, hre, him, himR]
  constructor
  · rintro (⟨hpos, hle⟩ | ⟨hall, -⟩)
    · rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hlt, hpos⟩
      · refine Or.inl ⟨heq, ?_⟩
        rw [heq] at hI
        by_contra hge
        push Not at hge
        nlinarith [mul_nonneg hs.le hge]
    · exact absurd hall hnz
  · rintro (⟨heq, hlt⟩ | ⟨hlt, hpos⟩)
    · refine Or.inl ⟨?_, heq.le⟩
      rw [hI, heq]
      nlinarith [mul_pos hs (neg_pos.2 hlt)]
    · exact Or.inl ⟨hpos, hlt.le⟩

/-- **Mykkeltveit's decycling set is a Mykkeltveit set.** For `w ≥ 3` and every alphabet size
`σ`, the set `mykkeltveitSet σ w` of Pellow et al. is a Mykkeltveit set (`IsMykkeltveitSet`).

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Definition 4, https://doi.org/10.1089/cmb.2020.0432; D. Pellow, L. Pu,
B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, "Efficient minimizer orders for large
values of k using minimum decycling sets", *Genome Research* 33 (2023) 1154–1161, Methods,
Minimum decycling sets, https://doi.org/10.1101/gr.277644.123; after J. Mykkeltveit, "A proof of
Golomb's conjecture for the de Bruijn graph", *Journal of Combinatorial Theory, Series B* 13
(1972) 40–45. -/
public theorem isMykkeltveitSet_mykkeltveitSet {σ w : ℕ} [NeZero w] (hw : 3 ≤ w) :
    IsMykkeltveitSet (mykkeltveitSet σ w) :=
  ⟨fun x _ => existsUnique_mem_orbit_mykkeltveitSet x, fun _ hx => mem_mykkeltveitSet_iff hw hx⟩

private theorem mykkeltveitPosition_eq_zero_iff_of_mem_orbit {σ w : ℕ} (hw : 0 < w)
    {x y : Fin w → Fin σ} (hy : y ∈ tupleRotationOrbit x) :
    mykkeltveitPosition y = 0 ↔ mykkeltveitPosition x = 0 := by
  obtain ⟨m, rfl⟩ := hy
  have key : ∀ m : ℕ, mykkeltveitPosition x =
      unitRoot w ^ m * mykkeltveitPosition (x ∘ ⇑(finRotate w ^ m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, ← unitRoot_mul_mykkeltveitPosition_rotateLeft hw (x ∘ ⇑(finRotate w ^ m)),
        pow_succ, mul_assoc]
      rfl
  rw [key m]
  simp [unitRoot_ne_zero]

/-- **One word per rotation class.** For `w ≥ 3`, every Mykkeltveit set `M` of words
`Fin w → Fin σ` (`IsMykkeltveitSet M`) has exactly one word in each rotation class: every word `x`
has exactly one rotation `y ∈ tupleRotationOrbit x` with `y ∈ M`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 3.3, Definition 4 (one `w`-mer from each conjugacy class), and Section 2.2.3,
Theorem 3 (the size of minimal decycling sets). https://doi.org/10.1089/cmb.2020.0432 -/
public theorem IsMykkeltveitSet.existsUnique_mem_orbit {σ w : ℕ} (hw : 3 ≤ w)
    {M : Set (Fin w → Fin σ)} (hM : IsMykkeltveitSet M) (x : Fin w → Fin σ) :
    ∃! y, y ∈ tupleRotationOrbit x ∧ y ∈ M := by
  have : NeZero w := ⟨by omega⟩
  by_cases h0 : mykkeltveitPosition x = 0
  · exact hM.1 x h0
  have hiff : ∀ y ∈ tupleRotationOrbit x, (y ∈ M ↔ y ∈ mykkeltveitSet σ w) := by
    intro y hy
    have hy0 : mykkeltveitPosition y ≠ 0 :=
      fun h => h0 ((mykkeltveitPosition_eq_zero_iff_of_mem_orbit (by omega) hy).1 h)
    rw [hM.2 y hy0, mem_mykkeltveitSet_iff hw hy0]
  obtain ⟨y, ⟨hy1, hy2⟩, huniq⟩ := existsUnique_mem_orbit_mykkeltveitSet (σ := σ) x
  exact ⟨y, ⟨hy1, (hiff y hy1).2 hy2⟩, fun z ⟨hz1, hz2⟩ => huniq z ⟨hz1, (hiff z hz1).1 hz2⟩⟩

end Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Zuker
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.PSeries

/-!
# Consecutive-window MFE folding in expected `O(N L)` time

Horesh, Wexler, Lebenthal, Ziv-Ukelson and Unger (RNAslider, 2009) compute the minimum free
energy of every window of length `L` of an RNA sequence of length `N` (the *consecutive windows
folding problem*, their Definition 2). They fill only the `L`-wide band of the folding table `W`,
row by row from the bottom, and keep in each row a list of *candidate* split points (the
sparsification of Wexler, Zilberstein and Ziv-Ukelson 2007).

Everything is stated for a table `V` of closed-structure energies (`V i j` the least energy of
a structure on `sᵢ ⋯ sⱼ` closed by the pair `(i, j)`, `⊤` if there is none) with values in a
linearly ordered additive monoid with an absorbing `⊤`, such as `WithTop ℝ`:

* `mfe V i j` is the main recursion
  `W(i, j) = min (V(i, j), min_{i ≤ k < j} W(i, k) + W(k + 1, j))` (Eq. (1)) and `splitMin V i j`
  the best split with a closed left part, `min_{i ≤ k < j} V(i, k) + W(k + 1, j)` (Eq. (2a));
* `IsCandidate V i j` is Definition 3, `V(i, j) < V(i, k) + W(k + 1, j)` for all `i ≤ k < j`, and
  `IsClosedOptimal V i j` says that the optimal folding of `sᵢ ⋯ sⱼ` is closed,
  `V(i, j) < W(i, k) + W(k + 1, j)` for all `i ≤ k < j`;
* `provisional` and `rowScan` compute one row of the band with its candidate list (lines 2–7 of
  the source's pseudo-code), `band` fills the band in decreasing row order and `windowEnergy`
  reads the window energies (lines 8–9);
* `rowCost` and `bandCost` count operations: one comparison per entry plus one evaluation of
  `V(i, k) + W(k + 1, j)` for each index `k` in the current list, and `psi b c L` is
  `ψ(L) = b ∑_{q = 1}^{L} q^{-c}`;
* `splitLabel` is the trace-back label of an entry and `traceback` follows the labels;
* `zukerBlock` is the table of Zuker's recursion (`CSLibExt.Bioinformatics.RNA.Zuker`): single
  unpaired bases of energy `0` and Zuker's closed structures, and `shiftEnergy E i` reads a loop
  energy model from position `i` on.

## Main results

* `mfe_le_add` (the triangle inequality), `exists_eq_add_of_eq_add` (Lemma 1),
  `mfe_eq_min_splitMin` (Eq. (2a)), `add_mfe_le_of_le` (Theorem 1),
  `isCandidate_iff_isClosedOptimal` (a candidate is a segment whose optimal folding is closed)
  and `mfe_eq_min_candidates` (Eq. (3a)).
* `rowScan_spec`, `band_eq_mfe` and `windowEnergy_eq_mfe`: restarting the candidate list at
  each row, giving each entry its provisional value and appending `j` (with `W(i, j) ← V(i, j)`)
  exactly when `V(i, j)` is below it yields `W(i, j)` at every band entry, so the algorithm
  solves the consecutive windows folding problem (Theorem 3, correctness). The list of row `i`
  holds exactly the columns `j` with `V(i, j) < splitMin V i j`: the candidates `j > i`, and `i`
  itself when `V(i, i) < ⊤` (`lt_splitMin_iff`, `lt_splitMin_iff_isCandidate`).
* `rowScan_congr`: a row reads only the band entries of the `L - 1` rows below it.
* `bandCost_eq`, `lintegral_bandCost_le` and `lintegral_bandCost_le_tsum` (Theorem 3, time):
  if the optimal folding of `sᵢ ⋯ sⱼ` is closed with probability at most `b (j - i)^{-c}` for
  all `i < j` (the polymer-folding assumption), the expected operation count is at most
  `N L (2 + ψ(L))`, and at most `N L (2 + b ∑_{q ≥ 1} q^{-c})` when `c > 1`.
* `traceback_spec`: for `i ≤ j`, the trace-back of `(i, j)` tiles `[i, j]` with at most
  `j + 1 - i` closed blocks whose energies add up to `W(i, j)`.
* `windowEnergy_zukerBlock` and `windowEnergy_zukerBlock_eq_inf`: with Zuker's table, every
  window energy is the Zuker minimum free energy of the window, that is, the least free energy
  of a secondary structure on the window, under the energy model read from the window's first
  position (`zukerVW_window` and `zukerExterior_succ_eq_mfe` are the two steps).

## Scope and conventions

Positions are `0`-based: the window that starts at `i` is `[i, i + L - 1]`, and the band holds
the entries `(i, j)` with `i ≤ j < min (i + L, N)`. Every row of the band is computed, also the
last `L - 1` rows, in which no window starts but whose entries the windows read. A column enters
the list only when `V(i, j)` is strictly below its provisional value, as in line 5 of the
pseudo-code. Unpaired bases enter through the table: a single-base block `V(i, i) = 0`, as in
`zukerBlock`, lets Eq. (1) split them off.

The polymer-folding assumption is a hypothesis on the law of a random table `V`, not a theorem;
probabilities of events about `V` are outer measures, so no measurability is assumed. Time is
the operation count of filling `W` from a given table `V`: the cost of computing `V` itself is not
counted. The space bound `O(N + L²)` is represented by `rowScan_congr` (only an `L × L` block of
the band and the `N - L + 1` window energies need to be kept), not by a count of memory cells.
The trace-back stops at closed blocks: the structure inside a closed block comes from the
recursion of `V`, which is not traced here. Interior loops in `zukerBlock` are unbounded, as in
`zukerVW`.

## References

* Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, *RNAslider: a faster engine
  for consecutive windows folding and its application to the analysis of genomic folding
  asymmetry*, BMC Bioinformatics 10 (2009), 76.
* Y. Wexler, C. Zilberstein and M. Ziv-Ukelson, *A study of accessible motifs and RNA folding
  complexity*, J. Comput. Biol. 14 (2007), 856–872.
* I. L. Hofacker, B. Priwitzer and P. F. Stadler, *Prediction of locally stable RNA secondary
  structures for genome-wide surveys*, Bioinformatics 20 (2004), 186–190.
* M. Zuker and P. Stiegler, *Optimal computer folding of large RNA sequences using
  thermodynamics and auxiliary information*, Nucleic Acids Res. 9 (1981), 133–148.
-/


@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.ConsecutiveWindows

section Recursion

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α] (V : ℕ → ℕ → α)

/-- **Main folding recursion** (Eq. (1) of the source): for a table `V` of closed-structure
energies, `V i j` the least energy of a structure on `sᵢ ⋯ sⱼ` in which `i` pairs with `j`
(`⊤` if there is none), `mfe V i j` is
`W(i, j) = min (V(i, j), min_{i ≤ k < j} W(i, k) + W(k + 1, j))`.
Positions are `0`-based; for `j < i` the inner minimum is empty and `mfe V i j = V i j`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "The fast sliding algorithm", Eq. (1). -/
def mfe (i j : ℕ) : α :=
  min (V i j) (Finset.univ.inf fun a : Fin (j - i) => mfe i (i + a) + mfe (i + a + 1) j)
  termination_by j - i
  decreasing_by all_goals omega

/-- **Best split with a closed left part**: `min_{i ≤ k < j} V(i, k) + W(k + 1, j)`, the inner
minimum of Eq. (2a) of the source (`⊤` when `j ≤ i`).

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", Eq. (2a). -/
def splitMin (i j : ℕ) : α :=
  (Finset.Ico i j).inf fun k => V i k + mfe V (k + 1) j

/-- **Candidate** (Definition 3 of the source): column `j` is a candidate in row `i` when
`V(i, j) < V(i, k) + W(k + 1, j)` for every `i ≤ k < j`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", Definition 3. -/
def IsCandidate (i j : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico i j, V i j < V i k + mfe V (k + 1) j

/-- `IsCandidate` is decidable. -/
instance (i j : ℕ) : Decidable (IsCandidate V i j) := by
  unfold IsCandidate; infer_instance

/-- **The optimal folding is closed**: the closed structures on `sᵢ ⋯ sⱼ` beat every split,
`V(i, j) < W(i, k) + W(k + 1, j)` for every `i ≤ k < j`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", the condition after Definition 3. -/
def IsClosedOptimal (i j : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico i j, V i j < mfe V i k + mfe V (k + 1) j

/-- `IsClosedOptimal` is decidable. -/
instance (i j : ℕ) : Decidable (IsClosedOptimal V i j) := by
  unfold IsClosedOptimal; infer_instance

private theorem inf_fin_eq {β : Type*} [LinearOrder β] [OrderTop β] (f : ℕ → β) (i j : ℕ) :
    (Finset.univ.inf fun a : Fin (j - i) => f (i + a)) = (Finset.Ico i j).inf f := by
  apply le_antisymm
  · refine Finset.le_inf fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h := Finset.inf_le (f := fun a : Fin (j - i) => f (i + a))
      (Finset.mem_univ (⟨k - i, by omega⟩ : Fin (j - i)))
    simpa only [show i + (k - i) = k by omega] using h
  · exact Finset.le_inf fun a _ => Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Eq. (1) with the split points written as an interval: `W(i, j)` is the least of `V(i, j)`
and `W(i, k) + W(k + 1, j)` over `k ∈ [i, j)`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "The fast sliding algorithm", Eq. (1). -/
theorem mfe_eq (i j : ℕ) :
    mfe V i j = min (V i j) ((Finset.Ico i j).inf fun k => mfe V i k + mfe V (k + 1) j) := by
  conv_lhs => rw [mfe]
  rw [inf_fin_eq (fun k => mfe V i k + mfe V (k + 1) j)]

/-- `W(i, j) ≤ V(i, j)`: a closed structure is a folding. -/
theorem mfe_le (i j : ℕ) : mfe V i j ≤ V i j := by
  rw [mfe_eq]; exact min_le_left _ _

/-- **Triangle inequality**: `W(i, j) ≤ W(i, k) + W(k + 1, j)` for `i ≤ k < j`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", the triangle inequality before Lemma 1. -/
theorem mfe_le_add {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) :
    mfe V i j ≤ mfe V i k + mfe V (k + 1) j := by
  rw [mfe_eq V i j]
  exact (min_le_right _ _).trans (Finset.inf_le (Finset.mem_Ico.mpr ⟨hik, hkj⟩))

private theorem mfe_cases (i j : ℕ) :
    mfe V i j = V i j ∨ ∃ k ∈ Finset.Ico i j, mfe V i j = mfe V i k + mfe V (k + 1) j := by
  rcases (Finset.Ico i j).eq_empty_or_nonempty with h | h
  · left
    rw [mfe_eq, h, Finset.inf_empty]
    exact min_eq_left le_top
  · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf _ h (fun k => mfe V i k + mfe V (k + 1) j)
    rcases le_total (V i j) ((Finset.Ico i j).inf fun k => mfe V i k + mfe V (k + 1) j)
      with hle | hle
    · left
      rw [mfe_eq]
      exact min_eq_left hle
    · right
      refine ⟨k, hk, ?_⟩
      rw [mfe_eq, min_eq_right hle, hkeq]

private theorem exists_closed_left {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j) :
    ∃ k' ∈ Finset.Icc i k, V i k' + mfe V (k' + 1) j ≤ mfe V i k + mfe V (k + 1) j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases mfe_cases V i k with h | ⟨k₁, hk₁, h⟩
    · exact ⟨k, Finset.mem_Icc.mpr ⟨hik, le_rfl⟩, by rw [h]⟩
    · rw [Finset.mem_Ico] at hk₁
      obtain ⟨k', hk', hle⟩ := ih k₁ hk₁.2 hk₁.1 (by omega)
      rw [Finset.mem_Icc] at hk'
      refine ⟨k', Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩, ?_⟩
      calc V i k' + mfe V (k' + 1) j ≤ mfe V i k₁ + mfe V (k₁ + 1) j := hle
        _ ≤ mfe V i k₁ + (mfe V (k₁ + 1) k + mfe V (k + 1) j) :=
          add_le_add le_rfl (mfe_le_add V (by omega) hkj)
        _ = mfe V i k + mfe V (k + 1) j := by rw [h, add_assoc]

/-- **Lemma 1** of the source: if a split point `k` attains `W(i, j)`, then so does a split
with a closed left part, `W(i, j) = V(i, k') + W(k' + 1, j)` for some `i ≤ k' ≤ k`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", Lemma 1. -/
theorem exists_eq_add_of_eq_add {i k j : ℕ} (hik : i ≤ k) (hkj : k < j)
    (h : mfe V i j = mfe V i k + mfe V (k + 1) j) :
    ∃ k', i ≤ k' ∧ k' ≤ k ∧ mfe V i j = V i k' + mfe V (k' + 1) j := by
  obtain ⟨k', hk', hle⟩ := exists_closed_left V k hik hkj
  rw [Finset.mem_Icc] at hk'
  refine ⟨k', hk'.1, hk'.2, le_antisymm ?_ (hle.trans h.ge)⟩
  exact (mfe_le_add V hk'.1 (by omega)).trans (add_le_add (mfe_le V i k') le_rfl)

/-- **Eq. (2a)** of the source: every optimal split can be taken with a closed left part,
`W(i, j) = min (V(i, j), min_{i ≤ k < j} V(i, k) + W(k + 1, j))`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", Eq. (2a). -/
theorem mfe_eq_min_splitMin (i j : ℕ) : mfe V i j = min (V i j) (splitMin V i j) := by
  apply le_antisymm
  · refine le_min (mfe_le V i j) (Finset.le_inf fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    exact (mfe_le_add V hk.1 hk.2).trans (add_le_add (mfe_le V i k) le_rfl)
  · rcases mfe_cases V i j with h | ⟨k, hk, h⟩
    · rw [h]; exact min_le_left _ _
    · rw [Finset.mem_Ico] at hk
      obtain ⟨k', hk', hle⟩ := exists_closed_left V k hk.1 hk.2
      rw [Finset.mem_Icc] at hk'
      rw [h]
      exact (min_le_right _ _).trans
        ((Finset.inf_le (Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩)).trans hle)

/-- **Theorem 1** of the source (dominated split points stay dominated): if
`V(i, k) + W(k + 1, j) ≤ V(i, j)` for some `k < j`, then
`V(i, k) + W(k + 1, j') ≤ V(i, j) + W(j + 1, j')` for every `j' > j`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", Theorem 1. -/
theorem add_mfe_le_of_le {i k j j' : ℕ} (hkj : k < j) (hjj' : j < j')
    (h : V i k + mfe V (k + 1) j ≤ V i j) :
    V i k + mfe V (k + 1) j' ≤ V i j + mfe V (j + 1) j' :=
  calc V i k + mfe V (k + 1) j' ≤ V i k + (mfe V (k + 1) j + mfe V (j + 1) j') :=
        add_le_add le_rfl (mfe_le_add V (by omega) hjj')
    _ = (V i k + mfe V (k + 1) j) + mfe V (j + 1) j' := (add_assoc _ _ _).symm
    _ ≤ V i j + mfe V (j + 1) j' := add_le_add h le_rfl

/-- A candidate is exactly a segment whose optimal folding is closed: `V(i, j) < V(i, k) +
W(k + 1, j)` for all `k` iff `V(i, j) < W(i, k) + W(k + 1, j)` for all `k` (the source obtains
Definition 3 from the second condition by Lemma 1).

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", the note after Definition 3. -/
theorem isCandidate_iff_isClosedOptimal (i j : ℕ) :
    IsCandidate V i j ↔ IsClosedOptimal V i j := by
  constructor
  · intro h k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨k', hk', hle⟩ := exists_closed_left V k hk.1 hk.2
    rw [Finset.mem_Icc] at hk'
    exact (h k' (Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩)).trans_le hle
  · intro h k hk
    exact (h k hk).trans_le (add_le_add (mfe_le V i k) le_rfl)

/-- Entering the candidate list: `V(i, j)` lies below the best closed-left split iff `j` is a
candidate with `V(i, j) < ⊤`. -/
theorem lt_splitMin_iff (i j : ℕ) :
    V i j < splitMin V i j ↔ IsCandidate V i j ∧ V i j < ⊤ := by
  constructor
  · intro h
    have ht : V i j < ⊤ := h.trans_le le_top
    exact ⟨(Finset.lt_inf_iff ht).mp h, ht⟩
  · rintro ⟨h, ht⟩
    exact (Finset.lt_inf_iff ht).mpr h

/-- For `i < j` the condition `V(i, j) < splitMin` is exactly Definition 3. -/
theorem lt_splitMin_iff_isCandidate {i j : ℕ} (hij : i < j) :
    V i j < splitMin V i j ↔ IsCandidate V i j := by
  rw [lt_splitMin_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  exact (h i (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)).trans_le le_top

/-- The key domination step: a set `S ⊆ [i, j)` that contains every `k` with
`V(i, k) < splitMin V i k` already attains `splitMin V i j`. -/
private theorem inf_le_of_superset {i j : ℕ} (S : Finset ℕ)
    (hS : ∀ k ∈ Finset.Ico i j, V i k < splitMin V i k → k ∈ S) :
    ∀ k ∈ Finset.Ico i j, S.inf (fun k => V i k + mfe V (k + 1) j) ≤ V i k + mfe V (k + 1) j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hlt : V i k < splitMin V i k
    · exact Finset.inf_le (hS k hk hlt)
    · push Not at hlt
      rw [Finset.mem_Ico] at hk
      rcases (Finset.Ico i k).eq_empty_or_nonempty with he | hne
      · have hV : V i k = ⊤ := by
          rw [splitMin, he, Finset.inf_empty] at hlt
          exact top_le_iff.mp hlt
        rw [hV, top_add]
        exact le_top
      · obtain ⟨k', hk', hkeq⟩ :=
          Finset.exists_mem_eq_inf _ hne (fun k' => V i k' + mfe V (k' + 1) k)
        rw [Finset.mem_Ico] at hk'
        have hdom : V i k' + mfe V (k' + 1) k ≤ V i k := by
          rw [splitMin, hkeq] at hlt; exact hlt
        exact (ih k' hk'.2 (Finset.mem_Ico.mpr ⟨hk'.1, by omega⟩)).trans
          (add_mfe_le_of_le V hk'.2 hk.2 hdom)

/-- **Eq. (3a)** of the source: only candidates need be considered as split points,
`W(i, j) = min (V(i, j), min_{k candidate, i ≤ k < j} V(i, k) + W(k + 1, j))`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time", Eq. (3a). -/
theorem mfe_eq_min_candidates (i j : ℕ) :
    mfe V i j = min (V i j)
      (((Finset.Ico i j).filter (IsCandidate V i)).inf fun k => V i k + mfe V (k + 1) j) := by
  rw [mfe_eq_min_splitMin]
  congr 1
  apply le_antisymm
  · exact Finset.inf_mono (Finset.filter_subset _ _)
  · refine Finset.le_inf fun k hk => ?_
    refine inf_le_of_superset V _ (fun k' hk' hlt => ?_) k hk
    exact Finset.mem_filter.mpr ⟨hk', ((lt_splitMin_iff V i k').mp hlt).1⟩

end Recursion

section Algorithm

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α] (V : ℕ → ℕ → α)

/-- **Provisional value** of entry `(i, j)` (line 4 of the source's pseudo-code): the least of
`V(i, k) + T(k + 1, j)` over the indices `k` in the candidate list `cl`, reading the entries
`T(k + 1, j)` of later rows from the table `T` (`⊤` for an empty list).

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem", Algorithm, line 4. -/
def provisional (T : ℕ → ℕ → α) (i j : ℕ) (cl : List ℕ) : α :=
  (cl.map fun k => V i k + T (k + 1) j).foldr min ⊤

/-- **One row of the band** (lines 2–7 of the source's pseudo-code): after the first `c`
columns `j = i, …, i + c - 1` of row `i`, the candidate list (in increasing order) and the
entries of the row. Column `j` gets its provisional value; if `V(i, j)` is smaller, the entry
becomes `V(i, j)` and `j` is appended to the list. Later rows are read from `T`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem", Algorithm, lines 2–7. -/
def rowScan (T : ℕ → ℕ → α) (i : ℕ) : ℕ → List ℕ × (ℕ → α)
  | 0 => ([], fun _ => ⊤)
  | c + 1 =>
    let st := rowScan T i c
    let p := provisional V T i (i + c) st.1
    if V i (i + c) < p then (st.1 ++ [i + c], fun j => if j = i + c then V i (i + c) else st.2 j)
    else (st.1, fun j => if j = i + c then p else st.2 j)

/-- **The `L`-wide band** of a sequence of length `N`, filled in decreasing row order: after
`r` rows, rows `N - 1, …, N - r` hold their entries `(i, j)` with `i ≤ j < i + min L (N - i)`,
each row computed by `rowScan` from the rows below it (other entries are `⊤`).

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem", Algorithm, lines 1–7. -/
def band (N L : ℕ) : ℕ → ℕ → ℕ → α
  | 0 => fun _ _ => ⊤
  | r + 1 => fun i j =>
    if i = N - (r + 1) then (rowScan V (band N L r) (N - (r + 1)) (min L (r + 1))).2 j
    else band N L r i j

/-- **Window energies** (lines 8–9 of the source's pseudo-code): the band entry `(i, i + L - 1)`
of the window starting at `i`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem", Algorithm, lines 8–9. -/
def windowEnergy (N L i : ℕ) : α :=
  band V N L N i (i + L - 1)

private theorem provisional_eq (T : ℕ → ℕ → α) (i j : ℕ) (cl : List ℕ) :
    provisional V T i j cl = cl.toFinset.inf fun k => V i k + T (k + 1) j := by
  induction cl with
  | nil => rfl
  | cons a l ih =>
    rw [provisional, List.map_cons, List.foldr_cons, ← provisional, ih, List.toFinset_cons,
      Finset.inf_insert]

/-- Every index in the candidate list of row `i` lies among the scanned columns. -/
private theorem mem_rowScan_fst (T : ℕ → ℕ → α) (i c k : ℕ) (hk : k ∈ (rowScan V T i c).1) :
    i ≤ k ∧ k < i + c := by
  induction c with
  | zero => simp [rowScan] at hk
  | succ c ih =>
    simp only [rowScan] at hk
    split_ifs at hk with h
    · rcases List.mem_append.mp hk with hk | hk
      · have := ih hk; omega
      · rw [List.mem_singleton] at hk; omega
    · have := ih hk; omega

/-- **Locality** (the space bound of Theorem 3): row `i` reads the table of later rows only at
the entries `(i', j)` with `i < i' ≤ j < i + c`, so two tables that agree there give the same
row. For `c ≤ L` these entries lie in the `L - 1` rows below row `i`, so only an `L × L` block
of the band has to be kept while row `i` is computed.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem", Theorem 3 and its proof. -/
theorem rowScan_congr (T T' : ℕ → ℕ → α) (i c : ℕ)
    (h : ∀ i' j, i < i' → i' ≤ j → j < i + c → T i' j = T' i' j) :
    rowScan V T i c = rowScan V T' i c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have ih' := ih fun i' j h₁ h₂ h₃ => h i' j h₁ h₂ (by omega)
    have hp : provisional V T i (i + c) (rowScan V T i c).1 =
        provisional V T' i (i + c) (rowScan V T' i c).1 := by
      rw [ih', provisional_eq, provisional_eq]
      refine Finset.inf_congr rfl fun k hk => ?_
      have hk' := mem_rowScan_fst V T' i c k (List.mem_toFinset.mp hk)
      rw [h (k + 1) (i + c) (by omega) (by omega) (by omega)]
    simp only [rowScan]
    rw [hp, ih']

/-- **Correctness of one row**: if the table `T` of later rows holds the true values `W(i', j)`
at the entries row `i` reads, then after `c` columns the candidate list is the list of the
columns `j ∈ [i, i + c)` with `V(i, j) < splitMin V i j` (the candidates with `V(i, j) < ⊤`,
`lt_splitMin_iff`), in increasing order, and every scanned entry is `W(i, j)`. -/
theorem rowScan_spec (T : ℕ → ℕ → α) (i c : ℕ)
    (hT : ∀ i' j, i < i' → i' ≤ j → j < i + c → T i' j = mfe V i' j) :
    (rowScan V T i c).1 = (List.range' i c).filter (fun j => decide (V i j < splitMin V i j)) ∧
      ∀ j, i ≤ j → j < i + c → (rowScan V T i c).2 j = mfe V i j := by
  induction c with
  | zero => exact ⟨rfl, fun j h₁ h₂ => by omega⟩
  | succ c ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun i' j h₁ h₂ h₃ => hT i' j h₁ h₂ (by omega)
    have hp : provisional V T i (i + c) (rowScan V T i c).1 = splitMin V i (i + c) := by
      rw [provisional_eq]
      have hset : (rowScan V T i c).1.toFinset =
          (Finset.Ico i (i + c)).filter (fun k => V i k < splitMin V i k) := by
        ext k
        rw [ih₁, List.mem_toFinset, List.mem_filter, List.mem_range'_1, Finset.mem_filter,
          Finset.mem_Ico, decide_eq_true_iff]
      rw [Finset.inf_congr rfl (g := fun k => V i k + mfe V (k + 1) (i + c)) (fun k hk => by
        rw [List.mem_toFinset] at hk
        have hk' := mem_rowScan_fst V T i c k hk
        rw [hT (k + 1) (i + c) (by omega) (by omega) (by omega)])]
      apply le_antisymm
      · refine Finset.le_inf fun k hk => ?_
        refine inf_le_of_superset V _ (fun k' hk' hlt => ?_) k hk
        rw [hset]
        exact Finset.mem_filter.mpr ⟨hk', hlt⟩
      · refine Finset.inf_mono fun k hk => ?_
        rw [hset] at hk
        exact (Finset.mem_filter.mp hk).1
    have hrange : List.range' i (c + 1) = List.range' i c ++ [i + c] := by
      rw [List.range'_concat, Nat.one_mul]
    constructor
    · simp only [rowScan, hp]
      rw [hrange, List.filter_append, ih₁]
      split_ifs with h
      · simp [h]
      · simp [h]
    · intro j h₁ h₂
      simp only [rowScan, hp]
      by_cases hj : j = i + c
      · subst hj
        split_ifs with h
        · dsimp only
          rw [ite_eq_left rfl, mfe_eq_min_splitMin, min_eq_left h.le]
        · dsimp only
          rw [ite_eq_left rfl, mfe_eq_min_splitMin, min_eq_right (not_lt.mp h)]
      · split_ifs <;> (dsimp only; rw [ite_eq_right hj]; exact ih₂ j h₁ (by omega))

/-- The band after `r` rows holds the true values `W(i, j)` on its filled rows. -/
private theorem band_spec (N L r : ℕ) (hr : r ≤ N) (i j : ℕ) (hi : N - r ≤ i) (hij : i ≤ j)
    (hjN : j < N) (hjL : j < i + L) : band V N L r i j = mfe V i j := by
  induction r generalizing i j with
  | zero => omega
  | succ r ih =>
    simp only [band]
    split_ifs with h
    · subst h
      refine (rowScan_spec V _ _ _ fun i' j' h₁ h₂ h₃ => ?_).2 j hij (by omega)
      exact ih (by omega) i' j' (by omega) h₂ (by omega) (by omega)
    · exact ih (by omega) i j (by omega) hij hjN hjL

/-- **Correctness of the band** (Theorem 3 of the source, correctness part): filling the
`L`-wide band in decreasing row order with candidate lists restarted at each row gives
`W(i, j)` at every entry `i ≤ j < min (i + L, N)`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem", Theorem 3. -/
theorem band_eq_mfe (N L i j : ℕ) (hij : i ≤ j) (hjN : j < N) (hjL : j < i + L) :
    band V N L N i j = mfe V i j :=
  band_spec V N L N le_rfl i j (by omega) hij hjN hjL

/-- **The algorithm solves the consecutive windows folding problem** (Definition 2 and
Theorem 3 of the source): for windows of length `L ≥ 1` of a sequence of length `N`, the
window energy at every start `i` with `i + L ≤ N` is `W(i, i + L - 1)`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, Definition 2 and Theorem 3. -/
theorem windowEnergy_eq_mfe (N L i : ℕ) (hL : 0 < L) (hiN : i + L ≤ N) :
    windowEnergy V N L i = mfe V i (i + L - 1) :=
  band_eq_mfe V N L i (i + L - 1) (by omega) (by omega) (by omega)

private theorem inf_filter_eq_splitMin (i j : ℕ) :
    ((Finset.Ico i j).filter fun k => V i k < splitMin V i k).inf
      (fun k => V i k + mfe V (k + 1) j) = splitMin V i j := by
  apply le_antisymm
  · refine Finset.le_inf fun k hk => ?_
    exact inf_le_of_superset V _ (fun k' hk' hlt => Finset.mem_filter.mpr ⟨hk', hlt⟩) k hk
  · exact Finset.inf_mono (Finset.filter_subset _ _)

end Algorithm

section Cost

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α] (V : ℕ → ℕ → α)

/-- **Operation count of a row**: column `j` costs one evaluation of `V(i, k) + T(k + 1, j)` for
each index `k` in the current candidate list, plus one comparison (and possibly one append).
`rowCost V T i c` adds this over the first `c` columns of row `i`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, proof of Theorem 3. -/
def rowCost (T : ℕ → ℕ → α) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => rowCost T i c + ((rowScan V T i c).1.length + 1)

/-- **Operation count of the band**: the row costs of the rows `N - 1, …, N - r`, each row
scanned against the band of the rows below it, as in `band`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, proof of Theorem 3. -/
def bandCost (N L : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => bandCost N L r + rowCost V (band V N L r) (N - (r + 1)) (min L (r + 1))

/-- **The expected-list-length function** `ψ(L) = b ∑_{q = 1}^{L} q^{-c}` of the source.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time" (the function ψ). -/
noncomputable def psi (b c : ℝ) (L : ℕ) : ℝ :=
  b * ∑ q ∈ Finset.Icc 1 L, (q : ℝ) ^ (-c)

private theorem length_filter_range' (p : ℕ → Prop) [DecidablePred p] (i c : ℕ) :
    ((List.range' i c).filter fun j => decide (p j)).length =
      ((Finset.Ico i (i + c)).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  congr 1
  ext k
  rw [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Finset.mem_filter, Finset.mem_Ico,
    decide_eq_true_iff]

private theorem rowCost_eq (T : ℕ → ℕ → α) (i c : ℕ)
    (hT : ∀ i' j, i < i' → i' ≤ j → j < i + c → T i' j = mfe V i' j) :
    rowCost V T i c = ∑ a ∈ Finset.range c,
      (((Finset.Ico i (i + a)).filter fun k => V i k < splitMin V i k).card + 1) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [rowCost, ih fun i' j h₁ h₂ h₃ => hT i' j h₁ h₂ (by omega), Finset.sum_range_succ,
      (rowScan_spec V T i c fun i' j h₁ h₂ h₃ => hT i' j h₁ h₂ (by omega)).1,
      length_filter_range']

/-- **Operation count of the algorithm**: the band costs one comparison per entry plus one
evaluation per candidate already in the row's list, that is
`∑_{i < N} ∑_{a < min L (N - i)} (1 + #{k ∈ [i, i + a) | V(i, k) < splitMin V i k})`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, proof of Theorem 3. -/
theorem bandCost_eq (N L : ℕ) :
    bandCost V N L N = ∑ i ∈ Finset.range N, ∑ a ∈ Finset.range (min L (N - i)),
      (((Finset.Ico i (i + a)).filter fun k => V i k < splitMin V i k).card + 1) := by
  have key : ∀ r ≤ N, bandCost V N L r = ∑ r' ∈ Finset.range r,
      ∑ a ∈ Finset.range (min L (N - (N - 1 - r'))),
        (((Finset.Ico (N - 1 - r') (N - 1 - r' + a)).filter
          fun k => V (N - 1 - r') k < splitMin V (N - 1 - r') k).card + 1) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [bandCost, ih (by omega), Finset.sum_range_succ,
        rowCost_eq V _ _ _ fun i' j h₁ h₂ h₃ =>
          band_spec V N L r (by omega) i' j (by omega) h₂ (by omega) (by omega)]
      rw [show N - (r + 1) = N - 1 - r by omega, show min L (r + 1) = min L (N - (N - 1 - r)) by
        congr 1; omega]
  rw [key N le_rfl]
  exact Finset.sum_range_reflect (fun i => ∑ a ∈ Finset.range (min L (N - i)),
    (((Finset.Ico i (i + a)).filter fun k => V i k < splitMin V i k).card + 1)) N

open MeasureTheory in
/-- **Expected running time `O(N L)`** (Theorem 3 of the source, time part), under the
polymer-folding assumption: if `0 ≤ b` and, for a random table `V ω` of closed-structure
energies, the optimal folding of `sᵢ ⋯ sⱼ` is closed (`IsClosedOptimal`) with probability at most
`b (j - i)^{-c}` for all `i < j`, then the expected operation count of the band algorithm on a
sequence of length `N` with windows of length `L` is at most `N L (2 + ψ(L))`. Each entry costs
one comparison, the candidate `k = i` (at most one), and the expected number of candidates
`k ∈ (i, j)`, at most `ψ(L)`. No measurability of `V` is assumed: the probabilities are outer
measures.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time" (polymer-folding model, ψ) and Theorem 3 with its proof. -/
theorem lintegral_bandCost_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → ℕ → ℕ → α) (N L : ℕ) {b c : ℝ} (hb : 0 ≤ b)
    (hpoly : ∀ i j, i < j → μ {ω | IsClosedOptimal (V ω) i j} ≤
      ENNReal.ofReal (b * ((j - i : ℕ) : ℝ) ^ (-c))) :
    ∫⁻ ω, (bandCost (V ω) N L N : ENNReal) ∂μ ≤
      (N * L : ENNReal) * (2 + ENNReal.ofReal (psi b c L)) := by
  classical
  set E : ℕ → ℕ → Set Ω := fun i k => {ω | V ω i k < splitMin (V ω) i k} with hE
  set M : ℕ → ℕ → Set Ω := fun i k => toMeasurable μ (E i k) with hM
  -- pointwise bound by a measurable function
  have hpt : ∀ ω, (bandCost (V ω) N L N : ENNReal) ≤ ∑ i ∈ Finset.range N,
      ∑ a ∈ Finset.range (min L (N - i)),
        (2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω) := by
    intro ω
    rw [bandCost_eq, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hsub : (Finset.Ico i (i + a)).filter (fun k => V ω i k < splitMin (V ω) i k) ⊆
        insert i ((Finset.Ioo i (i + a)).filter (fun k => V ω i k < splitMin (V ω) i k)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo] at hk ⊢
      by_cases hki : k = i
      · exact Or.inl hki
      · exact Or.inr ⟨⟨by omega, hk.1.2⟩, hk.2⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hind : (((Finset.Ioo i (i + a)).filter
        (fun k => V ω i k < splitMin (V ω) i k)).card : ENNReal) ≤
          ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : V ω i k < splitMin (V ω) i k
      · have hmem : ω ∈ M i k := subset_toMeasurable μ (E i k) hk
        simp [hk, Set.indicator_of_mem hmem]
      · simp [hk]
    calc (((Finset.Ico i (i + a)).filter fun k => V ω i k < splitMin (V ω) i k).card + 1 : ℕ)
        ≤ ((((Finset.Ioo i (i + a)).filter
            (fun k => V ω i k < splitMin (V ω) i k)).card + 1 + 1 : ℕ) : ENNReal) := by
          exact_mod_cast Nat.add_le_add_right hcard 1
      _ = 2 + (((Finset.Ioo i (i + a)).filter
            (fun k => V ω i k < splitMin (V ω) i k)).card : ENNReal) := by
          push_cast; ring
      _ ≤ 2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω := add_le_add le_rfl hind
  have hmeas : ∀ i k, Measurable ((M i k).indicator (1 : Ω → ENNReal)) := fun i k =>
    measurable_const.indicator (measurableSet_toMeasurable μ (E i k))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum (Finset.range N) (f := fun i ω => ∑ a ∈ Finset.range (min L (N - i)),
      (2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω)) fun i _ =>
    Finset.measurable_sum _ fun a _ =>
      measurable_const.add (Finset.measurable_sum _ fun k _ => hmeas i k)]
  -- each entry contributes at most `2 + ψ(L)`
  have hentry : ∀ i a, a < L →
      ∫⁻ ω, (2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω) ∂μ ≤
        2 + ENNReal.ofReal (psi b c L) := by
    intro i a ha
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum (Finset.Ioo i (i + a)) (f := fun k ω => (M i k).indicator 1 ω)
        fun k _ => hmeas i k]
    refine add_le_add le_rfl ?_
    calc ∑ k ∈ Finset.Ioo i (i + a), ∫⁻ ω, (M i k).indicator 1 ω ∂μ
        = ∑ k ∈ Finset.Ioo i (i + a), μ (E i k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_indicator_one (measurableSet_toMeasurable μ (E i k)),
            measure_toMeasurable]
      _ ≤ ∑ k ∈ Finset.Ioo i (i + a), ENNReal.ofReal (b * ((k - i : ℕ) : ℝ) ^ (-c)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ioo] at hk
          refine (measure_mono fun ω hω => ?_).trans (hpoly i k hk.1)
          have h := (lt_splitMin_iff_isCandidate (V ω) hk.1).mp hω
          exact (isCandidate_iff_isClosedOptimal (V ω) i k).mp h
      _ = ENNReal.ofReal (∑ k ∈ Finset.Ioo i (i + a), b * ((k - i : ℕ) : ℝ) ^ (-c)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm
      _ ≤ ENNReal.ofReal (psi b c L) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [psi, Finset.mul_sum]
          have hinj : Set.InjOn (fun k => k - i) (Finset.Ioo i (i + a) : Set ℕ) := by
            intro x hx y hy hxy
            simp only [Finset.coe_Ioo, Set.mem_Ioo] at hx hy
            simp only at hxy
            omega
          rw [← Finset.sum_image (f := fun q : ℕ => b * (q : ℝ) ^ (-c)) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
            mul_nonneg hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          intro q hq
          rw [Finset.mem_image] at hq
          obtain ⟨k, hk, rfl⟩ := hq
          rw [Finset.mem_Ioo] at hk
          rw [Finset.mem_Icc]
          omega
  calc ∑ i ∈ Finset.range N, ∫⁻ ω, ∑ a ∈ Finset.range (min L (N - i)),
        (2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω) ∂μ
      ≤ ∑ i ∈ Finset.range N, ∑ a ∈ Finset.range L, (2 + ENNReal.ofReal (psi b c L)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_finsetSum (Finset.range (min L (N - i)))
          (f := fun a ω => 2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω) fun a _ =>
            measurable_const.add (Finset.measurable_sum _ fun k _ => hmeas i k)]
        calc ∑ a ∈ Finset.range (min L (N - i)), ∫⁻ ω,
              (2 + ∑ k ∈ Finset.Ioo i (i + a), (M i k).indicator 1 ω) ∂μ
            ≤ ∑ a ∈ Finset.range (min L (N - i)), (2 + ENNReal.ofReal (psi b c L)) :=
              Finset.sum_le_sum fun a ha => hentry i a (by
                rw [Finset.mem_range] at ha; omega)
          _ ≤ ∑ a ∈ Finset.range L, (2 + ENNReal.ofReal (psi b c L)) :=
              Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (min_le_left _ _))
    _ = (N * L : ENNReal) * (2 + ENNReal.ofReal (psi b c L)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- `ψ(L) ≤ b ∑_{q ≥ 1} q^{-c}` for `b ≥ 0` and `c > 1`: the expected candidate count is bounded
uniformly in `L` by the convergent `p`-series (the source's comparison with the Riemann zeta
function).

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected
time". -/
theorem psi_le_tsum {b c : ℝ} (hb : 0 ≤ b) (hc : 1 < c) (L : ℕ) :
    psi b c L ≤ b * ∑' q : ℕ, (q : ℝ) ^ (-c) := by
  refine mul_le_mul_of_nonneg_left ?_ hb
  exact (Real.summable_nat_rpow.mpr (by linarith)).sum_le_tsum _
    fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

open MeasureTheory in
/-- **Expected running time `O(N L)` with a constant independent of `N` and `L`**: if `0 ≤ b`,
`1 < c` and the polymer-folding bound `μ {ω | IsClosedOptimal (V ω) i j} ≤ b (j - i)^{-c}` holds
for all `i < j`, then the expected operation count of the band algorithm is at most
`N L (2 + b ∑_{q ≥ 1} q^{-c})`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, Theorem 3. -/
theorem lintegral_bandCost_le_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → ℕ → ℕ → α) (N L : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hc : 1 < c)
    (hpoly : ∀ i j, i < j → μ {ω | IsClosedOptimal (V ω) i j} ≤
      ENNReal.ofReal (b * ((j - i : ℕ) : ℝ) ^ (-c))) :
    ∫⁻ ω, (bandCost (V ω) N L N : ENNReal) ∂μ ≤
      (N * L : ENNReal) * (2 + ENNReal.ofReal (b * ∑' q : ℕ, (q : ℝ) ^ (-c))) :=
  (lintegral_bandCost_le μ V N L hb hpoly).trans (by gcongr; exact psi_le_tsum hb hc L)

end Cost

section Mirror

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α] (V : ℕ → ℕ → α)

private theorem exists_closed_right {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j) :
    ∃ k' ∈ Finset.Ico k j, mfe V i k' + V (k' + 1) j ≤ mfe V i k + mfe V (k + 1) j := by
  induction h : j - k using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases mfe_cases V (k + 1) j with hc | ⟨k₁, hk₁, hc⟩
    · exact ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hkj⟩, by rw [hc]⟩
    · rw [Finset.mem_Ico] at hk₁
      obtain ⟨k', hk', hle⟩ := ih (j - k₁) (by omega) k₁ (by omega) hk₁.2 rfl
      rw [Finset.mem_Ico] at hk'
      refine ⟨k', Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩, ?_⟩
      calc mfe V i k' + V (k' + 1) j ≤ mfe V i k₁ + mfe V (k₁ + 1) j := hle
        _ ≤ (mfe V i k + mfe V (k + 1) k₁) + mfe V (k₁ + 1) j :=
          add_le_add (mfe_le_add V hik (by omega)) le_rfl
        _ = mfe V i k + mfe V (k + 1) j := by rw [hc, add_assoc]

/-- The mirror image of Eq. (2a): every optimal split can also be taken with a closed right
part, `W(i, j) = min (V(i, j), min_{i ≤ k < j} W(i, k) + V(k + 1, j))`. -/
theorem mfe_eq_min_right (i j : ℕ) :
    mfe V i j = min (V i j) ((Finset.Ico i j).inf fun k => mfe V i k + V (k + 1) j) := by
  apply le_antisymm
  · refine le_min (mfe_le V i j) (Finset.le_inf fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    exact (mfe_le_add V hk.1 hk.2).trans (add_le_add le_rfl (mfe_le V (k + 1) j))
  · rcases mfe_cases V i j with h | ⟨k, hk, h⟩
    · rw [h]; exact min_le_left _ _
    · rw [Finset.mem_Ico] at hk
      obtain ⟨k', hk', hle⟩ := exists_closed_right V k hk.1 hk.2
      rw [Finset.mem_Ico] at hk'
      rw [h]
      exact (min_le_right _ _).trans
        ((Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩)).trans hle)

private theorem inf_Ico_add {β : Type*} [LinearOrder β] [OrderTop β] (f : ℕ → β) (i x y : ℕ) :
    (Finset.Ico (i + x) (i + y)).inf f = (Finset.Ico x y).inf fun k => f (i + k) := by
  apply le_antisymm
  · exact Finset.le_inf fun k hk => Finset.inf_le (by
      rw [Finset.mem_Ico] at hk ⊢; omega)
  · refine Finset.le_inf fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h := Finset.inf_le (f := fun k => f (i + k))
      (Finset.mem_Ico.mpr (⟨by omega, by omega⟩ : x ≤ k - i ∧ k - i < y))
    simpa only [show i + (k - i) = k by omega] using h

/-- `W` only reads `V` on the subintervals of `[x, y]`, and it commutes with a shift of the
positions: tables that agree up to the shift `i` give the same `W` up to the shift. -/
private theorem mfe_shift {β : Type*} [LinearOrderedAddCommMonoidWithTop β] (X Y : ℕ → ℕ → β)
    (i d : ℕ) (h : ∀ x y, x ≤ y → y ≤ d → X x y = Y (i + x) (i + y)) (x y : ℕ) (hxy : x ≤ y)
    (hy : y ≤ d) : mfe X x y = mfe Y (i + x) (i + y) := by
  induction hn : y - x using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    rw [mfe_eq X x y, mfe_eq Y (i + x) (i + y), inf_Ico_add, h x y hxy hy]
    congr 1
    refine Finset.inf_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [ih (k - x) (by omega) x k hk.1 (by omega) rfl,
      ih (y - (k + 1)) (by omega) (k + 1) y hk.2 hy rfl, Nat.add_assoc]

end Mirror

section Zuker

open Cslib.Bioinformatics.RNA.PartitionFunction Cslib.Bioinformatics.RNA.Zuker

variable {B : Type*} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) (s : List B)

/-- **Blocks of the exterior loop** for Zuker's recursion: a single unpaired base `[i, i]` has
energy `0`, and a block `[i, j]` with `i ≠ j` has the energy `V(i, j)` of Zuker's recursion for
structures closed by the pair `(i, j)`, `(zukerVW pair m s E i (j + 1 - i)).1`. -/
noncomputable def zukerBlock (E : LoopEnergy) (i j : ℕ) : WithTop ℝ :=
  if i = j then 0 else (zukerVW pair m s E i (j + 1 - i)).1

/-- The loop energy model read from position `i` on: the energies of `E` at positions shifted
by `i`, for folding the window that starts at `i` as a sequence of its own. -/
def shiftEnergy (E : LoopEnergy) (i : ℕ) : LoopEnergy where
  hairpin a b := E.hairpin (i + a) (i + b)
  interior a b c d := E.interior (i + a) (i + b) (i + c) (i + d)
  multiA := E.multiA
  multiB := E.multiB
  multiC := E.multiC

private theorem shiftEnergy_hairpin (E : LoopEnergy) (i a b : ℕ) :
    (shiftEnergy E i).hairpin a b = E.hairpin (i + a) (i + b) := rfl

private theorem shiftEnergy_interior (E : LoopEnergy) (i a b c d : ℕ) :
    (shiftEnergy E i).interior a b c d = E.interior (i + a) (i + b) (i + c) (i + d) := rfl

private theorem shiftEnergy_multiA (E : LoopEnergy) (i : ℕ) :
    (shiftEnergy E i).multiA = E.multiA := rfl

private theorem shiftEnergy_multiB (E : LoopEnergy) (i : ℕ) :
    (shiftEnergy E i).multiB = E.multiB := rfl

private theorem shiftEnergy_multiC (E : LoopEnergy) (i : ℕ) :
    (shiftEnergy E i).multiC = E.multiC := rfl

private theorem zukerVW_snd_eq (s : List B) (E : LoopEnergy) (i len : ℕ) :
    (zukerVW pair m s E i len).2 =
      if len = 0 then ⊤
      else
        min ((zukerVW pair m s E i len).1 + (E.multiB : WithTop ℝ))
          (min ((zukerVW pair m s E (i + 1) (len - 1)).2 + (E.multiC : WithTop ℝ))
            (min ((zukerVW pair m s E i (len - 1)).2 + (E.multiC : WithTop ℝ))
              (Finset.univ.inf fun a : Fin len =>
                if 1 ≤ a.val then
                  (zukerVW pair m s E i a.val).2 + (zukerVW pair m s E (i + a.val) (len - a.val)).2
                else ⊤))) := by
  conv_lhs => rw [zukerVW]
  conv_rhs => rw [zukerVW]

private theorem zukerVW_one (s : List B) (E : LoopEnergy) (i : ℕ) :
    (zukerVW pair m s E i 1).1 = ⊤ := by
  rw [zukerVW]
  dsimp only
  rw [ite_eq_right fun h => by omega]

/-- **Windows of Zuker's recursion**: Zuker's `V` and `WM` on an interval `[a, a + len)` of the
window `(s.drop i).take L`, with the energies of `E` read from position `i` on, are those of
`s` on `[i + a, i + a + len)`. -/
theorem zukerVW_window (E : LoopEnergy) (i L : ℕ) (len a : ℕ) (ha : a + len ≤ L) :
    zukerVW pair m ((s.drop i).take L) (shiftEnergy E i) a len =
      zukerVW pair m s E (i + a) len := by
  induction len using Nat.strong_induction_on generalizing a with
  | _ len ih =>
    have hcan : ∀ x y, x < L → y < L →
        (CanPair pair ((s.drop i).take L) x y ↔ CanPair pair s (i + x) (i + y)) := by
      intro x y hx hy
      simp only [CanPair, List.getElem?_take, List.getElem?_drop, hx, hy, ↓reduceIte]
    have hV : (zukerVW pair m ((s.drop i).take L) (shiftEnergy E i) a len).1 =
        (zukerVW pair m s E (i + a) len).1 := by
      conv_lhs => rw [zukerVW]
      conv_rhs => rw [zukerVW]
      dsimp only
      by_cases hc : a + m < a + len - 1
      · have hcp : CanPair pair ((s.drop i).take L) a (a + len - 1) ↔
            CanPair pair s (i + a) (i + a + len - 1) := by
          rw [hcan a (a + len - 1) (by omega) (by omega),
            show i + (a + len - 1) = i + a + len - 1 by omega]
        by_cases hp : CanPair pair s (i + a) (i + a + len - 1)
        · rw [ite_eq_left (And.intro hc (hcp.mpr hp)),
            ite_eq_left (And.intro (show i + a + m < i + a + len - 1 by omega) hp)]
          simp only [shiftEnergy_hairpin, shiftEnergy_interior, shiftEnergy_multiA]
          rw [show i + (a + len - 1) = i + a + len - 1 by omega]
          congr 2
          · refine Finset.inf_congr rfl fun x _ => Finset.inf_congr rfl fun y _ => ?_
            split_ifs with hxy
            · have h := ih y.val (by omega) (a + x.val) (by omega)
              rw [show i + (a + x.val) = i + a + x.val by omega] at h
              rw [h, show i + (a + x.val) = i + a + x.val by omega,
                show i + (a + x.val + y.val - 1) = i + a + x.val + y.val - 1 by omega]
            · rfl
          · refine Finset.inf_congr rfl fun x _ => ?_
            split_ifs with hx
            · have h₁ := ih x.val (by omega) (a + 1) (by omega)
              have h₂ := ih (len - x.val - 2) (by omega) (a + x.val + 1) (by omega)
              rw [show i + (a + 1) = i + a + 1 by omega] at h₁
              rw [show i + (a + x.val + 1) = i + a + x.val + 1 by omega] at h₂
              rw [h₁, h₂]
            · rfl
        · rw [ite_eq_right fun h => hp (hcp.mp h.2), ite_eq_right fun h => hp h.2]
      · rw [ite_eq_right fun h => hc h.1, ite_eq_right fun h => by omega]
    refine Prod.ext hV ?_
    conv_lhs => rw [zukerVW_snd_eq]
    conv_rhs => rw [zukerVW_snd_eq]
    rw [hV]
    by_cases hl : len = 0
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
      have h₁ := ih (len - 1) (by omega) (a + 1) (by omega)
      have h₂ := ih (len - 1) (by omega) a (by omega)
      rw [show i + (a + 1) = i + a + 1 by omega] at h₁
      rw [h₁, h₂, shiftEnergy_multiB, shiftEnergy_multiC]
      congr 3
      refine Finset.inf_congr rfl fun x _ => ?_
      split_ifs with hx
      · have h₃ := ih x.val (by omega) a (by omega)
        have h₄ := ih (len - x.val) (by omega) (a + x.val) (by omega)
        rw [show i + (a + x.val) = i + a + x.val by omega] at h₄
        rw [h₃, h₄]
      · rfl

/-- Zuker's exterior recursion on a prefix of length `l + 1` is `W(0, l)` for the block table
`zukerBlock` (the exterior loop splits into unpaired bases and closed structures). -/
theorem zukerExterior_succ_eq_mfe (E : LoopEnergy) (l : ℕ) :
    zukerExterior pair m s E (l + 1) = mfe (zukerBlock pair m s E) 0 l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    have hX : ∀ a b, a < b → zukerBlock pair m s E a b = (zukerVW pair m s E a (b + 1 - a)).1 :=
      fun a b hab => by rw [zukerBlock, ite_eq_right (by omega)]
    have hX0 : ∀ a, zukerBlock pair m s E a a = 0 := fun a => by rw [zukerBlock, ite_eq_left rfl]
    rcases l with _ | l
    · have h0 : zukerExterior pair m s E 0 = 0 := by rw [zukerExterior]
      rw [mfe_eq, hX0, Finset.Ico_self, Finset.inf_empty, min_eq_left le_top, zukerExterior, h0]
      refine min_eq_left (Finset.le_inf fun a _ => ?_)
      have ha : a.val = 0 := by omega
      rw [ha, h0, show 0 + 1 - 0 = 1 from rfl, zukerVW_one, add_top]
      exact le_top
    · rw [zukerExterior, mfe_eq_min_right]
      have hzE : ∀ a, a ≤ l + 1 → 0 < a →
          zukerExterior pair m s E a = mfe (zukerBlock pair m s E) 0 (a - 1) := by
        intro a ha ha0
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        exact ih a' (by omega)
      have hzE0 : zukerExterior pair m s E 0 = 0 := by rw [zukerExterior]
      rw [ih l (by omega)]
      apply le_antisymm
      · refine le_min ?_ (Finset.le_inf fun k hk => ?_)
        · refine (min_le_right _ _).trans ?_
          refine (Finset.inf_le (Finset.mem_univ (0 : Fin (l + 2)))).trans (le_of_eq ?_)
          simp only [Fin.val_zero, hzE0, zero_add]
          rw [hX 0 (l + 1) (by omega)]
        · rw [Finset.mem_Ico] at hk
          by_cases hkl : k = l
          · subst hkl
            rw [hX0, add_zero]
            exact min_le_left _ _
          · refine (min_le_right _ _).trans ?_
            refine (Finset.inf_le (Finset.mem_univ (⟨k + 1, by omega⟩ : Fin (l + 2)))).trans
              (le_of_eq ?_)
            dsimp only
            rw [hzE (k + 1) (by omega) (by omega), hX (k + 1) (l + 1) (by omega),
              show k + 1 - 1 = k by omega, show l + 1 + 1 - (k + 1) = l + 1 + 1 - (k + 1) by rfl]
      · refine le_min ?_ (Finset.le_inf fun a _ => ?_)
        · refine (min_le_right _ _).trans ?_
          refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨Nat.zero_le l, by omega⟩)).trans
            (le_of_eq ?_)
          rw [hX0, add_zero]
        · rcases Nat.eq_zero_or_pos a.val with ha | ha
          · rw [ha, hzE0, zero_add, ← hX 0 (l + 1) (by omega)]
            exact min_le_left _ _
          · by_cases hal : a.val = l + 1
            · rw [hal, show l + 1 + 1 - (l + 1) = 1 by omega, zukerVW_one, add_top]
              exact le_top
            · refine (min_le_right _ _).trans ?_
              refine (Finset.inf_le (Finset.mem_Ico.mpr
                (⟨Nat.zero_le _, by omega⟩ : 0 ≤ a.val - 1 ∧ a.val - 1 < l + 1))).trans
                (le_of_eq ?_)
              rw [hzE a.val (by omega) ha, hX (a.val - 1 + 1) (l + 1) (by omega),
                show a.val - 1 + 1 = a.val by omega]

/-- **The window energies are Zuker minimum free energies**: with the block table
`zukerBlock` (unpaired bases and Zuker's closed structures), the band algorithm returns, for
windows of length `L` with `0 < L` and every window start `i` with `i + L ≤ |s|`, the Zuker
minimum free energy of the window `(s.drop i).take L` under `shiftEnergy E i`, the energies of
`E` read from position `i` on. -/
theorem windowEnergy_zukerBlock (E : LoopEnergy) (L i : ℕ) (hL : 0 < L)
    (hi : i + L ≤ s.length) :
    windowEnergy (zukerBlock pair m s E) s.length L i =
      zukerMFE pair m ((s.drop i).take L) (shiftEnergy E i) := by
  have hlen : ((s.drop i).take L).length = L := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [windowEnergy_eq_mfe _ _ _ _ hL hi, zukerMFE, hlen, zukerExterior_succ_eq_mfe]
  have hshift : ∀ x y, x ≤ y → y ≤ L' →
      zukerBlock pair m ((s.drop i).take (L' + 1)) (shiftEnergy E i) x y =
        zukerBlock pair m s E (i + x) (i + y) := by
    intro x y hxy hy
    rw [zukerBlock, zukerBlock, zukerVW_window pair m s E i (L' + 1) _ x (by omega),
      show i + y + 1 - (i + x) = y + 1 - x by omega]
    by_cases hxy' : x = y
    · rw [ite_eq_left hxy', ite_eq_left (by omega)]
    · rw [ite_eq_right hxy', ite_eq_right (by omega)]
  have h := mfe_shift _ _ i L' hshift 0 L' (Nat.zero_le _) le_rfl
  refine Eq.trans ?_ h.symm
  rw [show i + (L' + 1) - 1 = i + L' by omega]
  rfl

/-- **The algorithm computes the minimum free energy of every window**: for `0 < L` and
`i + L ≤ |s|`, the window energy at `i` is the minimum, over all secondary structures on the
window `(s.drop i).take L` with minimum hairpin `m`, of their loop-model free energy under
`shiftEnergy E i` (Zuker's theorem `zukerMFE_eq_inf` on the window). -/
theorem windowEnergy_zukerBlock_eq_inf (E : LoopEnergy) (L i : ℕ) (hL : 0 < L)
    (hi : i + L ≤ s.length) :
    windowEnergy (zukerBlock pair m s E) s.length L i =
      (structures pair m ((s.drop i).take L)).inf
        fun P => ((freeEnergy (shiftEnergy E i) P : ℝ) : WithTop ℝ) := by
  rw [windowEnergy_zukerBlock pair m s E L i hL hi, zukerMFE_eq_inf]

end Zuker

section Traceback

variable {α : Type*} [LinearOrderedAddCommMonoidWithTop α] [DecidableEq α] (V : ℕ → ℕ → α)

/-- **Trace-back label** of entry `(i, j)`, the information the source stores with each entry:
`none` when `W(i, j) = V(i, j)` (the closed term), and otherwise the first index `k` of the
candidate list of row `i` before column `j` with `W(i, j) = V(i, k) + W(k + 1, j)`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem" (trace-back paragraph after Theorem 3). -/
def splitLabel (i j : ℕ) : Option ℕ :=
  if mfe V i j = V i j then none
  else ((List.range' i (j - i)).filter fun k => decide (V i k < splitMin V i k)).find?
    fun k => decide (V i k + mfe V (k + 1) j = mfe V i j)

/-- **Trace-back of a window** from the labels: `[(i, j)]` for a closed entry, and the closed
block `(i, k)` followed by the trace-back of `(k + 1, j)` for a split at `k`.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem" (trace-back paragraph after Theorem 3). -/
def traceback (i j : ℕ) : List (ℕ × ℕ) :=
  match splitLabel V i j with
  | none => [(i, j)]
  | some k => if hk : i ≤ k ∧ k < j then (i, k) :: traceback (k + 1) j else [(i, j)]
  termination_by j - i
  decreasing_by omega

/-- A list of blocks `(a, b)` tiles `[i, j]` when the blocks are nonempty consecutive intervals
`[i, b₁], [b₁ + 1, b₂], …, [·, j]`. -/
def IsTiling : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => False
  | i, j, [p] => p = (i, j) ∧ i ≤ j
  | i, j, p :: q :: rest => p.1 = i ∧ p.1 ≤ p.2 ∧ IsTiling (p.2 + 1) j (q :: rest)

private theorem splitLabel_some {i j k : ℕ} (h : splitLabel V i j = some k) :
    i ≤ k ∧ k < j ∧ mfe V i j = V i k + mfe V (k + 1) j := by
  unfold splitLabel at h
  split_ifs at h with hc
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  rw [List.mem_filter, List.mem_range'_1] at hmem
  rw [decide_eq_true_iff] at hp
  exact ⟨hmem.1.1, by omega, hp.symm⟩

private theorem splitLabel_none {i j : ℕ} (h : splitLabel V i j = none) : mfe V i j = V i j := by
  unfold splitLabel at h
  split_ifs at h with hc
  · exact hc
  · exfalso
    have hms := mfe_eq_min_splitMin V i j
    have hlt : splitMin V i j < V i j := by
      by_contra hn
      exact hc (hms.trans (min_eq_left (not_lt.mp hn)))
    have hS : ((Finset.Ico i j).filter fun k => V i k < splitMin V i k).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [← inf_filter_eq_splitMin, hne, Finset.inf_empty] at hlt
      exact not_top_lt hlt
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf _ hS (fun k => V i k + mfe V (k + 1) j)
    rw [inf_filter_eq_splitMin] at hkeq
    rw [List.find?_eq_none] at h
    refine h k ?_ ?_
    · rw [Finset.mem_filter, Finset.mem_Ico] at hk
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_iff]
      exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
    · rw [decide_eq_true_iff, hms, min_eq_right hlt.le, hkeq]

/-- **Trace-back in `O(L)` steps** (the trace-back paragraph after Theorem 3 of the source):
for `i ≤ j`, following the labels from `(i, j)` gives consecutive closed blocks that tile
`[i, j]`, whose energies `V` add up to `W(i, j)`, and at most `j + 1 - i` of them, one label read
per block.

Source: Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster
engine for consecutive windows folding and its application to the analysis of genomic folding
asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive
windows folding problem" (trace-back paragraph after Theorem 3). -/
theorem traceback_spec (i j : ℕ) (hij : i ≤ j) :
    IsTiling i j (traceback V i j) ∧
      ((traceback V i j).map fun p => V p.1 p.2).sum = mfe V i j ∧
      (traceback V i j).length ≤ j + 1 - i := by
  induction hn : j - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [traceback]
    split
    · next h =>
      refine ⟨by simp only [IsTiling, true_and]; exact hij, ?_, by simp; omega⟩
      simp [splitLabel_none V h]
    · next k h =>
      obtain ⟨hik, hkj, heq⟩ := splitLabel_some V h
      rw [dite_eq_left (And.intro hik hkj)]
      obtain ⟨ht, hs, hl⟩ := ih (j - (k + 1)) (by omega) (k + 1) (by omega) rfl
      refine ⟨?_, ?_, ?_⟩
      · rcases htb : traceback V (k + 1) j with _ | ⟨q, rest⟩
        · rw [htb] at ht; exact ht.elim
        · simp only [IsTiling, true_and]
          exact ⟨hik, htb ▸ ht⟩
      · rw [List.map_cons, List.sum_cons, hs, heq]
      · rw [List.length_cons]; omega

end Traceback

end Cslib.Bioinformatics.RNA.ConsecutiveWindows

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RandomMinimizerDensity
import CSLibExt.Bioinformatics.Sketching.MinHash
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Context energy of random minimizers

Over a finite alphabet `α` of size `σ`, fix a window size `w ≥ 1`, a `k`-mer length `k` and a
string `s` of length `m + (w + k - 1)`. It has the `m + 1` windows `W_0, …, W_m` of `w + k - 1`
characters and the `m` contexts `c_0, …, c_{m-1}` of `w + k` characters (`context`), the context
`c_i` being made of the two consecutive windows `W_i` and `W_{i+1}`. The minimizer
`minimizerScheme hw ord` selects in each window the start of its leftmost smallest `k`-mer under
an order `ord : (Fin k → α) → ℝ`, and the random minimizer uses the order `randomOrder π` of a
uniformly random permutation `π` of the `k`-mers. Windows, selected positions (`selPos`), charged
contexts (`Charged`), forward schemes (`IsForward`), the minimizer and the random order come from
`Domains.Biology.ComputationalBiology.ModMinimizer`,
`Domains.Biology.ComputationalBiology.ForwardSchemeDensity` and
`Domains.Biology.ComputationalBiology.RandomMinimizerDensity`.

A scheme selects `selectedCount` distinct positions of `s`, `chargedCount` of the contexts of `s`
are charged, and `specificDensity` is the number of selected positions over the length of `s`.
The energy `energy hw c` of a context `c` is the probability that `c` is charged for the random
minimizer, and the initial energy `initialEnergy hw s` is the sum of the energies of the contexts
of `s`. With `u(c) = numDistinctTmers c k` the number of distinct `k`-mers of `c`, the energy is
`2 / u(c)` when the last `k`-mer of `c` occurs only once in `c` (`LastKmerUnique`) and `1 / u(c)`
otherwise. A context is an energy saver (`IsEnergySaver`) when its energy is below the baseline
`2 / (w + 1)` and an energy spender (`IsEnergySpender`) when it is above; `energyDeficit` and
`energySurplus` add up, over the contexts of `s`, how far the energies fall below and rise above
the baseline. The private counting arguments adapt those behind `IsForward.hasDensity` and
`uniformProb_hasRepeatedTmer_le` in `ModMinimizer` and behind `expect_minimizerPos_eq` in
`RandomMinimizerDensity`.

## Main definitions

* `context`, `selectedCount`, `chargedCount`, `specificDensity`: the contexts of a string, the
  number of selected positions and of charged contexts, and the specific density.
* `tmerSet`, `numDistinctTmers`, `LastKmerUnique`: the distinct `t`-mers of a string, their
  number, and the uniqueness of the last `k`-mer of a context.
* `energy`, `initialEnergy`: the energy of a context and the initial energy of a string.
* `IsEnergySaver`, `IsEnergySpender`, `energyDeficit`, `energySurplus`: energy savers and
  spenders, and the energy deficit and surplus of a string.

## Main results

* `selectedCount_eq_chargedCount_add_one`, `selectedCount_minimizerScheme` (Lemma 2 of the
  source): for a forward scheme, in particular a minimizer, the number of selected positions is
  the number of charged contexts plus `1`.
* `expect_minimizerPos_eq_ite`: under a uniformly random order, the leftmost smallest `t`-mer of a
  string starts at `p` with probability `1 / u` when the `t`-mer at `p` does not occur before
  `p`, and `0` otherwise, where `u` is the number of distinct `t`-mers of the string.
* `energy_eq` (Lemma 4 of the source): `E(c) = 2 / u(c)` if the last `k`-mer of `c` occurs only
  once in `c`, and `E(c) = 1 / u(c)` otherwise.
* `expect_selectedCount_minimizerScheme` (Lemma 3 of the source): the expected number of
  positions that the random minimizer selects in `s` is `1 + E_0(s)`.
* `energy_eq_of_not_hasRepeatedTmer`, `expect_selectedCount_of_forall_not_hasRepeatedTmer`,
  `tendsto_expect_specificDensity_of_forall_not_hasRepeatedTmer`: a context with `w + 1`
  distinct `k`-mers has the baseline energy `2 / (w + 1)`; when every context of `s` does, the
  random minimizer selects `1 + 2m / (w + 1)` positions in expectation, and along strings of
  growing length with that property its expected specific density tends to `2 / (w + 1)`.
* `isEnergySaver_iff`, `isEnergySpender_iff`: a context is a saver exactly when its last `k`-mer
  is repeated and it has more than `(w + 1) / 2` distinct `k`-mers, and a spender exactly when
  its last `k`-mer occurs once and it has fewer than `w + 1` distinct `k`-mers, or its last
  `k`-mer is repeated and it has fewer than `(w + 1) / 2` distinct `k`-mers.
* `uniformProb_isEnergySaver_le`, `uniformProb_isEnergySpender_le` (Lemmas 5 and 6 of the
  source): a uniformly random context is a saver with probability at most `w / σ ^ k` and a
  spender with probability at most `w (w + 1) / (2 σ ^ k)`.

## References

* H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
  *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.1 (Definition 1) and Section
  2.2.3 (Definitions 4–6, Lemmas 2–6).
  https://doi.org/10.1093/bioinformatics/btab313
-/

namespace Domains.Biology.ComputationalBiology.MinimizerContextEnergy

open Finset Filter Topology
open scoped BigOperators
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity
open Domains.Biology.ComputationalBiology.RandomMinimizerDensity

variable {α : Type*}

@[expose] public section

/-- **Context of a string at a start.** For a string `s` of length `m + (w + k - 1)` and a start
`i < m`, the context `c_i` is the substring `s[i..i+w+k)` of `w + k` characters, the map
`j ↦ s (i + j)`. Its first window is the window `W_i` of `s` and its second window is `W_{i+1}`
(`firstWindow_context`, `secondWindow_context`), and `s` has the `m` contexts
`c_0, …, c_{m-1}`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 4.
https://doi.org/10.1093/bioinformatics/btab313 -/
def context {w k m : ℕ} (s : Fin (m + (w + k - 1)) → α) (i : ℕ) (hi : i < m) :
    Fin (w + k) → α :=
  fun j => s ⟨i + j, by have := j.2; omega⟩

/-- **Number of selected positions.** For a sampling scheme `f` and a string `s` of length
`m + (w + k - 1)` with windows `W_0, …, W_m`, it is the number `|{i + f W_i : 0 ≤ i ≤ m}|` of
distinct positions of `s` that `f` selects in the windows of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.1, Definition 1 and the
specific density.
https://doi.org/10.1093/bioinformatics/btab313 -/
def selectedCount {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (s : Fin (m + (w + k - 1)) → α) : ℕ :=
  ((range (m + 1)).image (selPos f s)).card

open scoped Classical in
/-- **Number of charged contexts.** For a sampling scheme `f` and a string `s` of length
`m + (w + k - 1)`, it is the number of starts `i < m` whose context `c_i` is charged for `f`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 4.
https://doi.org/10.1093/bioinformatics/btab313 -/
noncomputable def chargedCount {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (s : Fin (m + (w + k - 1)) → α) : ℕ :=
  (univ.filter fun i : Fin m => Charged f (context s i i.2)).card

/-- **Specific density on a string.** For a sampling scheme `f` and a string `s` of length
`|s| = m + (w + k - 1)`, it is the number `selectedCount f s` of distinct selected positions
divided by `|s|`. For the empty string Lean's convention `x / 0 = 0` gives `0`. Unlike
`particularDensity`, which divides the same number by the `m + w` `k`-mers of `s`, it divides by
the length of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.1 ("the number of selected
positions over the length |S|").
https://doi.org/10.1093/bioinformatics/btab313 -/
noncomputable def specificDensity {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (s : Fin (m + (w + k - 1)) → α) : ℝ :=
  (selectedCount f s : ℝ) / ((m + (w + k - 1) : ℕ) : ℝ)

/-- **Distinct `t`-mers of a string.** For a string `s` of length `n` and a length `t`, it is the
set of the `t`-mers `s[x..x+t)` over the starts `x` with `x + t ≤ n`; it is empty when `t > n`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (unique `k`-mers
of a context).
https://doi.org/10.1093/bioinformatics/btab313 -/
def tmerSet [DecidableEq α] {n : ℕ} (s : Fin n → α) (t : ℕ) : Finset (Fin t → α) :=
  univ.image fun x : Fin (n + 1 - t) => tmer s t x (by have := x.2; omega)

/-- **Number of distinct `t`-mers.** For a string `s` of length `n` and a length `t`, it is the
number of distinct `t`-mers of `s`, the cardinality of `tmerSet s t`. For a context `c` of
`w + k` characters, `numDistinctTmers c k` is the number `u(c)` of distinct `k`-mers among the
`w + 1` `k`-mers of `c`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (`u(c)`).
https://doi.org/10.1093/bioinformatics/btab313 -/
def numDistinctTmers [DecidableEq α] {n : ℕ} (s : Fin n → α) (t : ℕ) : ℕ :=
  (tmerSet s t).card

/-- **Last `k`-mer occurring once.** For a context `c` of `w + k` characters, its last `k`-mer
`c[w..w+k)` occurs only once in `c`: no start `x ≤ w` other than `w` has
`c[x..x+k) = c[w..w+k)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 ("the last
`k`-mer in the context is unique").
https://doi.org/10.1093/bioinformatics/btab313 -/
def LastKmerUnique {w k : ℕ} (c : Fin (w + k) → α) : Prop :=
  ∀ x : Fin (w + 1), (x : ℕ) ≠ w → tmer c k x (by have := x.2; omega) ≠ tmer c k w (by omega)

instance [DecidableEq α] {w k : ℕ} (c : Fin (w + k) → α) : Decidable (LastKmerUnique c) :=
  inferInstanceAs (Decidable (∀ x : Fin (w + 1), (x : ℕ) ≠ w →
    tmer c k x (by have := x.2; omega) ≠ tmer c k w (by omega)))

open scoped Classical in
/-- **Energy of a context.** For a finite alphabet `α`, `w ≥ 1` and a context `c` of `w + k`
characters, the energy `E(c)` is the probability that `c` is charged for the random minimizer
`minimizerScheme hw (randomOrder π)`, for a permutation `π` drawn uniformly among the
permutations of the `k`-mers: the average over `π` of the indicator of `c` being charged.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3 (energy of a context, after
Lemma 2).
https://doi.org/10.1093/bioinformatics/btab313 -/
noncomputable def energy [Fintype α] [DecidableEq α] {w k : ℕ} (hw : 0 < w)
    (c : Fin (w + k) → α) : ℝ :=
  𝔼 π : Equiv.Perm (Fin k → α), if Charged (minimizerScheme hw (randomOrder π)) c then 1 else 0

/-- **Initial energy of a string.** For a finite alphabet `α`, `w ≥ 1` and a string `s` of
length `m + (w + k - 1)`, it is `E_0(s) = ∑_{i < m} E(c_i)`, the sum of the energies of the
contexts of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 3.
https://doi.org/10.1093/bioinformatics/btab313 -/
noncomputable def initialEnergy [Fintype α] [DecidableEq α] {w k m : ℕ} (hw : 0 < w)
    (s : Fin (m + (w + k - 1)) → α) : ℝ :=
  ∑ i : Fin m, energy hw (context s i i.2)

/-- **Energy saver.** For a finite alphabet `α`, `w ≥ 1` and a context `c` of `w + k`
characters, `c` is an energy saver when its energy is below the baseline:
`E(c) < 2 / (w + 1)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 5.
https://doi.org/10.1093/bioinformatics/btab313 -/
def IsEnergySaver [Fintype α] [DecidableEq α] {w k : ℕ} (hw : 0 < w) (c : Fin (w + k) → α) :
    Prop :=
  energy hw c < 2 / ((w : ℝ) + 1)

/-- **Energy spender.** For a finite alphabet `α`, `w ≥ 1` and a context `c` of `w + k`
characters, `c` is an energy spender when its energy is above the baseline:
`E(c) > 2 / (w + 1)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 6.
https://doi.org/10.1093/bioinformatics/btab313 -/
def IsEnergySpender [Fintype α] [DecidableEq α] {w k : ℕ} (hw : 0 < w) (c : Fin (w + k) → α) :
    Prop :=
  2 / ((w : ℝ) + 1) < energy hw c

/-- **Energy deficit of a string.** For a finite alphabet `α`, `w ≥ 1` and a string `s` of
length `m + (w + k - 1)`, it is `D(s) = ∑_{i < m} max(0, 2 / (w + 1) - E(c_i))` over the
contexts `c_i` of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 5.
https://doi.org/10.1093/bioinformatics/btab313 -/
noncomputable def energyDeficit [Fintype α] [DecidableEq α] {w k m : ℕ} (hw : 0 < w)
    (s : Fin (m + (w + k - 1)) → α) : ℝ :=
  ∑ i : Fin m, max 0 (2 / ((w : ℝ) + 1) - energy hw (context s i i.2))

/-- **Energy surplus of a string.** For a finite alphabet `α`, `w ≥ 1` and a string `s` of
length `m + (w + k - 1)`, it is `X(s) = ∑_{i < m} max(0, E(c_i) - 2 / (w + 1))` over the
contexts `c_i` of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 6.
https://doi.org/10.1093/bioinformatics/btab313 -/
noncomputable def energySurplus [Fintype α] [DecidableEq α] {w k m : ℕ} (hw : 0 < w)
    (s : Fin (m + (w + k - 1)) → α) : ℝ :=
  ∑ i : Fin m, max 0 (energy hw (context s i i.2) - 2 / ((w : ℝ) + 1))

end

/-! ### Contexts and windows -/

/-- **Contexts start at windows.** For a string `s` of length `m + (w + k - 1)` and `i < m`, the
first window of the context `c_i` is the window `W_i` of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 4 (a context is
two consecutive windows).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem firstWindow_context {w k m : ℕ} (s : Fin (m + (w + k - 1)) → α) (i : ℕ)
    (hi : i < m) : firstWindow (context s i hi) = window (w := w) (k := k) s i hi.le := rfl

/-- **Contexts end at the next window.** For a string `s` of length `m + (w + k - 1)` and
`i < m`, the second window of the context `c_i` is the window `W_{i+1}` of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 4 (a context is
two consecutive windows).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem secondWindow_context {w k m : ℕ} (s : Fin (m + (w + k - 1)) → α) (i : ℕ)
    (hi : i < m) : secondWindow (context s i hi) = window (w := w) (k := k) s (i + 1) hi := by
  funext j
  simp only [secondWindow, context, window]
  congr 1
  ext
  simp only
  omega

/-! ### Counting selected positions by charged contexts -/

private theorem card_image_range' (a : ℕ → ℕ) (m : ℕ) (ha : ∀ i < m, a i ≤ a (i + 1)) :
    ((range (m + 1)).image a).card = 1 + ((range m).filter (fun i => a i ≠ a (i + 1))).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun i hi => ha i (by omega))
    have hmono : ∀ j ≤ m, a j ≤ a m := by
      intro j hj
      have key : ∀ d, j + d ≤ m → a j ≤ a (j + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd => intro hd; exact (ihd (by omega)).trans (ha _ (by omega))
      simpa [Nat.add_sub_cancel' hj] using key (m - j) (by omega)
    have hmem : a (m + 1) ∈ (range (m + 1)).image a ↔ a m = a (m + 1) := by
      constructor
      · intro hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
        have := hmono j (by simp at hj; omega)
        have := ha m (by omega)
        omega
      · intro hx
        exact Finset.mem_image.mpr ⟨m, by simp, hx⟩
    have hf : (range (m + 1)).filter (fun i => a i ≠ a (i + 1)) =
        if a m ≠ a (m + 1) then insert m ((range m).filter (fun i => a i ≠ a (i + 1)))
        else (range m).filter (fun i => a i ≠ a (i + 1)) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    rw [Finset.range_add_one (n := m + 1), Finset.image_insert, hf]
    by_cases hm : a m = a (m + 1)
    · rw [Finset.card_insert_of_mem (hmem.mpr hm), ih']
      simp [hm]
    · rw [Finset.card_insert_of_notMem (fun hx => hm (hmem.mp hx)), ih']
      simp only [ne_eq, hm, not_false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      ring

/-- **Selected positions are counted by charged contexts.** For a forward sampling scheme `f`
and a string `s` of length `m + (w + k - 1)`, the number of distinct positions that `f` selects
in the windows of `s` is the number of charged contexts of `s` plus `1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 2.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem selectedCount_eq_chargedCount_add_one {w k m : ℕ}
    {f : (Fin (w + k - 1) → α) → Fin w} (hf : IsForward f) (s : Fin (m + (w + k - 1)) → α) :
    selectedCount f s = chargedCount f s + 1 := by
  classical
  have hsel : ∀ i (hi : i ≤ m), selPos f s i = i + f (window s i hi) := by
    intro i hi
    simp [selPos, hi]
  have hstep : ∀ i (hi : i < m),
      (selPos f s i ≠ selPos f s (i + 1) ↔ Charged f (context s i hi)) := by
    intro i hi
    rw [hsel i hi.le, hsel (i + 1) hi, ← firstWindow_context s i hi,
      ← secondWindow_context s i hi, Charged]
    omega
  have hmono : ∀ i < m, selPos f s i ≤ selPos f s (i + 1) := by
    intro i hi
    have := hf (context s i hi)
    rw [hsel i hi.le, hsel (i + 1) hi, ← firstWindow_context s i hi,
      ← secondWindow_context s i hi]
    omega
  rw [selectedCount, card_image_range' _ m hmono, add_comm, chargedCount, Finset.card_filter,
    Finset.card_filter, Finset.sum_range]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => if_congr (hstep i i.2) rfl rfl)

/-- **Selected positions of a minimizer.** For `w ≥ 1`, an order `ord` on `k`-mers and a string
`s` of length `m + (w + k - 1)`, the minimizer `minimizerScheme hw ord` selects in the windows of
`s` as many distinct positions as `s` has charged contexts plus `1`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 2.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem selectedCount_minimizerScheme {w k m : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ)
    (s : Fin (m + (w + k - 1)) → α) :
    selectedCount (minimizerScheme hw ord) s = chargedCount (minimizerScheme hw ord) s + 1 :=
  selectedCount_eq_chargedCount_add_one (isForward_minimizerScheme hw ord) s

/-! ### Distinct `t`-mers -/

/-- **At most one distinct `t`-mer per start.** A string `s` of length `n` has at most
`n + 1 - t` distinct `t`-mers.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (`u(c)`, the number
of unique `k`-mers of `c`).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem numDistinctTmers_le [DecidableEq α] {n : ℕ} (s : Fin n → α) (t : ℕ) :
    numDistinctTmers s t ≤ n + 1 - t := by
  unfold numDistinctTmers tmerSet
  exact (card_image_le).trans (by simp)

/-- **A string has a `t`-mer.** A string `s` of length `n ≥ t` has at least one distinct
`t`-mer.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (`u(c)`, the number
of unique `k`-mers of `c`).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem numDistinctTmers_pos [DecidableEq α] {n t : ℕ} (s : Fin n → α) (htn : t ≤ n) :
    0 < numDistinctTmers s t := by
  unfold numDistinctTmers tmerSet
  exact card_pos.2 (Finset.image_nonempty.2 ⟨⟨0, by omega⟩, mem_univ _⟩)

/-- **All `t`-mers distinct.** A string `s` of length `n` has `n + 1 - t` distinct `t`-mers, one
for each start, exactly when it has no repeated `t`-mer.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 ("if all `k`-mers
in a context are unique").
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem numDistinctTmers_eq_iff_not_hasRepeatedTmer [DecidableEq α] {n : ℕ}
    (s : Fin n → α) (t : ℕ) :
    numDistinctTmers s t = n + 1 - t ↔ ¬ HasRepeatedTmer s t := by
  unfold numDistinctTmers tmerSet
  have hcard : (univ : Finset (Fin (n + 1 - t))).card = n + 1 - t := by simp
  constructor
  · rintro h ⟨x, y, hx, hy, hne, heq⟩
    have hinj := Finset.card_image_iff.1 (h.trans hcard.symm)
    have := @hinj ⟨x, by omega⟩ (by simp) ⟨y, by omega⟩ (by simp) heq
    exact hne (by simpa using this)
  · intro hs
    refine (Finset.card_image_iff.2 fun x _ y _ hxy => ?_).trans hcard
    by_contra hne
    exact hs ⟨x, y, _, _, fun h => hne (Fin.ext h), hxy⟩

/-! ### Uniformly random orders and the energy of a context -/

private theorem randomOrder_injective'' [Fintype α] [DecidableEq α] {t : ℕ}
    (π : Equiv.Perm (Fin t → α)) : Function.Injective (randomOrder π) := by
  intro x y h
  simp only [randomOrder, Nat.cast_inj] at h
  exact π.injective ((Fintype.equivFin _).injective (Fin.ext h))

private theorem minimizerPos_ne_of_tmer_eq {n t : ℕ} (ord : (Fin t → α) → ℝ) (s : Fin n → α)
    {p : ℕ} (hp : p + t ≤ n) (z : Fin p)
    (hz : tmer s t z (by have := z.2; omega) = tmer s t p hp) : minimizerPos ord s ≠ p := by
  intro h
  obtain ⟨h', -, hlt⟩ := minimizerPos_spec ord s (by omega)
  have key := hlt z (by have := z.2; omega) (by have := z.2; omega)
  have e : tmer s t (minimizerPos ord s) h' = tmer s t p hp := by
    subst h
    rfl
  rw [e, ← hz] at key
  exact lt_irrefl _ key

private theorem minimizerPos_randomOrder_eq_iff' [Fintype α] [DecidableEq α] {n t : ℕ}
    (π : Equiv.Perm (Fin t → α)) (s : Fin n → α) {p : ℕ} (hp : p + t ≤ n)
    (hfirst : ∀ z : Fin p, tmer s t z (by have := z.2; omega) ≠ tmer s t p hp) :
    minimizerPos (randomOrder π) s = p ↔
      ∀ z (hz : z + t ≤ n), randomOrder π (tmer s t p hp) ≤ randomOrder π (tmer s t z hz) := by
  constructor
  · rintro rfl
    obtain ⟨h, hle, -⟩ := minimizerPos_spec (randomOrder π) s (by omega)
    exact hle
  · intro hle
    refine minimizerPos_eq _ s p hp hle (fun z hz hzp => lt_of_le_of_ne (hle z hz) ?_)
    intro heq
    exact hfirst ⟨z, hzp⟩ (randomOrder_injective'' π heq).symm

private theorem card_filter_minimizerPos_eq' [Fintype α] [DecidableEq α] {n t : ℕ}
    (s : Fin n → α) {p : ℕ} (hp : p + t ≤ n)
    (hfirst : ∀ z : Fin p, tmer s t z (by have := z.2; omega) ≠ tmer s t p hp) :
    (univ.filter fun π : Equiv.Perm (Fin t → α) => minimizerPos (randomOrder π) s = p).card *
      numDistinctTmers s t = Fintype.card (Equiv.Perm (Fin t → α)) := by
  classical
  let _ : LinearOrder (Fin t → α) :=
    LinearOrder.lift' (Fintype.equivFin (Fin t → α)) (Fintype.equivFin _).injective
  let _ : DecidableEq (Fin t → α) := LinearOrder.toDecidableEq
  have hle_iff : ∀ (π : Equiv.Perm (Fin t → α)) (x y : Fin t → α),
      π x ≤ π y ↔ randomOrder π x ≤ randomOrder π y := by
    intro π x y
    simp only [randomOrder, Nat.cast_le]
    exact Iff.rfl
  let x : Fin (n + 1 - t) → (Fin t → α) := fun z => tmer s t z (by have := z.2; omega)
  set X : Finset (Fin t → α) := univ.image x with hX
  have hXcard : X.card = numDistinctTmers s t := by
    simp only [hX, numDistinctTmers, tmerSet, x]
    convert rfl
  have hpX : tmer s t p hp ∈ X := mem_image.2 ⟨⟨p, by omega⟩, mem_univ _, rfl⟩
  have key := Cslib.Bioinformatics.Sketching.MinHash.card_minHash_collision
    {tmer s t p hp} X ⟨_, mem_union_left _ (mem_singleton_self _)⟩
  rw [union_eq_right.2 (singleton_subset_iff.2 hpX), inter_eq_left.2 (singleton_subset_iff.2 hpX),
    card_singleton, one_mul, hXcard] at key
  convert key using 3
  ext π
  simp only [mem_filter, mem_univ, true_and, Cslib.Bioinformatics.Sketching.MinHash.minHash,
    image_singleton, min_singleton]
  rw [minimizerPos_randomOrder_eq_iff' π s hp hfirst]
  constructor
  · intro hle
    refine le_antisymm (Finset.le_min fun b hb => ?_) (Finset.min_le (mem_image_of_mem π hpX))
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    obtain ⟨z, -, rfl⟩ := mem_image.1 hy
    exact WithTop.coe_le_coe.2 ((hle_iff π _ _).2 (hle z _))
  · intro h z hz
    have hmem : π (tmer s t z hz) ∈ X.image π :=
      mem_image_of_mem π (mem_image.2 ⟨⟨z, by omega⟩, mem_univ _, rfl⟩)
    have := Finset.min_le hmem
    rw [← h] at this
    exact (hle_iff π _ _).1 (WithTop.coe_le_coe.1 this)

/-- **Probability that a start holds the leftmost smallest `t`-mer.** For a finite alphabet `α`,
a string `s` of length `n` and a start `p` with `p + t ≤ n`, let `u` be the number of distinct
`t`-mers of `s`. Under the order `randomOrder π` of a uniformly random permutation `π` of the
`t`-mers, the leftmost smallest `t`-mer of `s` starts at `p` with probability `1 / u` when the
`t`-mer `s[p..p+t)` occurs at no start `z < p`, and with probability `0` otherwise.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (each of the `u(c)`
distinct `k`-mers is the smallest one with the same probability).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem expect_minimizerPos_eq_ite [Fintype α] [DecidableEq α] {n t : ℕ}
    (s : Fin n → α) {p : ℕ} (hp : p + t ≤ n) :
    𝔼 π : Equiv.Perm (Fin t → α), (if minimizerPos (randomOrder π) s = p then (1 : ℝ) else 0) =
      (if ∀ z : Fin p, tmer s t z (by have := z.2; omega) ≠ tmer s t p hp then 1 else 0) /
        (numDistinctTmers s t : ℝ) := by
  by_cases hfirst : ∀ z : Fin p, tmer s t z (by have := z.2; omega) ≠ tmer s t p hp
  · rw [ite_eq_left hfirst, Finset.expect_eq_sum_div_card, Finset.sum_boole, card_univ]
    have h := card_filter_minimizerPos_eq' s hp hfirst
    have hN : (0 : ℝ) < (numDistinctTmers s t : ℝ) := by
      exact_mod_cast numDistinctTmers_pos s (by omega)
    have hP : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin t → α)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [← h, Nat.cast_mul] at hP ⊢
    have hF : (0 : ℝ) < ((univ.filter fun π : Equiv.Perm (Fin t → α) =>
        minimizerPos (randomOrder π) s = p).card : ℝ) := by
      by_contra hF
      have : ((univ.filter fun π : Equiv.Perm (Fin t → α) =>
          minimizerPos (randomOrder π) s = p).card : ℝ) = 0 := by
        have := Nat.cast_nonneg (α := ℝ) (univ.filter fun π : Equiv.Perm (Fin t → α) =>
          minimizerPos (randomOrder π) s = p).card
        linarith [not_lt.1 hF]
      rw [this, zero_mul] at hP
      exact lt_irrefl _ hP
    field_simp
  · rw [ite_eq_right hfirst, zero_div]
    push Not at hfirst
    obtain ⟨z, hz⟩ := hfirst
    have hne : ∀ π : Equiv.Perm (Fin t → α), minimizerPos (randomOrder π) s ≠ p :=
      fun π => minimizerPos_ne_of_tmer_eq _ s hp z hz
    simp [hne]

private theorem lastKmerUnique_iff {w k : ℕ} (c : Fin (w + k) → α) :
    LastKmerUnique c ↔
      ∀ z : Fin w, tmer c k z (by have := z.2; omega) ≠ tmer c k w (by omega) := by
  constructor
  · intro h z
    exact h ⟨z, by omega⟩ (by have := z.2; simp; omega)
  · intro h x hx
    exact h ⟨x, by have := x.2; omega⟩

open scoped Classical in
/-- **Energy of a context from its distinct `k`-mers.** For a finite alphabet `α`, `w ≥ 1` and a
context `c` of `w + k` characters with `u(c)` distinct `k`-mers, the energy of `c` is
`E(c) = 2 / u(c)` when the last `k`-mer of `c` occurs only once in `c`, and `E(c) = 1 / u(c)`
otherwise.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem energy_eq [Fintype α] [DecidableEq α] {w k : ℕ} (hw : 0 < w)
    (c : Fin (w + k) → α) :
    energy hw c = (if LastKmerUnique c then 2 else 1) / (numDistinctTmers c k : ℝ) := by
  have hsplit : ∀ π : Equiv.Perm (Fin k → α),
      (if Charged (minimizerScheme hw (randomOrder π)) c then (1 : ℝ) else 0) =
        (if minimizerPos (randomOrder π) c = 0 then 1 else 0) +
          (if minimizerPos (randomOrder π) c = w then 1 else 0) := by
    intro π
    by_cases h0 : minimizerPos (randomOrder π) c = 0
    · have hne : minimizerPos (randomOrder π) c ≠ w := by omega
      have hch : Charged (minimizerScheme hw (randomOrder π)) c :=
        (charged_minimizerScheme_iff_minimizerPos hw _ c).2 (Or.inl h0)
      simp [hch, h0, hw.ne]
    · by_cases hw' : minimizerPos (randomOrder π) c = w
      · have hch : Charged (minimizerScheme hw (randomOrder π)) c :=
          (charged_minimizerScheme_iff_minimizerPos hw _ c).2 (Or.inr hw')
        simp [hch, hw', hw.ne']
      · have hch : ¬ Charged (minimizerScheme hw (randomOrder π)) c := fun h =>
          ((charged_minimizerScheme_iff_minimizerPos hw _ c).1 h).elim h0 hw'
        simp [hch, h0, hw']
  rw [energy]
  simp only [hsplit, Finset.expect_add_distrib]
  rw [expect_minimizerPos_eq_ite c (p := 0) (by omega),
    expect_minimizerPos_eq_ite c (p := w) (by omega),
    ite_eq_left (fun z : Fin 0 => z.elim0)]
  by_cases hu : LastKmerUnique c
  · rw [ite_eq_left ((lastKmerUnique_iff c).1 hu), ite_eq_left hu]
    ring
  · rw [ite_eq_right (fun h => hu ((lastKmerUnique_iff c).2 h)), ite_eq_right hu]
    ring

/-! ### Expected number of selected positions -/

/-- **Expected number of selected positions of the random minimizer.** For a finite alphabet
`α`, `w ≥ 1` and a string `s` of length `m + (w + k - 1)`, the expected number of distinct
positions that the random minimizer `minimizerScheme hw (randomOrder π)`, for a uniformly random
permutation `π` of the `k`-mers, selects in the windows of `s` is `1 + E_0(s)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 3.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem expect_selectedCount_minimizerScheme [Fintype α] [DecidableEq α] {w k m : ℕ}
    (hw : 0 < w) (s : Fin (m + (w + k - 1)) → α) :
    𝔼 π : Equiv.Perm (Fin k → α), (selectedCount (minimizerScheme hw (randomOrder π)) s : ℝ) =
      1 + initialEnergy hw s := by
  classical
  simp only [selectedCount_minimizerScheme hw _ s, Nat.cast_add, Nat.cast_one]
  rw [Finset.expect_add_distrib, Finset.expect_const univ_nonempty, add_comm]
  congr 1
  simp only [chargedCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, initialEnergy, energy]
  rw [Finset.expect_sum_comm]

/-- **Baseline energy.** For a finite alphabet `α`, `w ≥ 1` and a context `c` of `w + k`
characters whose `w + 1` `k`-mers are distinct, the energy of `c` is the baseline
`2 / (w + 1)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, after Lemma 4 (the
baseline).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem energy_eq_of_not_hasRepeatedTmer [Fintype α] [DecidableEq α] {w k : ℕ}
    (hw : 0 < w) (c : Fin (w + k) → α) (hc : ¬ HasRepeatedTmer c k) :
    energy hw c = 2 / ((w : ℝ) + 1) :=
  expect_charged_of_not_hasRepeatedTmer hw c hc

/-- **Selected positions at the baseline.** For a finite alphabet `α`, `w ≥ 1` and a string `s`
of length `m + (w + k - 1)` in each of whose `m` contexts the `w + 1` `k`-mers are distinct, the
random minimizer selects in expectation `1 + m · 2 / (w + 1)` distinct positions of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 3 and the baseline
after Lemma 4.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem expect_selectedCount_of_forall_not_hasRepeatedTmer [Fintype α] [DecidableEq α]
    {w k m : ℕ} (hw : 0 < w) (s : Fin (m + (w + k - 1)) → α)
    (hs : ∀ i (hi : i < m), ¬ HasRepeatedTmer (context s i hi) k) :
    𝔼 π : Equiv.Perm (Fin k → α), (selectedCount (minimizerScheme hw (randomOrder π)) s : ℝ) =
      1 + m * (2 / ((w : ℝ) + 1)) := by
  rw [expect_selectedCount_minimizerScheme, initialEnergy,
    Finset.sum_congr rfl (fun (i : Fin m) _ => energy_eq_of_not_hasRepeatedTmer hw _ (hs i.1 i.2)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Specific density at the baseline.** For a finite alphabet `α`, `w ≥ 1` and strings `S m`
of length `m + (w + k - 1)`, one for each `m`, in each of whose contexts the `w + 1` `k`-mers are
distinct, the expected specific density of the random minimizer on `S m` tends to `2 / (w + 1)`
as `m → ∞`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.1 (long sequences) and Section
2.2.3, after Lemma 4 (a random minimizer has specific density `2 / (w + 1)`).
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem tendsto_expect_specificDensity_of_forall_not_hasRepeatedTmer [Fintype α]
    [DecidableEq α] {w k : ℕ} (hw : 0 < w) (S : (m : ℕ) → Fin (m + (w + k - 1)) → α)
    (hS : ∀ m i (hi : i < m), ¬ HasRepeatedTmer (context (S m) i hi) k) :
    Tendsto (fun m => 𝔼 π : Equiv.Perm (Fin k → α),
        specificDensity (minimizerScheme hw (randomOrder π)) (S m)) atTop
      (𝓝 (2 / ((w : ℝ) + 1))) := by
  have hform : ∀ m : ℕ, (𝔼 π : Equiv.Perm (Fin k → α),
      specificDensity (minimizerScheme hw (randomOrder π)) (S m)) =
        (1 + m * (2 / ((w : ℝ) + 1))) / ((m : ℝ) + ((w + k - 1 : ℕ) : ℝ)) := by
    intro m
    simp only [specificDensity]
    rw [← Finset.expect_div, expect_selectedCount_of_forall_not_hasRepeatedTmer hw (S m) (hS m)]
    push_cast
    rfl
  simp only [hform]
  set b : ℝ := 2 / ((w : ℝ) + 1)
  set L : ℝ := ((w + k - 1 : ℕ) : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + L)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := L)))
  have h2 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) L
  have heq : (fun m : ℕ => (1 + m * b) / ((m : ℝ) + L)) =ᶠ[atTop]
      fun m : ℕ => ((m : ℝ) + L)⁻¹ + b * ((m : ℝ) / ((m : ℝ) + L)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (0 : ℝ) < m + L := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    field_simp
  rw [tendsto_congr' heq]
  simpa using h1.add (h2.const_mul b)

/-! ### Energy savers and energy spenders -/

/-- **Characterization of energy savers.** For a finite alphabet `α`, `w ≥ 1` and a context `c`
of `w + k` characters with `u(c)` distinct `k`-mers, `c` is an energy saver if and only if its
last `k`-mer occurs more than once in `c` and `u(c) > (w + 1) / 2`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, after Lemma 4.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem isEnergySaver_iff [Fintype α] [DecidableEq α] {w k : ℕ} (hw : 0 < w)
    (c : Fin (w + k) → α) :
    IsEnergySaver hw c ↔ ¬ LastKmerUnique c ∧ w + 1 < 2 * numDistinctTmers c k := by
  have hu := numDistinctTmers_pos c (show k ≤ w + k by omega)
  have hu' : numDistinctTmers c k ≤ w + 1 := by
    have := numDistinctTmers_le c k
    omega
  have hu0 : (0 : ℝ) < numDistinctTmers c k := by exact_mod_cast hu
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  rw [IsEnergySaver, energy_eq]
  by_cases hl : LastKmerUnique c
  · simp only [hl, ite_true, not_true_eq_false, false_and, iff_false, not_lt]
    rw [div_le_div_iff₀ hw1 hu0]
    have : (numDistinctTmers c k : ℝ) ≤ (w : ℝ) + 1 := by exact_mod_cast hu'
    linarith
  · simp only [hl, ite_false, not_false_eq_true, true_and]
    rw [div_lt_div_iff₀ hu0 hw1]
    constructor
    · intro h
      have : ((w + 1 : ℕ) : ℝ) < ((2 * numDistinctTmers c k : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · intro h
      have : ((w + 1 : ℕ) : ℝ) < ((2 * numDistinctTmers c k : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith

/-- **Characterization of energy spenders.** For a finite alphabet `α`, `w ≥ 1` and a context
`c` of `w + k` characters with `u(c)` distinct `k`-mers, `c` is an energy spender if and only if
either its last `k`-mer occurs only once in `c` and `u(c) < w + 1`, or its last `k`-mer occurs
more than once in `c` and `u(c) < (w + 1) / 2`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 and Definition 6.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem isEnergySpender_iff [Fintype α] [DecidableEq α] {w k : ℕ} (hw : 0 < w)
    (c : Fin (w + k) → α) :
    IsEnergySpender hw c ↔
      (LastKmerUnique c ∧ numDistinctTmers c k < w + 1) ∨
        (¬ LastKmerUnique c ∧ 2 * numDistinctTmers c k < w + 1) := by
  have hu := numDistinctTmers_pos c (show k ≤ w + k by omega)
  have hu0 : (0 : ℝ) < numDistinctTmers c k := by exact_mod_cast hu
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  rw [IsEnergySpender, energy_eq, div_lt_div_iff₀ hw1 hu0]
  by_cases hl : LastKmerUnique c
  · simp only [hl, ite_true, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro h
      have : ((numDistinctTmers c k : ℕ) : ℝ) < ((w + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · intro h
      have : ((numDistinctTmers c k : ℕ) : ℝ) < ((w + 1 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
  · simp only [hl, ite_false, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · intro h
      have : ((2 * numDistinctTmers c k : ℕ) : ℝ) < ((w + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · intro h
      have : ((2 * numDistinctTmers c k : ℕ) : ℝ) < ((w + 1 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith

/-! ### Probability of energy savers and spenders -/

private theorem card_tmer_eq_le [Fintype α] [DecidableEq α] {n t x y : ℕ} (hxy : x < y)
    (hx : x + t ≤ n) (hy : y + t ≤ n) :
    (univ.filter fun s : Fin n → α => tmer s t x hx = tmer s t y hy).card ≤
      Fintype.card α ^ (n - t) := by
  let g : Fin (n - t) → Fin n := fun q =>
    if h : (q : ℕ) < y then ⟨q, by omega⟩ else ⟨q + t, by omega⟩
  have hinj : Set.InjOn (fun s : Fin n → α => fun q => s (g q))
      (univ.filter fun s : Fin n → α => tmer s t x hx = tmer s t y hy : Finset _) := by
    intro s hs s' hs' hss
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
    have key : ∀ v : ℕ, ∀ hv : v < n, s ⟨v, hv⟩ = s' ⟨v, hv⟩ := by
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
        · have e1 : s ⟨x + (v - y), by omega⟩ = s ⟨y + (v - y), by omega⟩ :=
            congrFun hs ⟨v - y, by omega⟩
          have e2 : s' ⟨x + (v - y), by omega⟩ = s' ⟨y + (v - y), by omega⟩ :=
            congrFun hs' ⟨v - y, by omega⟩
          have hp : (⟨v, hv⟩ : Fin n) = ⟨y + (v - y), by omega⟩ := Fin.ext (by simp; omega)
          rw [hp, ← e1, ← e2]
          exact ih _ (by omega) _
    funext p
    exact key p.1 p.2
  calc (univ.filter fun s : Fin n → α => tmer s t x hx = tmer s t y hy).card
      ≤ (univ : Finset (Fin (n - t) → α)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    _ = Fintype.card α ^ (n - t) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin]

private theorem uniformProb_le_of_card_le [Fintype α] {n e : ℕ} (P : (Fin n → α) → Prop)
    [DecidablePred P] (N : ℕ) (hn : e ≤ n) (hn0 : 0 < n)
    (hP : (univ.filter P).card ≤ N * Fintype.card α ^ (n - e)) :
    uniformProb n P ≤ (N : ℝ) / (Fintype.card α : ℝ) ^ e := by
  unfold uniformProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hσ
  · rw [h0, Nat.cast_zero, zero_pow hn0.ne', div_zero]
    positivity
  · have hσ' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hσ
    have hsplit : (Fintype.card α : ℝ) ^ n =
        (Fintype.card α : ℝ) ^ (n - e) * (Fintype.card α : ℝ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have hP' : ((univ.filter P).card : ℝ) ≤ (N : ℝ) * (Fintype.card α : ℝ) ^ (n - e) := by
      exact_mod_cast hP
    rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((univ.filter P).card : ℝ) * (Fintype.card α : ℝ) ^ e
        ≤ (N : ℝ) * (Fintype.card α : ℝ) ^ (n - e) * (Fintype.card α : ℝ) ^ e := by gcongr
      _ = _ := by ring

/-- **Energy savers are rare.** For a finite alphabet `α` of size `σ` and `w ≥ 1`, a uniformly
random context of `w + k` characters is an energy saver with probability at most `w / σ ^ k`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 5.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem uniformProb_isEnergySaver_le [Fintype α] [DecidableEq α] {w k : ℕ}
    (hw : 0 < w) :
    uniformProb (w + k) (IsEnergySaver (α := α) hw) ≤ (w : ℝ) / (Fintype.card α : ℝ) ^ k := by
  classical
  let Q : Fin w → Finset (Fin (w + k) → α) := fun x =>
    univ.filter fun c => tmer c k x (by have := x.2; omega) = tmer c k w (by omega)
  have hsub : (univ.filter fun c : Fin (w + k) → α => IsEnergySaver hw c) ⊆
      univ.biUnion Q := by
    intro c hc
    have hc' := ((isEnergySaver_iff hw c).1 (mem_filter.1 hc).2).1
    rw [lastKmerUnique_iff] at hc'
    push Not at hc'
    obtain ⟨z, hz⟩ := hc'
    exact mem_biUnion.2 ⟨z, mem_univ _, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  refine uniformProb_le_of_card_le _ w (by omega) (by omega) ?_
  calc (univ.filter fun c : Fin (w + k) → α => IsEnergySaver hw c).card
      ≤ (univ.biUnion Q).card := card_le_card hsub
    _ ≤ ∑ x : Fin w, (Q x).card := card_biUnion_le
    _ ≤ ∑ _x : Fin w, Fintype.card α ^ (w + k - k) :=
        sum_le_sum fun x _ => card_tmer_eq_le (by have := x.2; omega) _ _
    _ = w * Fintype.card α ^ (w + k - k) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Energy spenders are rare.** For a finite alphabet `α` of size `σ` and `w ≥ 1`, a uniformly
random context of `w + k` characters is an energy spender with probability at most
`w (w + 1) / (2 σ ^ k)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets",
*Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 6.
https://doi.org/10.1093/bioinformatics/btab313 -/
public theorem uniformProb_isEnergySpender_le [Fintype α] [DecidableEq α] {w k : ℕ}
    (hw : 0 < w) :
    uniformProb (w + k) (IsEnergySpender (α := α) hw) ≤
      (w : ℝ) * ((w : ℝ) + 1) / (2 * (Fintype.card α : ℝ) ^ k) := by
  classical
  let Q : (y : Fin (w + 1)) → Fin y → Finset (Fin (w + k) → α) := fun y x =>
    univ.filter fun c => tmer c k x (by have := x.2; have := y.2; omega) =
      tmer c k y (by have := y.2; omega)
  have hsub : (univ.filter fun c : Fin (w + k) → α => IsEnergySpender hw c) ⊆
      univ.biUnion fun y => univ.biUnion (Q y) := by
    intro c hc
    have hsp := (isEnergySpender_iff hw c).1 (mem_filter.1 hc).2
    have hlt : numDistinctTmers c k < w + k + 1 - k := by omega
    have hrep : HasRepeatedTmer c k := by
      by_contra h
      have := (numDistinctTmers_eq_iff_not_hasRepeatedTmer c k).2 h
      omega
    obtain ⟨x, y, hx, hy, hne, heq⟩ := hrep
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact mem_biUnion.2 ⟨⟨y, by omega⟩, mem_univ _, mem_biUnion.2 ⟨⟨x, h⟩, mem_univ _,
        mem_filter.2 ⟨mem_univ _, heq⟩⟩⟩
    · exact mem_biUnion.2 ⟨⟨x, by omega⟩, mem_univ _, mem_biUnion.2 ⟨⟨y, h⟩, mem_univ _,
        mem_filter.2 ⟨mem_univ _, heq.symm⟩⟩⟩
  have hgauss : (∑ y : Fin (w + 1), (y : ℕ)) * 2 = w * (w + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun y => y) (w + 1), Finset.sum_range_id_mul_two]
    simp [mul_comm]
  have hcard : (univ.filter fun c : Fin (w + k) → α => IsEnergySpender hw c).card * 2 ≤
      w * (w + 1) * Fintype.card α ^ (w + k - k) := by
    calc (univ.filter fun c : Fin (w + k) → α => IsEnergySpender hw c).card * 2
        ≤ (univ.biUnion fun y => univ.biUnion (Q y)).card * 2 :=
          Nat.mul_le_mul_right _ (card_le_card hsub)
      _ ≤ (∑ y : Fin (w + 1), ∑ x : Fin y, (Q y x).card) * 2 :=
          Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun y _ => card_biUnion_le))
      _ ≤ (∑ y : Fin (w + 1), ∑ _x : Fin y, Fintype.card α ^ (w + k - k)) * 2 :=
          Nat.mul_le_mul_right _ (sum_le_sum fun y _ => sum_le_sum fun x _ =>
            card_tmer_eq_le x.2 _ _)
      _ = w * (w + 1) * Fintype.card α ^ (w + k - k) := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          rw [← sum_mul, mul_comm _ (Fintype.card α ^ _), mul_assoc, hgauss]
          ring
  unfold uniformProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hσ
  · rw [h0, Nat.cast_zero, zero_pow (by omega), div_zero]
    positivity
  · have hσ' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hσ
    have hsplit : (Fintype.card α : ℝ) ^ (w + k) =
        (Fintype.card α : ℝ) ^ (w + k - k) * (Fintype.card α : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hcard' : ((univ.filter fun c : Fin (w + k) → α => IsEnergySpender hw c).card : ℝ) * 2 ≤
        (w : ℝ) * ((w : ℝ) + 1) * (Fintype.card α : ℝ) ^ (w + k - k) := by
      exact_mod_cast hcard
    rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hσ' k, pow_pos hσ' (w + k - k)]

end Domains.Biology.ComputationalBiology.MinimizerContextEnergy

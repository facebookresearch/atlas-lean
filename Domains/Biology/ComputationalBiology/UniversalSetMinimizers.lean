/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ModMinimizer
public import MathlibExt.Combinatorics.Words.UniversalSet
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal sets and asymptotically optimal minimizer density

Over a finite alphabet `α` of size `σ`, a window of `w + k - 1` characters holds `w` consecutive
`k`-mers, and a local sampling scheme `f` picks the start `f W ∈ {0, …, w - 1}` of one of them.
A minimizers scheme picks the leftmost smallest `k`-mer for an order `ord` on `k`-mers (a map
`ord : (Fin k → α) → ℝ`; a total order is an injective `ord`). The density of a scheme is the
limit of its expected particular density on a uniformly random string (`HasDensity`).

A universal set `U` (`IsUniversalSet w U`) meets every window, and `ord` is compatible with `U`
when every `k`-mer of `U` comes before every `k`-mer outside `U`. A minimizers scheme compatible
with a universal set selects only `k`-mers of `U`, so its density is at most `|U| / σ ^ k`.

For the asymptotic statement, when `w ≥ 1`, `t ≤ k` and `t ≡ k (mod w)`, the words of length `k`
whose leftmost smallest `t`-mer starts at a position divisible by `w` form a universal set. For
`k ≥ w`, `t ≤ k - w` and an order on `t`-mers drawn uniformly at random, the expected relative size
of this set equals the density of the random mod-minimizer with parameters `w`, `k - w` and `t`.
With `t` about `(k - w) / 2`, the base theorem `randomModMinimizer_density_tendsto` makes this
density tend to `1 / w`, and choosing for each `k` an order whose set is at most the expectation
gives universal sets of relative size tending to `1 / w` for every alphabet with `σ ≥ 2`. The
source proves its Theorem 1 for even alphabets through an embedding of the de Bruijn graph in a
hypercube; the proof here uses mod-sampling instead.

## Main definitions

* `minimizerScheme hw ord`: the minimizers scheme of an order `ord` on `k`-mers.
* `IsCompatible U ord`: every `k`-mer of `U` is smaller under `ord` than every `k`-mer outside `U`.
* `modSamplingSet w ord`: the words of length `k` whose leftmost smallest `t`-mer under `ord`
  starts at a position divisible by `w`.

## Main results

* `isForward_minimizerScheme`, `hasDensity_minimizerScheme`: minimizers schemes are forward and
  have a density.
* `one_div_le_of_hasDensity`, `le_one_of_hasDensity`: the trivial bounds `1 / w ≤ d ≤ 1`.
* `density_le_of_forall_mem`: a scheme that always selects a `k`-mer of `U` has density at most
  `|U| / σ ^ k`.
* `density_le_card_div_pow`, `exists_hasDensity_le` (Lemma 1 of the source): a minimizers scheme
  compatible with a universal set `U` has density at most `|U| / σ ^ k`.
* `isUniversalSet_modSamplingSet`: mod-sampling sets are universal.
* `exists_isUniversalSet_tendsto` (first part of Theorem 1 of the source): for `σ ≥ 2` and fixed
  `w ≥ 1` there are universal sets `U_k` with `|U_k| / σ ^ k → 1 / w`.
* `exists_minimizerScheme_tendsto` (second part of Theorem 1 of the source): such universal sets
  give injective compatible orders whose minimizers schemes have density tending to `1 / w`.

## References

* G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
  *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1, Lemma 1, Proposition 1 and Theorem 1.
  https://doi.org/10.1093/bioinformatics/bty258
* R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
  *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
  mod-minimizer", Theorems 1 and 2. https://doi.org/10.1186/s13015-025-00270-0
-/

namespace Domains.Biology.ComputationalBiology.UniversalSetMinimizers

open Finset Filter Topology
open MetaMathlibExt.Words Domains.Biology.ComputationalBiology.ModMinimizer
open scoped BigOperators

variable {α : Type*}

@[expose] public section

/-- **Minimizers scheme of an order.** For `w ≥ 1` and an order `ord : (Fin k → α) → ℝ` on
`k`-mers, it maps a window `W` of `w + k - 1` characters to `minimizerPos ord W`, the start of the
leftmost `k`-mer `x` of `W` with `ord x` least, as an element of `Fin w`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 (a minimizers scheme returns the left-most
position of the smallest `k`-mer in the window). https://doi.org/10.1093/bioinformatics/bty258 -/
noncomputable def minimizerScheme {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ) :
    (Fin (w + k - 1) → α) → Fin w :=
  fun W => ⟨minimizerPos ord W, by
    obtain ⟨h, -⟩ := minimizerPos_spec ord W (by omega)
    omega⟩

/-- **Order compatible with a set of `k`-mers.** An order `ord : (Fin k → α) → ℝ` is compatible
with a finite set `U` of `k`-mers when `ord x < ord y` for every `x ∈ U` and every `y ∉ U`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5 (a minimizers scheme is compatible with a
universal set if every `k`-mer of the set compares less than any `k`-mer not in it).
https://doi.org/10.1093/bioinformatics/bty258 -/
def IsCompatible {k : ℕ} (U : Finset (Fin k → α)) (ord : (Fin k → α) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∉ U, ord x < ord y

/-- **Mod-sampling set of words.** For a finite alphabet, a window size `w` and an order
`ord : (Fin t → α) → ℝ` on `t`-mers, it is the set of words `m` of length `k` whose leftmost
smallest `t`-mer starts at a position divisible by `w`: `minimizerPos ord m % w = 0`. For `w = 0`
the condition reads `minimizerPos ord m = 0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer" (mod-sampling selects the `k`-mer starting at `x mod w`, where `x` is the start of
the smallest `t`-mer). https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def modSamplingSet [Fintype α] (w : ℕ) {k t : ℕ} (ord : (Fin t → α) → ℝ) :
    Finset (Fin k → α) :=
  univ.filter fun m => minimizerPos ord m % w = 0

end

/-- **Minimizers schemes are mod-minimizers.** For `w ≥ 1` and an order `ord` on `k`-mers, the
minimizers scheme equals the mod-minimizer with `t = k`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer" (mod-sampling, Algorithm 4). https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem minimizerScheme_eq_modMinimizer {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ) :
    minimizerScheme hw ord = modMinimizer (k := k) hw ord := by
  funext W
  apply Fin.ext
  simp only [minimizerScheme, modMinimizer]
  obtain ⟨h, -⟩ := minimizerPos_spec ord W (by omega)
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **Minimizers schemes are forward.** For `w ≥ 1` and every order `ord` on `k`-mers, the
minimizers scheme is a forward scheme.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 (all minimizers schemes are forward
schemes). https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem isForward_minimizerScheme {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ) :
    IsForward (minimizerScheme hw ord) := by
  rw [minimizerScheme_eq_modMinimizer]
  exact isForward_modMinimizer hw le_rfl rfl ord

/-- **Minimizers schemes have a density.** For a finite nonempty alphabet, `w ≥ 1` and every
order `ord` on `k`-mers, the minimizers scheme has as density the probability that the two windows
of a uniformly random context of `w + k` characters select different `k`-mers.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Sections 2.1.3 and 2.1.4 (density of a forward scheme).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem hasDensity_minimizerScheme [Fintype α] [Nonempty α] {w k : ℕ} (hw : 0 < w)
    (ord : (Fin k → α) → ℝ) :
    HasDensity (minimizerScheme hw ord)
      (uniformProb (w + k) (Charged (minimizerScheme hw ord))) :=
  (isForward_minimizerScheme hw ord).hasDensity

/-- **Selected `k`-mers lie in a compatible universal set.** For `w ≥ 1`, a universal set `U` of
`k`-mers and an order `ord` compatible with `U`, the `k`-mer that the minimizers scheme selects in
every window `W` belongs to `U`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, proof of Lemma 1 in Section 3.1 ("all the selected
`k`-mers are from the set `U`"). https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem minimizerScheme_mem {w k : ℕ} (hw : 0 < w) {U : Finset (Fin k → α)}
    {ord : (Fin k → α) → ℝ} (hU : IsUniversalSet w U) (hc : IsCompatible U ord)
    (W : Fin (w + k - 1) → α) :
    tmer W k (minimizerScheme hw ord W) (by have := (minimizerScheme hw ord W).2; omega) ∈ U := by
  obtain ⟨x, hx, hxU⟩ := hU W
  obtain ⟨h, hmin, -⟩ := minimizerPos_spec ord W (by omega : k ≤ w + k - 1)
  by_contra hnot
  have h1 := hc _ hxU _ hnot
  have h2 := hmin x hx
  change ord (tmer W k x hx) < ord (tmer W k (minimizerPos ord W) _) at h1
  linarith

private theorem sum_card_filter_factor [Fintype α] [DecidableEq α] {n k : ℕ} (r : ℕ)
    (hr : r + k ≤ n + 1) (U : Finset (Fin k → α)) :
    ∑ s : Fin n → α,
        ((range r).filter (fun p => ∃ h : p + k ≤ n, factorAt s k p h ∈ U)).card =
      r * (U.card * Fintype.card α ^ (n - k)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hx : ∀ x ∈ range r, (∑ s : Fin n → α,
      if (∃ h : x + k ≤ n, factorAt s k x h ∈ U) then 1 else 0) =
        U.card * Fintype.card α ^ (n - k) := by
    intro x hxr
    have hxk : x + k ≤ n := by have := Finset.mem_range.mp hxr; omega
    rw [← Finset.card_filter, ← card_filter_factorAt_mem hxk U]
    congr 1
    exact Finset.filter_congr fun s _ => ⟨fun ⟨_, hs⟩ => hs, fun hs => ⟨hxk, hs⟩⟩
  rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Density bound for a scheme that selects from a set.** For a finite nonempty alphabet of
size `σ`, a sampling scheme `f` and a finite set `U` of `k`-mers such that the `k`-mer selected in
every window lies in `U`, every density `d` of `f` satisfies `d ≤ |U| / σ ^ k`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, proof of Lemma 1 in Section 3.1, Eq. (1).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem density_le_of_forall_mem [Fintype α] [Nonempty α] {w k : ℕ}
    (f : (Fin (w + k - 1) → α) → Fin w) (U : Finset (Fin k → α))
    (hf : ∀ W, tmer W k (f W) (by have := (f W).2; omega) ∈ U) {d : ℝ} (hd : HasDensity f d) :
    d ≤ U.card / (Fintype.card α : ℝ) ^ k := by
  classical
  have hw : 0 < w := Fin.pos (f fun _ => Classical.arbitrary α)
  refine le_of_tendsto' hd fun m => ?_
  set n := m + (w + k - 1) with hn
  set Q : (Fin n → α) → ℕ → Prop := fun s p => ∃ h : p + k ≤ n, factorAt s k p h ∈ U with hQ
  have hsub : ∀ s : Fin n → α,
      (range (m + 1)).image (selPos f s) ⊆ (range (m + w)).filter (Q s) := by
    intro s p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
    have hfW := (f (window s i hi')).2
    have hsel : selPos f s i = i + f (window s i hi') := by
      simp only [selPos, hi', ↓reduceDIte]
    rw [hsel]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    have hmem := hf (window s i hi')
    convert hmem using 1
    funext j
    simp only [factorAt, tmer, window]
    congr 1
    apply Fin.ext
    simp only
    omega
  have hσ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hmw : (0 : ℝ) < (m : ℝ) + w := by
    have : (0 : ℝ) < w := by exact_mod_cast hw
    positivity
  have hcount := sum_card_filter_factor (α := α) (n := n) (m + w) (by omega) U
  unfold expectedDensity
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : ∑ s : Fin n → α, particularDensity f s ≤
      ∑ s : Fin n → α, ((((range (m + w)).filter (Q s)).card : ℕ) : ℝ) / ((m : ℝ) + w) := by
    refine Finset.sum_le_sum fun s _ => ?_
    unfold particularDensity
    gcongr
    exact hsub s
  have h2 : ∑ s : Fin n → α, ((((range (m + w)).filter (Q s)).card : ℕ) : ℝ) / ((m : ℝ) + w) =
      U.card * (Fintype.card α : ℝ) ^ (n - k) := by
    rw [← Finset.sum_div]
    have hc : (∑ s : Fin n → α, ((((range (m + w)).filter (Q s)).card : ℕ) : ℝ)) =
        ((m + w) * (U.card * Fintype.card α ^ (n - k)) : ℕ) := by
      exact_mod_cast hcount
    rw [hc]
    push_cast
    field_simp
  have hpow : (Fintype.card α : ℝ) ^ n =
      (Fintype.card α : ℝ) ^ (n - k) * (Fintype.card α : ℝ) ^ k := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [hpow]
  calc (∑ s : Fin n → α, particularDensity f s) /
        ((Fintype.card α : ℝ) ^ (n - k) * (Fintype.card α : ℝ) ^ k)
      ≤ (U.card * (Fintype.card α : ℝ) ^ (n - k)) /
        ((Fintype.card α : ℝ) ^ (n - k) * (Fintype.card α : ℝ) ^ k) := by
        gcongr
        exact h1.trans h2.le
    _ = U.card / (Fintype.card α : ℝ) ^ k := by
        have : (0 : ℝ) < (Fintype.card α : ℝ) ^ (n - k) := by positivity
        field_simp

/-- **Density of a minimizers scheme compatible with a universal set.** For a finite nonempty
alphabet of size `σ`, `w ≥ 1`, a universal set `U` of `k`-mers and an order `ord` compatible with
`U`, every density `d` of the minimizers scheme of `ord` satisfies `d ≤ |U| / σ ^ k`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Lemma 1 (Sections 2.2.1 and 3.1, Eq. (1)).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem density_le_card_div_pow [Fintype α] [Nonempty α] {w k : ℕ}
    (hw : 0 < w) {U : Finset (Fin k → α)} {ord : (Fin k → α) → ℝ} (hU : IsUniversalSet w U)
    (hc : IsCompatible U ord) {d : ℝ} (hd : HasDensity (minimizerScheme hw ord) d) :
    d ≤ U.card / (Fintype.card α : ℝ) ^ k :=
  density_le_of_forall_mem _ U (minimizerScheme_mem hw hU hc) hd

/-- **A compatible minimizers scheme has a density bounded by the universal set.** For a finite
nonempty alphabet of size `σ`, `w ≥ 1`, a universal set `U` of `k`-mers and an order `ord`
compatible with `U`, the minimizers scheme of `ord` has a density `d` with `d ≤ |U| / σ ^ k`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Lemma 1 (Sections 2.2.1 and 3.1, Eq. (1)).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem exists_hasDensity_le [Fintype α] [Nonempty α] {w k : ℕ}
    (hw : 0 < w) {U : Finset (Fin k → α)} {ord : (Fin k → α) → ℝ} (hU : IsUniversalSet w U)
    (hc : IsCompatible U ord) :
    ∃ d, HasDensity (minimizerScheme hw ord) d ∧ d ≤ U.card / (Fintype.card α : ℝ) ^ k :=
  ⟨_, hasDensity_minimizerScheme hw ord,
    density_le_card_div_pow hw hU hc (hasDensity_minimizerScheme hw ord)⟩

private theorem card_mul_le_card_image {w k : ℕ} (f : (Fin (w + k - 1) → α) → Fin w) {m : ℕ}
    (s : Fin (m + (w + k - 1)) → α) :
    m + 1 ≤ w * ((range (m + 1)).image (selPos f s)).card := by
  have h := Finset.card_le_mul_card_image (range (m + 1)) w (f := selPos f s) (fun p _ => by
    have hsub : (range (m + 1)).filter (fun i => selPos f s i = p) ⊆ Finset.Icc (p + 1 - w) p := by
      intro i hi
      obtain ⟨hir, hip⟩ := Finset.mem_filter.mp hi
      have hi' : i ≤ m := by have := Finset.mem_range.mp hir; omega
      have hlt := (f (window s i hi')).2
      simp only [selPos, hi', ↓reduceDIte] at hip
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ((range (m + 1)).filter (fun i => selPos f s i = p)).card
        ≤ (Finset.Icc (p + 1 - w) p).card := Finset.card_le_card hsub
      _ ≤ w := by rw [Nat.card_Icc]; omega)
  simpa using h

private theorem expect_le_of_le [Fintype α] [Nonempty α] {n : ℕ} {g : (Fin n → α) → ℝ}
    {c : ℝ} (h : ∀ s, g s ≤ c) : 𝔼 s, g s ≤ c :=
  Finset.expect_le Finset.univ_nonempty fun s _ => h s

private theorem le_expect_of_le [Fintype α] [Nonempty α] {n : ℕ} {g : (Fin n → α) → ℝ}
    {c : ℝ} (h : ∀ s, c ≤ g s) : c ≤ 𝔼 s, g s :=
  Finset.le_expect Finset.univ_nonempty fun s _ => h s

/-- **Trivial lower bound on density.** For a finite nonempty alphabet and every sampling scheme
`f` with window size `w`, every density `d` of `f` satisfies `1 / w ≤ d`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.3 (the trivial bounds `1/w ≤ d ≤ 1`).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem one_div_le_of_hasDensity [Fintype α] [Nonempty α] {w k : ℕ}
    (f : (Fin (w + k - 1) → α) → Fin w) {d : ℝ} (hd : HasDensity f d) : 1 / (w : ℝ) ≤ d := by
  have hw : 0 < w := Fin.pos (f fun _ => Classical.arbitrary α)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hlow : ∀ m : ℕ, ((m : ℝ) + 1) / ((m : ℝ) + w) / w ≤ expectedDensity f m := by
    intro m
    refine le_expect_of_le fun s => ?_
    have h := card_mul_le_card_image f s
    have hmw : (0 : ℝ) < (m : ℝ) + w := by positivity
    unfold particularDensity
    rw [div_div, div_le_div_iff₀ (by positivity) hmw]
    have : ((m : ℝ) + 1) ≤ w * (((range (m + 1)).image (selPos f s)).card : ℝ) := by
      exact_mod_cast h
    nlinarith
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + w) / w) atTop (𝓝 (1 / w)) := by
    have h0 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_div_add_atTop ((w : ℝ) - 1))
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + w)) atTop (𝓝 1) := by
      refine h0.congr fun m => ?_
      push_cast
      congr 1
      ring
    simpa using h1.div_const (w : ℝ)
  exact le_of_tendsto_of_tendsto' hlim hd hlow

/-- **Trivial upper bound on density.** For a finite nonempty alphabet and every sampling scheme
`f` with window size `w`, every density `d` of `f` satisfies `d ≤ 1`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.3 (the trivial bounds `1/w ≤ d ≤ 1`).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem le_one_of_hasDensity [Fintype α] [Nonempty α] {w k : ℕ}
    (f : (Fin (w + k - 1) → α) → Fin w) {d : ℝ} (hd : HasDensity f d) : d ≤ 1 := by
  have hw : 0 < w := Fin.pos (f fun _ => Classical.arbitrary α)
  refine le_of_tendsto' hd fun m => expect_le_of_le fun s => ?_
  have hmw : (0 : ℝ) < (m : ℝ) + w := by
    have : (0 : ℝ) < w := by exact_mod_cast hw
    positivity
  unfold particularDensity
  rw [div_le_one hmw]
  have h1 := Finset.card_image_le (s := range (m + 1)) (f := selPos f s)
  rw [Finset.card_range] at h1
  have : (((range (m + 1)).image (selPos f s)).card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h1
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  linarith

/-- **Mod-sampling sets are universal.** For a finite alphabet, `w ≥ 1`, `t ≤ k` with
`t ≡ k (mod w)` and every order `ord` on `t`-mers, the set of words of length `k` whose leftmost
smallest `t`-mer starts at a position divisible by `w` is a universal set for window size `w`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer" (mod-sampling samples the `k`-mer at position `x mod w`, where `x` is the position
of the smallest `t`-mer, Algorithm 4); universal sets: G. Marçais, D. DeBlasio, C. Kingsford,
*Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem isUniversalSet_modSamplingSet [Fintype α] {w k t : ℕ} (hw : 0 < w) (htk : t ≤ k)
    (hmod : t % w = k % w) (ord : (Fin t → α) → ℝ) :
    IsUniversalSet w (modSamplingSet w ord : Finset (Fin k → α)) := by
  intro W
  obtain ⟨hx, hle, hlt⟩ := minimizerPos_spec ord W (by omega : t ≤ w + k - 1)
  set x := minimizerPos ord W with hxdef
  have hs : x % w < w := Nat.mod_lt _ hw
  have hsK : x % w + k ≤ w + k - 1 := by omega
  refine ⟨x % w, hsK, ?_⟩
  simp only [modSamplingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨j, hj⟩ : w ∣ k - t := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
  have hdecomp := Nat.mod_add_div x w
  have hq : x / w ≤ j := by
    have h1 : x < (j + 1) * w := by
      have : (j + 1) * w = w * j + w := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr h1)
  have hqw := Nat.mul_le_mul_left w hq
  have hy : w * (x / w) + t ≤ k := by omega
  have hm : minimizerPos ord (factorAt W k (x % w) hsK) = w * (x / w) := by
    have e2 : ∀ z (hz : z + t ≤ k), tmer (factorAt W k (x % w) hsK) t z hz =
        tmer W t (x % w + z) (by omega) := by
      intro z hz
      funext i
      simp only [tmer, factorAt]
      congr 1
      apply Fin.ext
      simp only
      omega
    have e1 : tmer (factorAt W k (x % w) hsK) t (w * (x / w)) hy = tmer W t x hx := by
      rw [e2]
      funext i
      simp only [tmer]
      congr 1
      apply Fin.ext
      simp only
      omega
    refine minimizerPos_eq ord _ _ hy (fun z hz => ?_) (fun z hz hzy => ?_)
    · rw [e1, e2]
      exact hle _ _
    · rw [e1, e2]
      exact hlt _ _ (by omega)
  rw [hm]
  exact Nat.mul_mod_right _ _

private theorem card_modSamplingSet_div [Fintype α] {w k t : ℕ} (ord : (Fin t → α) → ℝ) :
    ((modSamplingSet w ord : Finset (Fin k → α)).card : ℝ) / (Fintype.card α : ℝ) ^ k =
      uniformProb k (fun m => minimizerPos ord m % w = 0) := by
  unfold uniformProb modSamplingSet
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem one_div_le_card_div [Fintype α] [Nonempty α] {w k : ℕ} (hw : 0 < w)
    {U : Finset (Fin k → α)} (hU : IsUniversalSet w U) :
    1 / (w : ℝ) ≤ U.card / (Fintype.card α : ℝ) ^ k := by
  have h := pow_card_le_mul_card hw hU
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hσ : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  rw [div_le_div_iff₀ hw' hσ]
  have : ((Fintype.card α ^ k : ℕ) : ℝ) ≤ ((w * U.card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

private def tOf (w k : ℕ) : ℕ := k - w * (k / (2 * w))

private theorem tOf_le (w k : ℕ) : tOf w k ≤ k := Nat.sub_le _ _

private theorem tOf_mod (w k : ℕ) : tOf w k % w = k % w := by
  have h1 := Nat.mul_div_le k (2 * w)
  rw [mul_assoc] at h1
  have hk : k = tOf w k + w * (k / (2 * w)) := by unfold tOf; omega
  conv_rhs => rw [hk]
  rw [Nat.add_mul_mod_self_left]

private theorem tendsto_sub_tOf {w : ℕ} (hw : 0 < w) :
    Tendsto (fun k => k - tOf w k) atTop atTop := by
  have hdiv : Tendsto (fun k : ℕ => k / (2 * w)) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  refine tendsto_atTop_mono (fun k => ?_) hdiv
  have h1 := Nat.mul_div_le k (2 * w)
  rw [mul_assoc] at h1
  have h2 : k / (2 * w) ≤ w * (k / (2 * w)) := Nat.le_mul_of_pos_left _ hw
  unfold tOf
  omega

private theorem eventually_logb_lt [Fintype α] (hσ : 2 ≤ Fintype.card α) {w : ℕ} (hw : 0 < w) :
    ∀ᶠ k : ℕ in atTop,
      (3 + 1) * Real.logb (Fintype.card α) ((w + k - 1 : ℕ) : ℝ) < ((tOf w k : ℕ) : ℝ) := by
  set c : ℝ := Real.log 2 / 32 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  have hy : Tendsto (fun k : ℕ => ((w + k - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => show k ≤ w + k - 1 by omega) tendsto_id)
  filter_upwards [hy.eventually (Real.isLittleO_log_id_atTop.bound hc0),
    eventually_ge_atTop (max w 1)] with k hk hkw
  have hkw' : w ≤ k := le_of_max_le_left hkw
  have hk1 : 1 ≤ k := le_of_max_le_right hkw
  have hy1 : (1 : ℝ) ≤ ((w + k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + k - 1)
  have hy2 : ((w + k - 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : w + k - 1 ≤ 2 * k)
  have hlogy : Real.log ((w + k - 1 : ℕ) : ℝ) ≤ c * ((w + k - 1 : ℕ) : ℝ) := by
    simp only [id, Real.norm_eq_abs] at hk
    calc Real.log ((w + k - 1 : ℕ) : ℝ) ≤ |Real.log ((w + k - 1 : ℕ) : ℝ)| := le_abs_self _
      _ ≤ c * |((w + k - 1 : ℕ) : ℝ)| := hk
      _ = c * ((w + k - 1 : ℕ) : ℝ) := by rw [abs_of_pos (by linarith)]
  have hlogy0 : 0 ≤ Real.log ((w + k - 1 : ℕ) : ℝ) := Real.log_nonneg hy1
  have hσ' : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hσ
  have hlogσ : Real.log 2 ≤ Real.log (Fintype.card α) := Real.log_le_log (by norm_num) hσ'
  have hlb : Real.logb (Fintype.card α) ((w + k - 1 : ℕ) : ℝ) ≤
      Real.log ((w + k - 1 : ℕ) : ℝ) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_left hlogy0 hlog2 hlogσ
  have ht : (k : ℝ) ≤ 2 * ((tOf w k : ℕ) : ℝ) := by
    have h1 := Nat.mul_div_le k (2 * w)
    rw [mul_assoc] at h1
    have : k ≤ 2 * tOf w k := by unfold tOf; omega
    exact_mod_cast this
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h4 : 4 * (Real.log ((w + k - 1 : ℕ) : ℝ) / Real.log 2) ≤
      ((w + k - 1 : ℕ) : ℝ) / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ hlog2 (by norm_num)]
    have := mul_le_mul_of_nonneg_left hlogy (by norm_num : (0 : ℝ) ≤ 32)
    rw [hc] at this
    nlinarith
  linarith

private noncomputable def dOf [Fintype α] [DecidableEq α] (w k : ℕ) : ℝ :=
  𝔼 π : Equiv.Perm (Fin (tOf w k) → α),
    uniformProb (w + k) (fun c : Fin (w + k) → α => minimizerPos (randomOrder π) c % w = 0)

private theorem hasRandomDensity_dOf [Fintype α] [DecidableEq α] [Nonempty α] {w : ℕ}
    (hw : 0 < w) (k : ℕ) :
    HasRandomDensity
      (fun π : Equiv.Perm (Fin (tOf w k) → α) => modMinimizer (k := k) hw (randomOrder π))
      (dOf (α := α) w k) := by
  have h : ∀ π : Equiv.Perm (Fin (tOf w k) → α), HasDensity (modMinimizer (k := k) hw
      (randomOrder π)) (uniformProb (w + k) fun c => minimizerPos (randomOrder π) c % w = 0) :=
    fun π => hasDensity_modMinimizer_of_mod hw (tOf_le w k) (tOf_mod w k) _
  unfold HasRandomDensity dOf
  simp only [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun π _ => h π).div_const _

private theorem tendsto_dOf [Fintype α] [DecidableEq α] (hσ : 2 ≤ Fintype.card α) {w : ℕ}
    (hw : 0 < w) : Tendsto (dOf (α := α) w) atTop (𝓝 (1 / w)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_logb_lt (α := α) hσ hw)
  have h := randomModMinimizer_density_tendsto (α := α) hσ one_pos hw (fun n => n + N)
    (fun n => tOf w (n + N)) (fun n => dOf (α := α) w (n + N)) (fun n => tOf_le _ _)
    (fun n => tOf_mod _ _) (fun n => hN _ (by omega))
    ((tendsto_sub_tOf hw).comp (tendsto_add_atTop_nat N)) (fun n => hasRandomDensity_dOf hw _)
  exact (tendsto_add_atTop_iff_nat N).mp h

private theorem exists_good_set [Fintype α] [DecidableEq α] [Nonempty α] {w : ℕ} (hw : 0 < w)
    (K : ℕ) : ∃ U : Finset (Fin K → α), IsUniversalSet w U ∧
      (w ≤ K → (U.card : ℝ) / (Fintype.card α : ℝ) ^ K ≤ dOf (α := α) w (K - w)) := by
  by_cases hK : w ≤ K
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    have hle : ∑ π : Equiv.Perm (Fin (tOf w k) → α),
        uniformProb (w + k) (fun c : Fin (w + k) → α => minimizerPos (randomOrder π) c % w = 0) ≤
          ∑ _π : Equiv.Perm (Fin (tOf w k) → α), dOf (α := α) w k := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dOf, Finset.expect_eq_sum_div_card,
        Finset.card_univ]
      have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (tOf w k) → α)) := by
        exact_mod_cast Fintype.card_pos
      field_simp
      exact le_rfl
    obtain ⟨π, -, hπ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
    refine ⟨modSamplingSet w (randomOrder π), isUniversalSet_modSamplingSet hw (by
      have := tOf_le w k; omega) (by rw [tOf_mod, Nat.add_mod_left]) _, fun _ => ?_⟩
    rw [card_modSamplingSet_div]
    exact hπ
  · exact ⟨univ, isUniversalSet_univ hw K, fun h => absurd h hK⟩

/-- **Universal sets of asymptotically optimal size.** For a finite alphabet of size `σ ≥ 2` and a
fixed window size `w ≥ 1`, there are universal sets `U_k` of words of length `k`, one for each `k`,
with `|U_k| / σ ^ k → 1 / w` as `k → ∞`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Theorem 1 (Sections 2.2.1 and 3.1.4, Eq. (16)), stated
there for even alphabets; the construction here uses mod-sampling and Theorem 2 of R. Groot
Koerkamp, D. Liu, G. E. Pibiri, *Algorithms for Molecular Biology* 20 (2025) 4.
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem exists_isUniversalSet_tendsto [Fintype α] (hσ : 2 ≤ Fintype.card α) {w : ℕ}
    (hw : 0 < w) :
    ∃ U : ∀ k, Finset (Fin k → α), (∀ k, IsUniversalSet w (U k)) ∧
      Tendsto (fun k => ((U k).card : ℝ) / (Fintype.card α : ℝ) ^ k) atTop (𝓝 (1 / w)) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  choose U hU hle using exists_good_set (α := α) hw
  refine ⟨U, hU, ?_⟩
  have hd : Tendsto (fun k => dOf (α := α) w (k - w)) atTop (𝓝 (1 / w)) :=
    (tendsto_dOf hσ hw).comp (tendsto_sub_atTop_nat w)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun k => one_div_le_card_div hw (hU k))
    ((eventually_ge_atTop w).mono fun k hk => hle k hk)

private noncomputable def compatibleOrder [Fintype α] [DecidableEq α] {k : ℕ}
    (U : Finset (Fin k → α)) (x : Fin k → α) : ℝ :=
  (if x ∈ U then 0 else (Fintype.card (Fin k → α) : ℝ)) + (Fintype.equivFin (Fin k → α) x : ℕ)

private theorem compatibleOrder_injective [Fintype α] [DecidableEq α] {k : ℕ}
    (U : Finset (Fin k → α)) : Function.Injective (compatibleOrder U) := by
  intro x y hxy
  have hx : ((Fintype.equivFin (Fin k → α) x : ℕ) : ℝ) < Fintype.card (Fin k → α) := by
    exact_mod_cast (Fintype.equivFin (Fin k → α) x).2
  have hy : ((Fintype.equivFin (Fin k → α) y : ℕ) : ℝ) < Fintype.card (Fin k → α) := by
    exact_mod_cast (Fintype.equivFin (Fin k → α) y).2
  have hx0 : (0 : ℝ) ≤ ((Fintype.equivFin (Fin k → α) x : ℕ) : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ ((Fintype.equivFin (Fin k → α) y : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ((Fintype.equivFin (Fin k → α) x : ℕ) : ℝ) = (Fintype.equivFin (Fin k → α) y : ℕ) := by
    unfold compatibleOrder at hxy
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U <;>
      simp only [hxU, hyU, ↓reduceIte] at hxy <;> linarith
  exact (Fintype.equivFin (Fin k → α)).injective (Fin.ext (by exact_mod_cast key))

private theorem compatibleOrder_isCompatible [Fintype α] [DecidableEq α] {k : ℕ}
    (U : Finset (Fin k → α)) : IsCompatible U (compatibleOrder U) := by
  intro x hx y hy
  have h1 : ((Fintype.equivFin (Fin k → α) x : ℕ) : ℝ) < Fintype.card (Fin k → α) := by
    exact_mod_cast (Fintype.equivFin (Fin k → α) x).2
  have h2 : (0 : ℝ) ≤ ((Fintype.equivFin (Fin k → α) y : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [compatibleOrder, hx, hy, ↓reduceIte]
  linarith

/-- **Minimizers schemes of asymptotically optimal density.** For a finite nonempty alphabet of
size `σ`, a window size `w ≥ 1` and universal sets `U_k` of words of length `k` with
`|U_k| / σ ^ k → 1 / w`, there are injective orders `ord_k` on `k`-mers compatible with `U_k` whose
minimizers schemes have densities `d_k` with `d_k → 1 / w`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 3.1 (the second consequence of Lemma 1, after
Proposition 1) and Theorem 1. https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem exists_minimizerScheme_tendsto [Fintype α] [Nonempty α] {w : ℕ}
    (hw : 0 < w) (U : ∀ k, Finset (Fin k → α)) (hU : ∀ k, IsUniversalSet w (U k))
    (hlim : Tendsto (fun k => ((U k).card : ℝ) / (Fintype.card α : ℝ) ^ k) atTop (𝓝 (1 / w))) :
    ∃ (ord : ∀ k, (Fin k → α) → ℝ) (d : ℕ → ℝ), (∀ k, Function.Injective (ord k)) ∧
      (∀ k, IsCompatible (U k) (ord k)) ∧ (∀ k, HasDensity (minimizerScheme hw (ord k)) (d k)) ∧
      Tendsto d atTop (𝓝 (1 / w)) := by
  classical
  refine ⟨fun k => compatibleOrder (U k),
    fun k => uniformProb (w + k) (Charged (minimizerScheme hw (compatibleOrder (U k)))),
    fun k => compatibleOrder_injective (U k), fun k => compatibleOrder_isCompatible (U k),
    fun k => hasDensity_minimizerScheme hw _, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => one_div_le_of_hasDensity _ (hasDensity_minimizerScheme hw _))
    (fun k => density_le_card_div_pow hw (hU k) (compatibleOrder_isCompatible (U k))
      (hasDensity_minimizerScheme hw _))

end Domains.Biology.ComputationalBiology.UniversalSetMinimizers

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Density of the extended mod-minimizer

Over a finite alphabet `α` of size `σ`, a sampling scheme with window size `w ≥ 1` and `k`-mer
length `k` maps every window of `ℓ = w + k - 1` characters, which holds `w` consecutive `k`-mers,
to the start `f W ∈ {0, …, w - 1}` of one of them. Along a string of length `n = m + ℓ` with
windows `W_0, …, W_m`, the selected absolute positions are `i + f W_i`, and the particular density
is the number of distinct selected positions divided by the number `m + w` of `k`-mers. The density
of `f` is the limit, as `m → ∞`, of the expected particular density on a uniformly random string.
A scheme is forward when, for the two windows `W`, `W'` of every context of `w + k` characters,
`f W ≤ f W' + 1`.

The extended mod-minimizer fixes `t ≤ k` with `t ≡ k (mod w)` (in the source
`t = r + ((k - r) mod w)` for a chosen `r ≤ k`) and an anchor scheme `A` that picks one of the
`w + k - t` `t`-mers of a window; it samples the `k`-mer starting at `A W mod w`. The mod-minimizer
takes for `A` the position of the smallest `t`-mer under an order `ord`, ties broken to the left,
and the random mod-minimizer draws that order uniformly at random.

## Main definitions

* `tmer`, `minimizerPos`: substrings and the position of the leftmost smallest `t`-mer.
* `firstWindow`, `secondWindow`, `IsForward`, `Charged`: contexts, forward schemes and the event
  that the two windows of a context select different `k`-mers.
* `window`, `selPos`, `particularDensity`, `expectedDensity`, `HasDensity`, `uniformProb`:
  windows of a string, selected positions, the particular density, its expectation on a uniformly
  random string, the density as a limit, and probabilities for uniformly random strings.
* `extModMinimizer`, `minimizerAnchor`, `modMinimizer`: the extended mod-minimizer and the
  mod-minimizer.
* `HasRepeatedTmer`, `randomOrder`, `HasRandomDensity`: repeated `t`-mers, uniformly random
  orders on `t`-mers and the density of a uniformly drawn family of schemes.

## Main results

* `IsForward.hasDensity`: a forward scheme with `w ≥ 1` over a nonempty alphabet has as density
  the probability that the two windows of a uniformly random context select different `k`-mers.
* `hasDensity_modMinimizer` (Theorem 1 of the source): for `w ≥ 1`, `r ≤ k`,
  `t = r + ((k - r) mod w)`, any order on `t`-mers and a nonempty alphabet, the mod-minimizer has
  as density the probability that the leftmost smallest `t`-mer of a uniformly random context of
  `w + k` characters starts at a position `y` with `y ≡ 0 (mod w)`.
* `hasRepeatedTmer_window_littleO` (Lemma 1 of the source): for an alphabet of at least two letters
  and `ε > 0`, if `t > (3 + ε) log_σ (w + k - 1)` then the probability that a uniformly random
  window of `w + k - 1` characters has a repeated `t`-mer is `o(1 / (w + k - 1))`, uniformly in
  `w`, `k` and `t`.
* `randomModMinimizer_density` (Theorem 2 of the source): for an alphabet of at least two letters,
  `ε > 0`, `w ≥ 1`, `t ≤ k`, `t ≡ k (mod w)` and `t > (3 + ε) log_σ (w + k - 1)`, the random
  mod-minimizer has density `(2 + (k - t) / w) / (w + k - t + 1) + o(1 / (w + k - 1))`, uniformly
  in `w`, `k` and `t`.
* `randomModMinimizer_density_tendsto`: for fixed `w ≥ 1`, along parameters meeting those
  hypotheses with `k - t → ∞`, the density of the random mod-minimizer tends to `1 / w`.

## References

* R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
  *Algorithms for Molecular Biology* 20 (2025) 4, Sections "Preliminaries" and "The large-k
  case: the extended mod-minimizer", Theorem 1, Lemma 1 and Theorem 2.
  https://doi.org/10.1186/s13015-025-00270-0
-/

namespace Domains.Biology.ComputationalBiology.ModMinimizer

open Finset Filter Topology
open scoped BigOperators

variable {α : Type*}

@[expose] public section

/-- **The `t`-mer of a string at a start.** For a string `s` of length `n` over `α`, a map
`Fin n → α`, a length `t` and a start `x` with `x + t ≤ n`, this is the substring `s[x..x+t)`,
the map `j ↦ s (x + j)` on `Fin t`. Positions start at `0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (substrings `S[i..j)`).
https://doi.org/10.1186/s13015-025-00270-0 -/
def tmer {n : ℕ} (s : Fin n → α) (t x : ℕ) (h : x + t ≤ n) : Fin t → α :=
  fun j => s ⟨x + j, by have := j.2; omega⟩

/-- **Position of the leftmost smallest `t`-mer.** An order on `t`-mers is a map
`ord : (Fin t → α) → ℝ`, with `x` ranked first when `ord x ≤ ord y`. For a string `s` of length `n`,
this is the least start `x` with `x + t ≤ n` whose `t`-mer satisfies
`ord (s[x..x+t)) ≤ ord (s[z..z+t))` for every start `z` with `z + t ≤ n`, so ties go to the
leftmost `t`-mer. It is the `sInf` of that set of starts; when `t > n` the set is empty and
Lean's convention `sInf ∅ = 0` gives `0`. Windows (`n = w + k - 1`) and contexts (`n = w + k`)
use the same function.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (orders) and Section "The
open-closed minimizer" (leftmost smallest `k`-mer of the random minimizer).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def minimizerPos {n t : ℕ} (ord : (Fin t → α) → ℝ) (s : Fin n → α) : ℕ :=
  sInf {x | ∃ h : x + t ≤ n, ∀ z (hz : z + t ≤ n), ord (tmer s t x h) ≤ ord (tmer s t z hz)}

/-- **First window of a context.** A context is a string `c` of `w + k` characters, made
of two consecutive windows of `w + k - 1` characters. Its first window is `c[0..w+k-1)`, the map
`j ↦ c j`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (consecutive windows and
contexts, Table 1).
https://doi.org/10.1186/s13015-025-00270-0 -/
def firstWindow {w k : ℕ} (c : Fin (w + k) → α) : Fin (w + k - 1) → α :=
  fun j => c ⟨j, by have := j.2; omega⟩

/-- **Second window of a context.** For a context `c` of `w + k` characters, the second
window is `c[1..w+k)`, the map `j ↦ c (j + 1)` on `Fin (w + k - 1)`; it starts one character after
the first window.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (consecutive windows and
contexts, Table 1).
https://doi.org/10.1186/s13015-025-00270-0 -/
def secondWindow {w k : ℕ} (c : Fin (w + k) → α) : Fin (w + k - 1) → α :=
  fun j => c ⟨j + 1, by have := j.2; omega⟩

/-- **Forward sampling scheme.** A sampling scheme `f` maps each window `W` of
`w + k - 1` characters to the start `f W ∈ {0, …, w - 1}` of a `k`-mer of `W`. It is forward when
the absolute selected position never decreases from a window to the next: for every context `c`
with first window `W` and second window `W'`, `f W ≤ f W' + 1`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", proof of Theorem 1 (forward schemes), and Section "Analysis" of the open-closed
minimizer.
https://doi.org/10.1186/s13015-025-00270-0 -/
def IsForward {w k : ℕ} (f : (Fin (w + k - 1) → α) → Fin w) : Prop :=
  ∀ c : Fin (w + k) → α, (f (firstWindow c) : ℕ) ≤ f (secondWindow c) + 1

/-- **Context whose windows select different `k`-mers.** For a sampling scheme `f` and a
context `c` with first window `W` and second window `W'`, the `k`-mer chosen in `W` starts at
`f W` in `c` and the one chosen in `W'` at `f W' + 1`. The context is charged when these differ:
`f W ≠ f W' + 1`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Analysis" of the open-closed minimizer and
proof of Theorem 1 (two windows sampling a different `k`-mer).
https://doi.org/10.1186/s13015-025-00270-0 -/
def Charged {w k : ℕ} (f : (Fin (w + k - 1) → α) → Fin w) (c : Fin (w + k) → α) : Prop :=
  (f (firstWindow c) : ℕ) ≠ f (secondWindow c) + 1

/-- **Window of a string.** For a string `s` of length `m + (w + k - 1)` and `i ≤ m`, the
window `W_i` is `s[i..i+w+k-1)`, the map `j ↦ s (i + j)`. The string has the windows
`W_0, …, W_m`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (windows `W_i = S[i..i+ℓ)`).
https://doi.org/10.1186/s13015-025-00270-0 -/
def window {w k m : ℕ} (s : Fin (m + (w + k - 1)) → α) (i : ℕ) (hi : i ≤ m) :
    Fin (w + k - 1) → α :=
  fun j => s ⟨i + j, by have := j.2; omega⟩

/-- **Absolute selected position.** For a sampling scheme `f`, a string `s` of length
`m + (w + k - 1)` and `i ≤ m`, the `k`-mer selected in the window `W_i` starts at position
`i + f W_i` of `s`. For `i > m`, where there is no window, the value is `0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (selected positions
`i + f(W_i)`).
https://doi.org/10.1186/s13015-025-00270-0 -/
def selPos {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w) (s : Fin (m + (w + k - 1)) → α)
    (i : ℕ) : ℕ :=
  if h : i ≤ m then i + f (window s i h) else 0

/-- **Particular density on a string.** For a sampling scheme `f` and a string `s` of
length `n = m + (w + k - 1)`, it is the number of distinct selected positions over the number of
`k`-mers of `s`:

`|{i + f W_i : 0 ≤ i ≤ m}| / (m + w)`,

where `m + w = n - k + 1` for `w ≥ 1`. At `m + w = 0`, Lean's convention `x / 0 = 0` gives `0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (particular density).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def particularDensity {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (s : Fin (m + (w + k - 1)) → α) : ℝ :=
  ((range (m + 1)).image (selPos f s)).card / ((m : ℝ) + w)

/-- **Expected particular density.** For a sampling scheme `f` over a finite alphabet
`α` of size `σ`, it is the average of `particularDensity f s` over all `σ ^ (m + w + k - 1)`
strings `s` of length `m + (w + k - 1)`, that is over a string of i.i.d. uniform characters. Over
an empty type of strings Lean's average `𝔼` is `0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (density as expected
particular density).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def expectedDensity [Fintype α] {w k : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (m : ℕ) : ℝ :=
  𝔼 s : Fin (m + (w + k - 1)) → α, particularDensity f s

/-- **Density of a sampling scheme.** The scheme `f` has density `d` when its expected
particular density on a uniformly random string of length `m + (w + k - 1)` tends to `d` as
`m → ∞`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (density).
https://doi.org/10.1186/s13015-025-00270-0 -/
def HasDensity [Fintype α] {w k : ℕ} (f : (Fin (w + k - 1) → α) → Fin w) (d : ℝ) : Prop :=
  Tendsto (expectedDensity f) atTop (𝓝 d)

/-- **Probability for a uniformly random string.** For a property `P` of strings of
length `n` over a finite alphabet `α` of size `σ`, it is `#{c ∈ αⁿ : P c} / σⁿ`, the probability
that a string of `n` i.i.d. uniform characters satisfies `P`. When `σ = 0` and `n > 0`, Lean's
convention `x / 0 = 0` gives `0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (strings of i.i.d. uniform
characters).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def uniformProb [Fintype α] (n : ℕ) (P : (Fin n → α) → Prop) : ℝ :=
  (Nat.card {c : Fin n → α // P c} : ℝ) / (Fintype.card α : ℝ) ^ n

/-- **Mod-minimizer.** For `w ≥ 1` and an order `ord` on `t`-mers, it selects in a window
`W` of `w + k - 1` characters the `k`-mer starting at `x mod w`, where `x = minimizerPos ord W` is
the start of the leftmost smallest `t`-mer of `W`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer" (mod-sampling, Algorithm 4).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def modMinimizer {w k t : ℕ} (hw : 0 < w) (ord : (Fin t → α) → ℝ) :
    (Fin (w + k - 1) → α) → Fin w :=
  fun W => ⟨minimizerPos ord W % w, Nat.mod_lt _ hw⟩

end

/-! ### Leftmost minimizer -/

/-- **The leftmost smallest `t`-mer is a smallest `t`-mer.** For an order `ord` on
`t`-mers and a string `s` of length `n` with `t ≤ n`, the start `y = minimizerPos ord s` satisfies
`y + t ≤ n`, its `t`-mer is at most every `t`-mer of `s` under `ord`, and it is strictly smaller
than every `t`-mer that starts before `y`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The open-closed minimizer" (leftmost
smallest `k`-mer).
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem minimizerPos_spec {n t : ℕ} (ord : (Fin t → α) → ℝ) (s : Fin n → α)
    (htn : t ≤ n) :
    ∃ h : minimizerPos ord s + t ≤ n,
      (∀ z (hz : z + t ≤ n), ord (tmer s t _ h) ≤ ord (tmer s t z hz)) ∧
      (∀ z (hz : z + t ≤ n), z < minimizerPos ord s →
        ord (tmer s t _ h) < ord (tmer s t z hz)) := by
  set S : Set ℕ :=
    {x | ∃ h : x + t ≤ n, ∀ z (hz : z + t ≤ n), ord (tmer s t x h) ≤ ord (tmer s t z hz)}
    with hS
  have hne : S.Nonempty := by
    obtain ⟨x, -, hx⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1 - t)))
      (fun x : Fin (n + 1 - t) => ord (tmer s t x (by have := x.2; omega)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨x, by have := x.2; omega, fun z hz => hx ⟨z, by omega⟩ (Finset.mem_univ _)⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  obtain ⟨h, hmin⟩ := hmem
  refine ⟨h, hmin, fun z hz hlt => ?_⟩
  by_contra hle
  have hz' : z ∈ S := ⟨hz, fun z' hz' => (not_lt.mp hle).trans (hmin z' hz')⟩
  exact absurd (Nat.sInf_le hz') (not_le.mpr hlt)

/-- **Characterization of the leftmost smallest `t`-mer.** For an order `ord` on `t`-mers,
a string `s` of length `n` and a start `y` with `y + t ≤ n`, if the `t`-mer at `y` is at most
every `t`-mer of `s` under `ord` and strictly smaller than every `t`-mer starting before `y`, then
`minimizerPos ord s = y`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The open-closed minimizer" (leftmost
smallest `k`-mer).
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem minimizerPos_eq {n t : ℕ} (ord : (Fin t → α) → ℝ) (s : Fin n → α) (y : ℕ)
    (hy : y + t ≤ n) (hle : ∀ z (hz : z + t ≤ n), ord (tmer s t y hy) ≤ ord (tmer s t z hz))
    (hlt : ∀ z (hz : z + t ≤ n), z < y → ord (tmer s t y hy) < ord (tmer s t z hz)) :
    minimizerPos ord s = y := by
  obtain ⟨h, hmin, -⟩ := minimizerPos_spec ord s (by omega)
  have h1 : minimizerPos ord s ≤ y := Nat.sInf_le ⟨hy, hle⟩
  rcases h1.lt_or_eq with h2 | h2
  · exact absurd (hmin y hy) (not_le.mpr (hlt _ h h2))
  · exact h2

private theorem tmer_firstWindow {w k t : ℕ} (c : Fin (w + k) → α) (x : ℕ) (h : x + t ≤ w + k - 1) :
    tmer (firstWindow c) t x h = tmer c t x (by omega) := rfl

private theorem tmer_secondWindow {w k t : ℕ} (c : Fin (w + k) → α) (x : ℕ)
    (h : x + 1 + t ≤ w + k) :
    tmer (secondWindow c) t x (by omega) = tmer c t (x + 1) h := by
  funext j
  simp only [tmer, secondWindow]
  congr 1
  ext
  simp only
  omega

/-! ### Density of forward schemes -/

private theorem card_image_range (a : ℕ → ℕ) (m : ℕ) (ha : ∀ i < m, a i ≤ a (i + 1)) :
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

private def ctxEmb {w k m : ℕ} (i : ℕ) (hi : i < m) : Fin (w + k) ↪ Fin (m + (w + k - 1)) :=
  ⟨fun j => ⟨i + j, by have := j.2; omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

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

private theorem uniformProb_eq_expect [Fintype α] [Nonempty α] (n : ℕ) (P : (Fin n → α) → Prop)
    [DecidablePred P] : uniformProb n P = 𝔼 c : Fin n → α, (if P c then (1 : ℝ) else 0) := by
  rw [uniformProb, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_boole,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
  norm_cast

private theorem selPos_of_le {w k m : ℕ} (f : (Fin (w + k - 1) → α) → Fin w)
    (s : Fin (m + (w + k - 1)) → α) (i : ℕ) (h : i ≤ m) :
    selPos f s i = i + f (window s i h) := by
  simp [selPos, h]

private theorem window_eq_first {w k m : ℕ} (s : Fin (m + (w + k - 1)) → α) (i : ℕ)
    (hi : i < m) :
    window s i hi.le = firstWindow (s ∘ ctxEmb (w := w) (k := k) i hi) := rfl

private theorem window_eq_second {w k m : ℕ} (s : Fin (m + (w + k - 1)) → α) (i : ℕ)
    (hi : i < m) :
    window s (i + 1) hi = secondWindow (s ∘ ctxEmb (w := w) (k := k) i hi) := by
  funext j
  change s ⟨i + 1 + j, _⟩ = s ⟨i + (j + 1 : ℕ), _⟩
  congr 1
  ext
  simp only
  omega

/-- **Density of a forward scheme.** For a finite nonempty alphabet and a forward
sampling scheme `f` (with `w + k - 1` characters per window), the density of `f` exists and equals
the probability that the two windows of a uniformly random context of `w + k` characters select
different `k`-mers.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, proof of Theorem 1 ("we can compute its density as
the probability that a different `k`-mer is sampled from `W` and `W'`").
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem IsForward.hasDensity [Fintype α] [Nonempty α] {w k : ℕ}
    {f : (Fin (w + k - 1) → α) → Fin w} (hf : IsForward f) :
    HasDensity f (uniformProb (w + k) (Charged f)) := by
  classical
  have hform : ∀ m : ℕ, expectedDensity f m =
      (1 + m * uniformProb (w + k) (Charged f)) / ((m : ℝ) + w) := by
    intro m
    have hcount : ∀ s : Fin (m + (w + k - 1)) → α, particularDensity f s =
        (1 + ∑ i : Fin m, (if Charged f (s ∘ ctxEmb (w := w) (k := k) i i.2) then (1 : ℝ) else 0))
          / ((m : ℝ) + w) := by
      intro s
      have hstep : ∀ i (hi : i < m), (selPos f s i ≠ selPos f s (i + 1) ↔
          Charged f (s ∘ ctxEmb (w := w) (k := k) i hi)) := by
        intro i hi
        rw [selPos_of_le f s i hi.le, selPos_of_le f s (i + 1) hi, window_eq_first s i hi,
          window_eq_second s i hi, Charged]
        omega
      have hmono : ∀ i < m, selPos f s i ≤ selPos f s (i + 1) := by
        intro i hi
        have := hf (s ∘ ctxEmb (w := w) (k := k) i hi)
        rw [selPos_of_le f s i hi.le, selPos_of_le f s (i + 1) hi, window_eq_first s i hi,
          window_eq_second s i hi]
        omega
      rw [particularDensity, card_image_range _ m hmono, Finset.card_filter, Finset.sum_range]
      push_cast
      congr 2
      exact Finset.sum_congr rfl (fun i _ => if_congr (hstep i i.2) rfl rfl)
    have hj : ∀ j : Fin m, (𝔼 s : Fin (m + (w + k - 1)) → α,
        if Charged f (s ∘ ctxEmb (w := w) (k := k) j j.2) then (1 : ℝ) else 0) =
        uniformProb (w + k) (Charged f) := by
      intro j
      rw [uniformProb_eq_expect]
      exact expect_comp_emb (ctxEmb (w := w) (k := k) j j.2)
        (fun c => if Charged f c then (1 : ℝ) else 0)
    rw [expectedDensity, Finset.expect_congr rfl (fun s _ => hcount s), ← Finset.expect_div,
      Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, Finset.expect_sum_comm,
      Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  unfold HasDensity
  rw [show expectedDensity f = fun m : ℕ => (1 + m * uniformProb (w + k) (Charged f)) /
    ((m : ℝ) + w) from funext hform]
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + w)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (w : ℝ))))
  have h2 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (w : ℝ)
  have : (fun m : ℕ => (1 + m * uniformProb (w + k) (Charged f)) / ((m : ℝ) + w)) =
      fun m : ℕ => ((m : ℝ) + w)⁻¹ +
        uniformProb (w + k) (Charged f) * ((m : ℝ) / ((m : ℝ) + w)) := by
    funext m
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · have : (0 : ℝ) < m := by exact_mod_cast hm
        field_simp
    · have : (0 : ℝ) < m + w := by positivity
      field_simp
  rw [this]
  simpa using h1.add (h2.const_mul (uniformProb (w + k) (Charged f)))

/-! ### The mod-minimizer -/

private theorem pred_mod_of_ne {y w : ℕ} (hw : 0 < w) (hy : 0 < y) (h : y % w ≠ 0) :
    (y - 1) % w + 1 = y % w := by
  have h1 : y % w = ((y - 1) % w + 1 % w) % w := by
    conv_lhs => rw [show y = (y - 1) + 1 by omega]
    exact Nat.add_mod _ _ _
  have hr := Nat.mod_lt (y - 1) hw
  rcases Nat.lt_or_ge 1 w with hw1 | hw1
  · rw [Nat.mod_eq_of_lt hw1] at h1
    rcases Nat.lt_or_ge ((y - 1) % w + 1) w with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · have h3 : (y - 1) % w + 1 = w := by omega
      rw [h3, Nat.mod_self] at h1
      exact absurd h1 h
  · have hw' : w = 1 := by omega
    subst hw'
    exact absurd (Nat.mod_one y) h

private theorem pred_mod_of_eq {y w : ℕ} (hw : 0 < w) (hy : 0 < y) (h : y % w = 0) :
    (y - 1) % w + 1 = w := by
  have h1 : y % w = ((y - 1) % w + 1 % w) % w := by
    conv_lhs => rw [show y = (y - 1) + 1 by omega]
    exact Nat.add_mod _ _ _
  have hr := Nat.mod_lt (y - 1) hw
  rcases Nat.lt_or_ge 1 w with hw1 | hw1
  · rw [Nat.mod_eq_of_lt hw1] at h1
    rcases Nat.lt_or_ge ((y - 1) % w + 1) w with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · omega
  · have hw' : w = 1 := by omega
    subst hw'
    rw [Nat.mod_one]

private theorem tmer_congr {n t x x' : ℕ} (s : Fin n → α) (h : x = x') (hx : x + t ≤ n)
    (hx' : x' + t ≤ n) : tmer s t x hx = tmer s t x' hx' := by
  subst h
  rfl

private theorem minimizerPos_windows {w k t : ℕ} (ord : (Fin t → α) → ℝ) (c : Fin (w + k) → α)
    (htwk : t < w + k) :
    minimizerPos ord c + t ≤ w + k ∧
      (minimizerPos ord c + t < w + k → minimizerPos ord (firstWindow c) = minimizerPos ord c) ∧
      (0 < minimizerPos ord c →
        minimizerPos ord (secondWindow c) = minimizerPos ord c - 1) := by
  obtain ⟨hy, hle, hlt⟩ := minimizerPos_spec ord c htwk.le
  refine ⟨hy, fun h => ?_, fun h => ?_⟩
  · exact minimizerPos_eq ord (firstWindow c) _ (by omega)
      (fun z hz => by rw [tmer_firstWindow, tmer_firstWindow]; exact hle z _)
      (fun z hz hz' => by rw [tmer_firstWindow, tmer_firstWindow]; exact hlt z _ hz')
  · refine minimizerPos_eq ord (secondWindow c) _ (by omega) (fun z hz => ?_) (fun z hz hz' => ?_)
    · rw [tmer_secondWindow c _ (by omega), tmer_secondWindow c _ (by omega),
        tmer_congr c (show minimizerPos ord c - 1 + 1 = minimizerPos ord c by omega) _ hy]
      exact hle _ _
    · rw [tmer_secondWindow c _ (by omega), tmer_secondWindow c _ (by omega),
        tmer_congr c (show minimizerPos ord c - 1 + 1 = minimizerPos ord c by omega) _ hy]
      exact hlt _ _ (by omega)

/-- **Consecutive windows of the mod-minimizer.** For `w ≥ 1`, `t ≤ k`,
`t ≡ k (mod w)`, an order `ord` on `t`-mers and a context `c` of `w + k` characters with windows
`W` and `W'`, the mod-minimizer satisfies `f W ≤ f W' + 1`, and the two windows select different
`k`-mers exactly when the leftmost smallest `t`-mer of `c` starts at a position `y` with
`y ≡ 0 (mod w)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, proof of Theorem 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem modMinimizer_window_step {w k t : ℕ} (hw : 0 < w) (htk : t ≤ k)
    (hmod : t % w = k % w) (ord : (Fin t → α) → ℝ) (c : Fin (w + k) → α) :
    ((modMinimizer hw ord (firstWindow c) : ℕ) ≤ modMinimizer hw ord (secondWindow c) + 1) ∧
      (Charged (modMinimizer hw ord) c ↔ minimizerPos ord c % w = 0) := by
  obtain ⟨hy, hx, hx'⟩ := minimizerPos_windows ord c (by omega)
  have hN : (w + k - t) % w = 0 := by
    rw [show w + k - t = w + (k - t) by omega, Nat.add_mod_left]
    exact Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
  simp only [Charged, modMinimizer, Fin.val_mk]
  have hxlt := Nat.mod_lt (minimizerPos ord (firstWindow c)) hw
  by_cases hyw : minimizerPos ord c % w = 0
  · rcases Nat.eq_zero_or_pos (minimizerPos ord c) with h0 | hpos
    · rw [hx (by omega), h0]
      simp
    · rw [hx' hpos, pred_mod_of_eq hw hpos hyw]
      exact ⟨by omega, ⟨fun _ => hyw, fun _ => by omega⟩⟩
  · have hpos : 0 < minimizerPos ord c := by
      rcases Nat.eq_zero_or_pos (minimizerPos ord c) with h | h
      · simp [h] at hyw
      · exact h
    have hlt : minimizerPos ord c + t < w + k := by
      by_contra hc
      have : minimizerPos ord c = w + k - t := by omega
      rw [this] at hyw
      exact hyw hN
    rw [hx hlt, hx' hpos, pred_mod_of_ne hw hpos hyw]
    exact ⟨le_rfl, ⟨fun h => absurd rfl h, fun h => absurd h hyw⟩⟩

/-- **The mod-minimizer is forward.** For `w ≥ 1`, `t ≤ k`, `t ≡ k (mod w)` and any
order `ord` on `t`-mers, the mod-minimizer is a forward scheme.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, proof of Theorem 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem isForward_modMinimizer {w k t : ℕ} (hw : 0 < w) (htk : t ≤ k)
    (hmod : t % w = k % w) (ord : (Fin t → α) → ℝ) : IsForward (modMinimizer (k := k) hw ord) :=
  fun c => (modMinimizer_window_step hw htk hmod ord c).1

/-- **Density of the mod-minimizer for `t ≡ k (mod w)`.** For a finite nonempty
alphabet, `w ≥ 1`, `t ≤ k`, `t ≡ k (mod w)` and any order `ord` on `t`-mers, the mod-minimizer
has as density the probability that the leftmost smallest `t`-mer of a uniformly random context of
`w + k` characters starts at a position `y` with `y ≡ 0 (mod w)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Theorem 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem hasDensity_modMinimizer_of_mod [Fintype α] [Nonempty α] {w k t : ℕ} (hw : 0 < w)
    (htk : t ≤ k) (hmod : t % w = k % w) (ord : (Fin t → α) → ℝ) :
    HasDensity (modMinimizer (k := k) hw ord)
      (uniformProb (w + k) fun c => minimizerPos ord c % w = 0) := by
  have h := (isForward_modMinimizer hw htk hmod ord).hasDensity
  have heq : uniformProb (w + k) (Charged (modMinimizer (k := k) hw ord)) =
      uniformProb (w + k) (fun c => minimizerPos ord c % w = 0) := by
    unfold uniformProb
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun c => (modMinimizer_window_step hw htk hmod ord c).2))]
  rwa [heq] at h

/-- **Density of the mod-minimizer via its anchor.** For a finite nonempty alphabet,
`w ≥ 1`, `r ≤ k`, `t = r + ((k - r) mod w)` and any order `ord` on `t`-mers, the mod-minimizer,
the extended mod-minimizer whose anchor selects the leftmost smallest `t`-mer under `ord`, has as
density the probability that, in a uniformly random context of `w + k` characters (which holds
`w + k - t + 1` `t`-mers), the leftmost smallest `t`-mer starts at a position `y` with
`y ≡ 0 (mod w)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", Theorem 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem hasDensity_modMinimizer [Fintype α] [Nonempty α] {w k r t : ℕ} (hw : 0 < w)
    (hrk : r ≤ k) (ht : t = r + (k - r) % w) (ord : (Fin t → α) → ℝ) :
    HasDensity (modMinimizer (k := k) hw ord)
      (uniformProb (w + k) fun c => minimizerPos ord c % w = 0) := by
  have htk : t ≤ k := by have := Nat.mod_le (k - r) w; omega
  have hkt : k - t = w * ((k - r) / w) := by
    have hd := Nat.mod_add_div (k - r) w
    generalize w * ((k - r) / w) = q at hd ⊢
    omega
  have hmod : t % w = k % w := by
    have hk : k = t + w * ((k - r) / w) := by omega
    rw [hk, Nat.add_mul_mod_self_left]
  exact hasDensity_modMinimizer_of_mod hw htk hmod ord

@[expose] public section

/-- **Extended mod-minimizer.** For `w ≥ 1` and an anchor scheme `A`, a map from windows
of `w + k - 1` characters to the starts `{0, …, w + k - t - 1}` of their `t`-mers, it selects in a
window `W` the `k`-mer starting at `A W mod w`. The source takes `t = r + ((k - r) mod w)` with
`r ≤ k`; the definition accepts any `t`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", Algorithm 4.
https://doi.org/10.1186/s13015-025-00270-0 -/
def extModMinimizer {w k t : ℕ} (hw : 0 < w) (A : (Fin (w + k - 1) → α) → Fin (w + k - t)) :
    (Fin (w + k - 1) → α) → Fin w :=
  fun W => ⟨(A W : ℕ) % w, Nat.mod_lt _ hw⟩

/-- **Minimizer anchor.** For `t < w + k` and an order `ord` on `t`-mers, the anchor
scheme sending a window `W` of `w + k - 1` characters to `minimizerPos ord W`, the start of its
leftmost smallest `t`-mer, as an element of `Fin (w + k - t)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer" (anchor of length `t`).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def minimizerAnchor {w k t : ℕ} (htk : t < w + k) (ord : (Fin t → α) → ℝ) :
    (Fin (w + k - 1) → α) → Fin (w + k - t) :=
  fun W => ⟨minimizerPos ord W, by
    obtain ⟨h, -⟩ := minimizerPos_spec ord W (by omega)
    omega⟩

/-- **Repeated `t`-mer.** A string `s` of length `n` has a repeated `t`-mer when there
are starts `x ≠ y` with `x + t ≤ n` and `y + t ≤ n` such that `s[x..x+t) = s[y..y+t)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Lemma 1 (two identical `t`-mers in a window).
https://doi.org/10.1186/s13015-025-00270-0 -/
def HasRepeatedTmer {n : ℕ} (s : Fin n → α) (t : ℕ) : Prop :=
  ∃ x y : ℕ, ∃ (hx : x + t ≤ n) (hy : y + t ≤ n), x ≠ y ∧ tmer s t x hx = tmer s t y hy

end

/-- **The mod-minimizer is an extended mod-minimizer.** For `w ≥ 1`,
`t < w + k` and an order `ord` on `t`-mers, the mod-minimizer equals the extended mod-minimizer
whose anchor is `minimizerAnchor` for `ord`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", Algorithm 4.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem modMinimizer_eq_extModMinimizer {w k t : ℕ} (hw : 0 < w) (htk : t < w + k)
    (ord : (Fin t → α) → ℝ) :
    modMinimizer (k := k) hw ord = extModMinimizer hw (minimizerAnchor htk ord) := rfl

/-! ### Lemma 1 -/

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
    Nat.card {s : Fin n → α // HasRepeatedTmer s t} ≤
      (n + 1 - t) ^ 2 * Fintype.card α ^ (n - t) := by
  classical
  let P : Finset (ℕ × ℕ) := ((range (n + 1 - t)) ×ˢ (range (n + 1 - t))).filter
    (fun p => p.1 < p.2)
  let Q : ℕ × ℕ → Finset (Fin n → α) := fun p =>
    univ.filter fun s => ∀ j : Fin t, ∀ h₁ h₂, s ⟨p.1 + j, h₁⟩ = s ⟨p.2 + j, h₂⟩
  have hsub : (univ.filter fun s : Fin n → α => HasRepeatedTmer s t) ⊆ P.biUnion Q := by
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
  calc (univ.filter fun s : Fin n → α => HasRepeatedTmer s t).card
      ≤ (P.biUnion Q).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (Q p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, Fintype.card α ^ (n - t) := Finset.sum_le_sum hQ
    _ = P.card * Fintype.card α ^ (n - t) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1 - t) ^ 2 * Fintype.card α ^ (n - t) := Nat.mul_le_mul_right _ hP

/-- **Union bound for repeated `t`-mers.** For a finite nonempty alphabet of
size `σ` and lengths `n`, `t`, the probability that a uniformly random string of length `n` has a
repeated `t`-mer is at most `(n + 1 - t)² / σ ^ t`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Lemma 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem uniformProb_hasRepeatedTmer_le [Fintype α] [Nonempty α] (n t : ℕ) :
    uniformProb n (fun s : Fin n → α => HasRepeatedTmer s t) ≤
      ((n + 1 - t : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ t := by
  have hσ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hc := card_repeated_le (α := α) n t
  unfold uniformProb
  rcases Nat.lt_or_ge n t with hnt | htn
  · have h0 : n + 1 - t = 0 := by omega
    rw [h0] at hc ⊢
    simp at hc
    simp [hc]
  · have hc' : (Nat.card {s : Fin n → α // HasRepeatedTmer s t} : ℝ) ≤
        ((n + 1 - t : ℕ) : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (n - t) := by exact_mod_cast hc
    have hsplit : (Fintype.card α : ℝ) ^ n =
        (Fintype.card α : ℝ) ^ (n - t) * (Fintype.card α : ℝ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htn]
    rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (Nat.card {s : Fin n → α // HasRepeatedTmer s t} : ℝ) * (Fintype.card α : ℝ) ^ t
        ≤ ((n + 1 - t : ℕ) : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (n - t) *
          (Fintype.card α : ℝ) ^ t := by gcongr
      _ = _ := by ring

/-- **Repeated `t`-mers for long anchors.** For an alphabet of size
`σ ≥ 2`, `ε > 0`, a length `n ≥ 1` and `t > (3 + ε) log_σ n`, the probability that a uniformly
random string of length `n` has a repeated `t`-mer is at most `n ^ (-(1 + ε))`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Lemma 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem uniformProb_hasRepeatedTmer_le_rpow [Fintype α] (hσ : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε : 0 < ε) {n t : ℕ} (hn : 1 ≤ n)
    (ht : (3 + ε) * Real.logb (Fintype.card α) n < t) :
    uniformProb n (fun s : Fin n → α => HasRepeatedTmer s t) ≤ (n : ℝ) ^ (-(1 + ε)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hσ1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) < Fintype.card α := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb (Fintype.card α) n :=
    Real.logb_nonneg hσ1 (by exact_mod_cast hn)
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht
    exact_mod_cast this
  have hM : ((n + 1 - t : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n + 1 - t ≤ n)
  have hpow : (n : ℝ) ^ (3 + ε) < (Fintype.card α : ℝ) ^ t := by
    have h1 : (Fintype.card α : ℝ) ^ ((3 + ε) * Real.logb (Fintype.card α) n) <
        (Fintype.card α : ℝ) ^ (t : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hσ1 ht
    rw [mul_comm, Real.rpow_mul hσ0.le, Real.rpow_logb hσ0 hσ1.ne' hn0,
      Real.rpow_natCast] at h1
    exact h1
  have hn3 : (0 : ℝ) < (n : ℝ) ^ (3 + ε) := Real.rpow_pos_of_pos hn0 _
  calc uniformProb n (fun s : Fin n → α => HasRepeatedTmer s t)
      ≤ ((n + 1 - t : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ t :=
        uniformProb_hasRepeatedTmer_le n t
    _ ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ (3 + ε) := by
        gcongr
    _ = (n : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hn0]
        norm_num
        ring_nf

/-- **Unique anchors in a window.** For an alphabet of size `σ ≥ 2` and
`ε > 0`, the probability that a uniformly random window of `w + k - 1` characters, which holds
`w + k - t` `t`-mers, contains two identical `t`-mers is `o(1 / (w + k - 1))` when
`t > (3 + ε) log_σ (w + k - 1)`: for every `δ > 0` there is `L₀` such that it is at most
`δ / (w + k - 1)` for all `w`, `k`, `t` with `w + k - 1 ≥ L₀` and
`t > (3 + ε) log_σ (w + k - 1)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", Lemma 1.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem hasRepeatedTmer_window_littleO [Fintype α] (hσ : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ δ > 0, ∃ L₀ : ℕ, ∀ w k t : ℕ, L₀ ≤ w + k - 1 →
      (3 + ε) * Real.logb (Fintype.card α) (w + k - 1 : ℕ) < t →
      uniformProb (w + k - 1) (fun W : Fin (w + k - 1) → α => HasRepeatedTmer W t) ≤
        δ / ((w + k - 1 : ℕ) : ℝ) := by
  intro δ hδ
  have hlim : Tendsto (fun L : ℕ => (L : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max L₀ 1, fun w k t hL ht => ?_⟩
  have hL1 : 1 ≤ w + k - 1 := le_of_max_le_right hL
  have hL0 : (0 : ℝ) < ((w + k - 1 : ℕ) : ℝ) := by exact_mod_cast hL1
  calc uniformProb (w + k - 1) (fun W : Fin (w + k - 1) → α => HasRepeatedTmer W t)
      ≤ ((w + k - 1 : ℕ) : ℝ) ^ (-(1 + ε)) :=
        uniformProb_hasRepeatedTmer_le_rpow hσ hε hL1 ht
    _ = ((w + k - 1 : ℕ) : ℝ) ^ (-ε) / ((w + k - 1 : ℕ) : ℝ) := by
        rw [show -(1 + ε) = -ε + (-1 : ℝ) by ring, Real.rpow_add hL0, Real.rpow_neg_one,
          div_eq_mul_inv]
    _ ≤ δ / ((w + k - 1 : ℕ) : ℝ) := by
        gcongr
        exact (hL₀ _ (le_of_max_le_left hL)).le

/-! ### Theorem 2 -/

@[expose] public section

/-- **Order on `t`-mers from a permutation.** Let `e : (Fin t → α) ≃ Fin (σ ^ t)` be the
enumeration `Fintype.equivFin`. For a permutation `π` of the `t`-mers, `randomOrder π` sends a
`t`-mer `x` to the real number `e (π x)`. A uniformly random `π` among the `(σ ^ t)!`
permutations gives the uniformly random order of the random minimizer.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (random orders) and Theorem
2 (random minimizer).
https://doi.org/10.1186/s13015-025-00270-0 -/
noncomputable def randomOrder [Fintype α] [DecidableEq α] {t : ℕ} (π : Equiv.Perm (Fin t → α)) :
    (Fin t → α) → ℝ :=
  fun x => ((Fintype.equivFin (Fin t → α) (π x) : ℕ) : ℝ)

/-- **Density of a uniformly drawn scheme.** For schemes `F i` indexed by a finite type
`ι`, with `i` drawn uniformly, the family has density `d` when the average over `i` of the
expected particular density of `F i` on a uniformly random string of length `m + (w + k - 1)`
tends to `d` as `m → ∞`. Over an empty `ι` Lean's average `𝔼` is `0`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (density) and Theorem 2.
https://doi.org/10.1186/s13015-025-00270-0 -/
def HasRandomDensity [Fintype α] {ι : Type*} [Fintype ι] {w k : ℕ}
    (F : ι → (Fin (w + k - 1) → α) → Fin w) (d : ℝ) : Prop :=
  Tendsto (fun m => 𝔼 i, expectedDensity (F i) m) atTop (𝓝 d)

end

private theorem randomOrder_injective [Fintype α] [DecidableEq α] {t : ℕ}
    (π : Equiv.Perm (Fin t → α)) : Function.Injective (randomOrder π) := by
  intro x y h
  simp only [randomOrder, Nat.cast_inj] at h
  exact π.injective ((Fintype.equivFin _).injective (Fin.ext h))

private theorem minimizerPos_eq_iff_of_inj {n t : ℕ} (ord : (Fin t → α) → ℝ)
    (hord : Function.Injective ord) (s : Fin n → α) (hs : ¬ HasRepeatedTmer s t) (p : ℕ)
    (hp : p + t ≤ n) :
    minimizerPos ord s = p ↔
      ∀ z (hz : z + t ≤ n), z ≠ p → ord (tmer s t p hp) < ord (tmer s t z hz) := by
  constructor
  · rintro rfl z hz hzp
    obtain ⟨h, hle, hlt⟩ := minimizerPos_spec ord s (by omega)
    rcases Nat.lt_or_gt_of_ne hzp with h1 | h1
    · exact hlt z hz h1
    · exact lt_of_le_of_ne (hle z hz) (fun heq => hs ⟨_, z, h, hz, hzp.symm, hord heq⟩)
  · intro H
    refine minimizerPos_eq ord s p hp (fun z hz => ?_) (fun z hz hzp => H z hz hzp.ne)
    by_cases hzp : z = p
    · exact le_of_eq (congrArg ord (tmer_congr s hzp.symm hp hz))
    · exact (H z hz hzp).le

private theorem card_pos_eq_le [Fintype α] [DecidableEq α] {n t : ℕ} (s : Fin n → α)
    (hs : ¬ HasRepeatedTmer s t) {p p' : ℕ} (hp : p + t ≤ n) (hp' : p' + t ≤ n) :
    (univ.filter fun π : Equiv.Perm (Fin t → α) => minimizerPos (randomOrder π) s = p).card ≤
      (univ.filter fun π : Equiv.Perm (Fin t → α) => minimizerPos (randomOrder π) s = p').card := by
  by_cases hpp : p = p'
  · subst hpp
    exact le_rfl
  set τ := Equiv.swap (tmer s t p hp) (tmer s t p' hp') with hτ
  have hdist : ∀ z (hz : z + t ≤ n) q (hq : q + t ≤ n), z ≠ q → tmer s t z hz ≠ tmer s t q hq :=
    fun z hz q hq hzq h => hs ⟨z, q, hz, hq, hzq, h⟩
  refine Finset.card_le_card_of_injOn (fun π => τ.trans π) ?_ ?_
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    rw [minimizerPos_eq_iff_of_inj _ (randomOrder_injective _) s hs p hp] at hπ
    rw [minimizerPos_eq_iff_of_inj _ (randomOrder_injective _) s hs p' hp']
    intro z hz hzp'
    have h1 : randomOrder (τ.trans π) (tmer s t p' hp') = randomOrder π (tmer s t p hp) := by
      simp only [randomOrder, Equiv.trans_apply, hτ, Equiv.swap_apply_right]
    rw [h1]
    by_cases hzp : z = p
    · have h2 : randomOrder (τ.trans π) (tmer s t z hz) = randomOrder π (tmer s t p' hp') := by
        rw [tmer_congr s hzp hz hp]
        simp only [randomOrder, Equiv.trans_apply, hτ, Equiv.swap_apply_left]
      rw [h2]
      exact hπ p' hp' (Ne.symm hpp)
    · have h2 : randomOrder (τ.trans π) (tmer s t z hz) = randomOrder π (tmer s t z hz) := by
        simp only [randomOrder, Equiv.trans_apply, hτ]
        rw [Equiv.swap_apply_of_ne_of_ne (hdist z hz p hp hzp) (hdist z hz p' hp' hzp')]
      rw [h2]
      exact hπ z hz hzp
  · intro π _ π' _ h
    refine Equiv.ext (fun x => ?_)
    have := congrArg (fun σ : Equiv.Perm (Fin t → α) => σ (τ x)) h
    simpa [hτ, Equiv.swap_apply_self] using this

private theorem expect_minimizerPos [Fintype α] [DecidableEq α] {n t : ℕ} (htn : t ≤ n)
    (s : Fin n → α) (hs : ¬ HasRepeatedTmer s t) (Q : ℕ → Prop) [DecidablePred Q] :
    𝔼 π : Equiv.Perm (Fin t → α), (if Q (minimizerPos (randomOrder π) s) then (1 : ℝ) else 0) =
      ((range (n + 1 - t)).filter Q).card / ((n + 1 - t : ℕ) : ℝ) := by
  have hM : 0 < n + 1 - t := by omega
  have hposlt : ∀ π : Equiv.Perm (Fin t → α), minimizerPos (randomOrder π) s < n + 1 - t := by
    intro π
    obtain ⟨h, -⟩ := minimizerPos_spec (randomOrder π) s htn
    omega
  set C : ℕ → ℝ := fun p => ((univ.filter fun π : Equiv.Perm (Fin t → α) =>
    minimizerPos (randomOrder π) s = p).card : ℝ) with hCdef
  have hC : ∀ p < n + 1 - t, C p = C 0 := by
    intro p hp
    simp only [hCdef]
    exact_mod_cast le_antisymm (card_pos_eq_le s hs (by omega) (by omega))
      (card_pos_eq_le s hs (by omega) (by omega))
  have hsplit : ∀ g : ℕ → ℝ, ∑ π : Equiv.Perm (Fin t → α), g (minimizerPos (randomOrder π) s) =
      C 0 * ∑ p ∈ range (n + 1 - t), g p := by
    intro g
    calc ∑ π : Equiv.Perm (Fin t → α), g (minimizerPos (randomOrder π) s)
        = ∑ π : Equiv.Perm (Fin t → α), ∑ p ∈ range (n + 1 - t),
            (if minimizerPos (randomOrder π) s = p then g p else 0) := by
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (hposlt π))]
      _ = ∑ p ∈ range (n + 1 - t), ∑ π : Equiv.Perm (Fin t → α),
            (if minimizerPos (randomOrder π) s = p then g p else 0) := Finset.sum_comm
      _ = ∑ p ∈ range (n + 1 - t), C p * g p := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = C 0 * ∑ p ∈ range (n + 1 - t), g p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p hp => by rw [hC p (Finset.mem_range.mp hp)])
  have htot : (Fintype.card (Equiv.Perm (Fin t → α)) : ℝ) = C 0 * ((n + 1 - t : ℕ) : ℝ) := by
    have := hsplit (fun _ => 1)
    simpa [Finset.card_univ] using this
  have hC0 : 0 < C 0 := by
    have h0 : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin t → α)) := by
      exact_mod_cast Fintype.card_pos
    rw [htot] at h0
    have hM' : (0 : ℝ) < ((n + 1 - t : ℕ) : ℝ) := by exact_mod_cast hM
    exact pos_of_mul_pos_left h0 hM'.le
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hsplit (fun p => if Q p then 1 else 0),
    htot, Finset.sum_boole]
  have hM' : (0 : ℝ) < ((n + 1 - t : ℕ) : ℝ) := by exact_mod_cast hM
  field_simp

private theorem card_filter_mod_eq_zero {N w : ℕ} (hw : 0 < w) (hN : N % w = 0) :
    ((range (N + 1)).filter (fun p => p % w = 0)).card = N / w + 1 := by
  have h2 : w * (N / w) = N := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hN)
  have : (range (N + 1)).filter (fun p => p % w = 0) =
      (range (N / w + 1)).image (fun j => w * j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxw⟩
      refine ⟨x / w, ?_, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hxw)⟩
      have := Nat.div_le_div_right (c := w) (show x ≤ N by omega)
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, Nat.mul_mod_right w j⟩
      have : w * j ≤ w * (N / w) := Nat.mul_le_mul_left w (by omega)
      omega
  rw [this, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hw h),
    Finset.card_range]

private theorem randomModMinimizer_core [Fintype α] [DecidableEq α] [Nonempty α] {w k t : ℕ}
    (hw : 0 < w) (htk : t ≤ k) (hmod : t % w = k % w) :
    HasRandomDensity (fun π : Equiv.Perm (Fin t → α) => modMinimizer (k := k) hw (randomOrder π))
        (𝔼 π : Equiv.Perm (Fin t → α),
          uniformProb (w + k) fun c => minimizerPos (randomOrder π) c % w = 0) ∧
      |(𝔼 π : Equiv.Perm (Fin t → α),
          uniformProb (w + k) fun c => minimizerPos (randomOrder π) c % w = 0) -
        (2 + ((k - t : ℕ) : ℝ) / w) / (((w + k - t : ℕ) : ℝ) + 1)| ≤
      uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c t) := by
  classical
  constructor
  · unfold HasRandomDensity
    simp only [Finset.expect_eq_sum_div_card]
    exact (tendsto_finsetSum _ (fun π _ =>
      hasDensity_modMinimizer_of_mod hw htk hmod (randomOrder π))).div_const _
  set q₀ : ℝ := ((range (w + k + 1 - t)).filter (fun p => p % w = 0)).card /
    ((w + k + 1 - t : ℕ) : ℝ) with hq₀
  have hN : (w + k - t) % w = 0 := by
    rw [show w + k - t = w + (k - t) by omega, Nat.add_mod_left]
    exact Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
  have hq₀f : q₀ = (2 + ((k - t : ℕ) : ℝ) / w) / (((w + k - t : ℕ) : ℝ) + 1) := by
    rw [hq₀, show w + k + 1 - t = (w + k - t) + 1 by omega, card_filter_mod_eq_zero hw hN]
    have hdvd : w ∣ w + k - t := Nat.dvd_of_mod_eq_zero hN
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_div hdvd hw', Nat.cast_add, Nat.cast_one,
      show w + k - t = w + (k - t) by omega]
    push_cast
    field_simp
    ring
  have hq₀le : q₀ ≤ 1 := by
    rw [hq₀]
    have hM : (0 : ℝ) < ((w + k + 1 - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < w + k + 1 - t)
    rw [div_le_one hM]
    have := Finset.card_filter_le (range (w + k + 1 - t)) (fun p => p % w = 0)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hq₀nn : 0 ≤ q₀ := by rw [hq₀]; positivity
  rw [← hq₀f]
  simp only [uniformProb_eq_expect]
  rw [Finset.expect_comm]
  set X : (Fin (w + k) → α) → ℝ := fun c => 𝔼 π : Equiv.Perm (Fin t → α),
    (if minimizerPos (randomOrder π) c % w = 0 then (1 : ℝ) else 0) with hX
  have hXq : ∀ c, |X c - q₀| ≤ if HasRepeatedTmer c t then 1 else 0 := by
    intro c
    by_cases hc : HasRepeatedTmer c t
    · rw [ite_eq_left hc]
      have h0 : 0 ≤ X c := Finset.expect_nonneg (fun π _ => by split_ifs <;> norm_num)
      have h1 : X c ≤ 1 := by
        calc X c ≤ 𝔼 _π : Equiv.Perm (Fin t → α), (1 : ℝ) :=
              Finset.expect_le_expect (fun π _ => by split_ifs <;> norm_num)
          _ = 1 := Finset.expect_const Finset.univ_nonempty _
      rw [abs_le]
      constructor <;> linarith
    · rw [ite_eq_right hc]
      have := expect_minimizerPos (α := α) (n := w + k) (t := t) (by omega) c hc
        (fun p => p % w = 0)
      simp only [hX, this, hq₀, sub_self, abs_zero, le_refl]
  have hsub : (𝔼 c : Fin (w + k) → α, X c) - q₀ = 𝔼 c : Fin (w + k) → α, (X c - q₀) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  change |(𝔼 c : Fin (w + k) → α, X c) - q₀| ≤ _
  rw [hsub, abs_le]
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect (fun c _ => by have := hXq c; rw [abs_le] at this; linarith)
  · exact Finset.expect_le_expect (fun c _ => by have := hXq c; rw [abs_le] at this; linarith)

private theorem card_pow_bound [Fintype α] (hσ : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 < ε)
    {n t : ℕ} (hn : 1 ≤ n) (ht : (3 + ε) * Real.logb (Fintype.card α) n < t) :
    (n : ℝ) ^ (3 + ε) < (Fintype.card α : ℝ) ^ t ∧ 1 ≤ t := by
  have hσ1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) < Fintype.card α := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb (Fintype.card α) n := Real.logb_nonneg hσ1 (by exact_mod_cast hn)
  refine ⟨?_, ?_⟩
  · have h1 : (Fintype.card α : ℝ) ^ ((3 + ε) * Real.logb (Fintype.card α) n) <
        (Fintype.card α : ℝ) ^ (t : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hσ1 ht
    rw [mul_comm, Real.rpow_mul hσ0.le, Real.rpow_logb hσ0 hσ1.ne' hn0,
      Real.rpow_natCast] at h1
    exact h1
  · have : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht
    exact_mod_cast this

/-- **Closed form for the density of the random mod-minimizer.** For an alphabet of
size `σ ≥ 2` and `ε > 0`, the random mod-minimizer (the mod-minimizer for a uniformly random order
on `t`-mers) has density `(2 + (k - t) / w) / (w + k - t + 1) + o(1 / (w + k - 1))` when `w ≥ 1`,
`t ≤ k`, `t ≡ k (mod w)` and `t > (3 + ε) log_σ (w + k - 1)`: for every `δ > 0` there is `L₀` such
that for all such `w`, `k`, `t` with `w + k - 1 ≥ L₀` it has a density `d` with
`|d - (2 + (k - t) / w) / (w + k - t + 1)| ≤ δ / (w + k - 1)`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", Theorem 2.
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem randomModMinimizer_density [Fintype α] [DecidableEq α] (hσ : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ δ > 0, ∃ L₀ : ℕ, ∀ w k t : ℕ, ∀ hw : 0 < w, t ≤ k → t ≡ k [MOD w] → L₀ ≤ w + k - 1 →
      (3 + ε) * Real.logb (Fintype.card α) (w + k - 1 : ℕ) < t →
      ∃ d, HasRandomDensity
          (fun π : Equiv.Perm (Fin t → α) => modMinimizer (k := k) hw (randomOrder π)) d ∧
        |d - (2 + ((k - t : ℕ) : ℝ) / w) / (((w + k - t : ℕ) : ℝ) + 1)| ≤
          δ / ((w + k - 1 : ℕ) : ℝ) := by
  intro δ hδ
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hlim : Tendsto (fun L : ℕ => 4 * (L : ℝ) ^ (-ε)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul 4
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max L₀ 1, fun w k t hw htk hmod hL ht => ?_⟩
  obtain ⟨hd, hbound⟩ := randomModMinimizer_core (α := α) hw htk hmod
  refine ⟨_, hd, hbound.trans ?_⟩
  have hL1 : 1 ≤ w + k - 1 := le_of_max_le_right hL
  set L : ℕ := w + k - 1 with hLdef
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  obtain ⟨hpow, ht1⟩ := card_pow_bound hσ hε hL1 ht
  have hM : ((w + k + 1 - t : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    exact_mod_cast (by omega : w + k + 1 - t ≤ 2 * L)
  have hL3 : (0 : ℝ) < (L : ℝ) ^ (3 + ε) := Real.rpow_pos_of_pos hL0 _
  calc uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c t)
      ≤ ((w + k + 1 - t : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ t :=
        uniformProb_hasRepeatedTmer_le (w + k) t
    _ ≤ (2 * (L : ℝ)) ^ 2 / (L : ℝ) ^ (3 + ε) := by
        gcongr
    _ = 4 * (L : ℝ) ^ (-ε) / L := by
        rw [mul_pow, ← Real.rpow_two (L : ℝ), mul_div_assoc, mul_div_assoc,
          ← Real.rpow_sub hL0, ← Real.rpow_sub_one hL0.ne',
          show (2 : ℝ) - (3 + ε) = -ε - 1 by ring]
        norm_num
    _ ≤ δ / L := by
        gcongr
        exact (hL₀ _ (le_of_max_le_left hL)).le

/-- **The random mod-minimizer approaches density `1 / w`.** For an alphabet of
size `σ ≥ 2`, `ε > 0` and a fixed `w ≥ 1`, let `k n`, `t n` satisfy `t n ≤ k n`,
`t n ≡ k n (mod w)` and `t n > (3 + ε) log_σ (w + k n - 1)` for every `n`, with `k n - t n → ∞`.
If `d n` is the density of the random mod-minimizer with parameters `w`, `k n`, `t n`, then
`d n → 1 / w`.

Source: R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm",
*Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended
mod-minimizer", Theorem 2 (limit for fixed `w` and `k → ∞`).
https://doi.org/10.1186/s13015-025-00270-0 -/
public theorem randomModMinimizer_density_tendsto [Fintype α] [DecidableEq α]
    (hσ : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 < ε) {w : ℕ} (hw : 0 < w) (k t : ℕ → ℕ)
    (d : ℕ → ℝ) (htk : ∀ n, t n ≤ k n) (hmod : ∀ n, t n ≡ k n [MOD w])
    (hlog : ∀ n, (3 + ε) * Real.logb (Fintype.card α) (w + k n - 1 : ℕ) < t n)
    (hkt : Tendsto (fun n => k n - t n) atTop atTop)
    (hd : ∀ n, HasRandomDensity
      (fun π : Equiv.Perm (Fin (t n) → α) => modMinimizer (k := k n) hw (randomOrder π)) (d n)) :
    Tendsto d atTop (𝓝 (1 / w)) := by
  set F : ℕ → ℝ := fun n =>
    (2 + ((k n - t n : ℕ) : ℝ) / w) / (((w + k n - t n : ℕ) : ℝ) + 1) with hF
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hFlim : Tendsto F atTop (𝓝 (1 / w)) := by
    have hN : Tendsto (fun n => ((k n - t n : ℕ) : ℝ) + (w + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hkt).atTop_add tendsto_const_nhds
    have h0 := (tendsto_inv_atTop_zero.comp hN).const_mul (((w : ℝ) - 1) / w)
    have heq : F = fun n => 1 / (w : ℝ) +
        ((w : ℝ) - 1) / w * (((k n - t n : ℕ) : ℝ) + (w + 1))⁻¹ := by
      funext n
      have hsub : w + k n - t n = w + (k n - t n) := by have := htk n; omega
      simp only [hF, hsub]
      have : (0 : ℝ) < ((k n - t n : ℕ) : ℝ) + (w + 1) := by positivity
      push_cast
      field_simp
      ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := 1 / (w : ℝ))).add h0
  have hdiff : Tendsto (fun n => d n - F n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨L₀, hL₀⟩ := randomModMinimizer_density hσ hε (δ / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hkt.eventually_ge_atTop (L₀ + 1))
    refine ⟨N, fun n hn => ?_⟩
    have hk := hN n hn
    obtain ⟨d', hd', hb⟩ := hL₀ w (k n) (t n) hw (htk n) (hmod n) (by omega) (hlog n)
    have hdd : d n = d' := tendsto_nhds_unique (hd n) hd'
    rw [Real.dist_eq, sub_zero, hdd]
    have hL : (1 : ℝ) ≤ ((w + k n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + k n - 1)
    calc |d' - F n| ≤ δ / 2 / ((w + k n - 1 : ℕ) : ℝ) := hb
      _ ≤ δ / 2 := div_le_self (by positivity) hL
      _ < δ := by linarith
  simpa using hdiff.add hFlim

end Domains.Biology.ComputationalBiology.ModMinimizer

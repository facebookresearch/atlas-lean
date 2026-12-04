/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ForwardSchemeDensity
import CSLibExt.Bioinformatics.Sketching.MinHash
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Charged contexts and the density of random minimizers

Over a finite alphabet `α` of size `σ`, a minimizer with window size `w ≥ 1`, `k`-mer length `k`
and order `ord : (Fin k → α) → ℝ` on `k`-mers selects in each window of `w + k - 1` characters
the start of its leftmost smallest `k`-mer. It is the base minimizers scheme
`minimizerScheme hw ord`. A context is a string of `w + k` characters, made of a first and a
second window, and it is charged (`Charged`) when the two windows select different positions.
The random minimizer uses the order `randomOrder π` for a uniformly random permutation `π` of the
`k`-mers, and its density over both the random string and the random order is
`HasRandomDensity`. These notions, the forward property `isForward_minimizerScheme`, the density
of a forward scheme as the probability that a uniformly random context is charged
(`IsForward.hasDensity`), repeated `k`-mers (`HasRepeatedTmer`) and the bound
`uniformProb_hasRepeatedTmer_le` come from `Domains.Biology.ComputationalBiology.ModMinimizer` and
`Domains.Biology.ComputationalBiology.ForwardSchemeDensity`.

A context whose `w + 1` `k`-mers are distinct has under a uniformly random order each `k`-mer as
its smallest one with probability `1 / (w + 1)`; the proof counts permutations with the MinHash
collision count `Cslib.Bioinformatics.Sketching.MinHash.card_minHash_collision`. Such a context
is charged exactly when its first or its last `k`-mer is the smallest, so with probability
`2 / (w + 1)`. With `I` the event that a uniformly random context has a repeated `k`-mer, the
density `d` of the random minimizer then satisfies `(1 - P(I)) · 2 / (w + 1) ≤ d ≤ P(I) +
2 / (w + 1)`, and `P(I) ≤ (w + 1) ^ (-(1 + ε))` when `σ ≥ 2` and `k > (3 + ε) log_σ (w + 1)`.

## Main results

* `charged_minimizerScheme_iff` (Lemma 1 of the source): a context is charged if and only if the
  minimizer selects the first `k`-mer of the first window or the last `k`-mer of the second
  window.
* `charged_minimizerScheme_iff_minimizerPos`: a context is charged if and only if its leftmost
  smallest `k`-mer is its first or its last `k`-mer.
* `expect_minimizerPos_eq`: under a uniformly random order, each of the `n + 1 - t` `t`-mers of a
  string of length `n` without a repeated `t`-mer is the leftmost smallest one with probability
  `1 / (n + 1 - t)`.
* `expect_charged_of_not_hasRepeatedTmer`: under a uniformly random order, a context without a
  repeated `k`-mer is charged with probability `2 / (w + 1)`.
* `hasRandomDensity_minimizerScheme`: the density of the random minimizer is the probability,
  over a uniformly random context and a uniformly random order, that the context is charged.
* `expect_uniformProb_charged_bounds`: that probability lies between
  `(1 - P(I)) · 2 / (w + 1)` and `P(I) + 2 / (w + 1)`.
* `uniformProb_hasRepeatedTmer_context_le`: for `σ ≥ 2`, a real `ε` and
  `k > (3 + ε) log_σ (w + 1)`, `P(I) ≤ (w + 1) ^ (-(1 + ε))`.
* `randomMinimizer_density` (Theorem 3 of the source): for `σ ≥ 2`, `ε > 0` and
  `k > (3 + ε) log_σ (w + 1)`, the random minimizer has density `2 / (w + 1) + o(1 / w)`,
  uniformly in `k`.
* `randomMinimizer_density_isLittleO`, `tendsto_randomMinimizer_densityFactor`: the same bound as
  a little-o statement as `w → ∞`, and the density factor `d (w + 1)` tends to `2`.

## References

* H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
  *Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.1 (Definitions 1–4, Lemma 1)
  and Section 2.3.1 (Lemma 9, Theorem 3).
  https://doi.org/10.1093/bioinformatics/btaa472
-/

namespace Domains.Biology.ComputationalBiology.RandomMinimizerDensity

open Finset Filter Topology Asymptotics
open scoped BigOperators
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity

variable {α : Type*}

/-! ### Charged contexts of a minimizer -/

private theorem tmer_congr' {n t x x' : ℕ} (s : Fin n → α) (h : x = x') (hx : x + t ≤ n)
    (hx' : x' + t ≤ n) : tmer s t x hx = tmer s t x' hx' := by
  subst h
  rfl

private theorem tmer_secondWindow' {w k t : ℕ} (c : Fin (w + k) → α) (x : ℕ)
    (h : x + 1 + t ≤ w + k) :
    tmer (secondWindow c) t x (by omega) = tmer c t (x + 1) h := by
  funext j
  simp only [tmer, secondWindow]
  congr 1
  ext
  simp only
  omega

/-- **Charged contexts of a minimizer.** For `w ≥ 1`, an order `ord` on `k`-mers and a context
`c` of `w + k` characters with first window `W` and second window `W'`, the context is charged
for the minimizer `minimizerScheme hw ord` if and only if the minimizer selects the first `k`-mer
of `W` (`minimizerScheme hw ord W = 0`) or the last `k`-mer of `W'`
(`minimizerScheme hw ord W' = w - 1`). The order may have ties; they go to the leftmost `k`-mer.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.1, Definition 3 and Lemma 1.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem charged_minimizerScheme_iff {w k : ℕ} (hw : 0 < w) (ord : (Fin k → α) → ℝ)
    (c : Fin (w + k) → α) :
    Charged (minimizerScheme hw ord) c ↔
      (minimizerScheme hw ord (firstWindow c) : ℕ) = 0 ∨
        (minimizerScheme hw ord (secondWindow c) : ℕ) = w - 1 := by
  change minimizerPos ord (firstWindow c) ≠ minimizerPos ord (secondWindow c) + 1 ↔
    minimizerPos ord (firstWindow c) = 0 ∨ minimizerPos ord (secondWindow c) = w - 1
  obtain ⟨ha, hale, halt⟩ := minimizerPos_spec ord (firstWindow c) (by omega)
  obtain ⟨hb, hble, hblt⟩ := minimizerPos_spec ord (secondWindow c) (by omega)
  generalize minimizerPos ord (firstWindow c) = a at *
  generalize minimizerPos ord (secondWindow c) = b at *
  constructor
  · intro hne
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨ha0, hbw⟩ := hcon
    have e1 : tmer (secondWindow c) k (a - 1) (by omega) = tmer c k a (by omega) := by
      rw [tmer_secondWindow' c (a - 1) (by omega)]
      exact tmer_congr' c (by omega) _ _
    have e2 : tmer (secondWindow c) k b hb = tmer c k (b + 1) (by omega) :=
      tmer_secondWindow' c b (by omega)
    have e3 : tmer (firstWindow c) k a ha = tmer c k a (by omega) := rfl
    have e4 : tmer (firstWindow c) k (b + 1) (by omega) = tmer c k (b + 1) (by omega) := rfl
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hblt (a - 1) (by omega) (by omega)
      have h2 := hale (b + 1) (by omega)
      rw [e1, e2] at h1
      rw [e3, e4] at h2
      linarith
    · have h1 := halt (b + 1) (by omega) hlt
      have h2 := hble (a - 1) (by omega)
      rw [e1, e2] at h2
      rw [e3, e4] at h1
      linarith
  · rintro (h0 | hw1) <;> omega

/-- **Charged contexts and the smallest `k`-mer of the context.** For `w ≥ 1`, an order `ord`
on `k`-mers and a context `c` of `w + k` characters, the context is charged for the minimizer
`minimizerScheme hw ord` if and only if the leftmost smallest `k`-mer of `c`, among its `w + 1`
`k`-mers at starts `0, …, w`, starts at `0` or at `w`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, proof of Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem charged_minimizerScheme_iff_minimizerPos {w k : ℕ} (hw : 0 < w)
    (ord : (Fin k → α) → ℝ) (c : Fin (w + k) → α) :
    Charged (minimizerScheme hw ord) c ↔ minimizerPos ord c = 0 ∨ minimizerPos ord c = w := by
  rw [minimizerScheme_eq_modMinimizer, (modMinimizer_window_step hw le_rfl rfl ord c).2]
  obtain ⟨h, -⟩ := minimizerPos_spec ord c (by omega)
  constructor
  · intro hmod
    rcases Nat.lt_or_ge (minimizerPos ord c) w with hlt | hge
    · left
      rwa [Nat.mod_eq_of_lt hlt] at hmod
    · right
      omega
  · rintro (h0 | hw')
    · rw [h0, Nat.zero_mod]
    · rw [hw', Nat.mod_self]

/-! ### Uniformly random orders -/

private theorem randomOrder_injective' [Fintype α] [DecidableEq α] {t : ℕ}
    (π : Equiv.Perm (Fin t → α)) : Function.Injective (randomOrder π) := by
  intro x y h
  simp only [randomOrder, Nat.cast_inj] at h
  exact π.injective ((Fintype.equivFin _).injective (Fin.ext h))

private theorem minimizerPos_randomOrder_eq_iff [Fintype α] [DecidableEq α] {n t : ℕ}
    (π : Equiv.Perm (Fin t → α)) (s : Fin n → α) (hs : ¬ HasRepeatedTmer s t) {p : ℕ}
    (hp : p + t ≤ n) :
    minimizerPos (randomOrder π) s = p ↔
      ∀ z (hz : z + t ≤ n), randomOrder π (tmer s t p hp) ≤ randomOrder π (tmer s t z hz) := by
  constructor
  · rintro rfl
    obtain ⟨h, hle, -⟩ := minimizerPos_spec (randomOrder π) s (by omega)
    exact hle
  · intro hle
    refine minimizerPos_eq _ s p hp hle (fun z hz hzp => lt_of_le_of_ne (hle z hz) ?_)
    intro heq
    exact hs ⟨p, z, hp, hz, (Nat.ne_of_lt hzp).symm, randomOrder_injective' π heq⟩

private theorem card_filter_minimizerPos_eq [Fintype α] [DecidableEq α] {n t : ℕ}
    (s : Fin n → α) (hs : ¬ HasRepeatedTmer s t) {p : ℕ} (hp : p + t ≤ n) :
    (univ.filter fun π : Equiv.Perm (Fin t → α) => minimizerPos (randomOrder π) s = p).card *
      (n + 1 - t) = Fintype.card (Equiv.Perm (Fin t → α)) := by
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
  have hx : Function.Injective x := by
    intro z z' h
    by_contra hne
    exact hs ⟨z, z', _, _, fun h' => hne (Fin.ext h'), h⟩
  set X : Finset (Fin t → α) := univ.image x with hX
  have hXcard : X.card = n + 1 - t := by
    rw [hX, card_image_of_injective _ hx, card_univ, Fintype.card_fin]
  have hpX : tmer s t p hp ∈ X := mem_image.2 ⟨⟨p, by omega⟩, mem_univ _, rfl⟩
  have key := Cslib.Bioinformatics.Sketching.MinHash.card_minHash_collision
    {tmer s t p hp} X ⟨_, mem_union_left _ (mem_singleton_self _)⟩
  rw [union_eq_right.2 (singleton_subset_iff.2 hpX), inter_eq_left.2 (singleton_subset_iff.2 hpX),
    card_singleton, one_mul, hXcard] at key
  convert key using 3
  ext π
  simp only [mem_filter, mem_univ, true_and, Cslib.Bioinformatics.Sketching.MinHash.minHash,
    image_singleton, min_singleton]
  rw [minimizerPos_randomOrder_eq_iff π s hs hp]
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

/-- **Each `t`-mer is the smallest with the same probability.** For a finite alphabet `α`, a
string `s` of length `n` with no repeated `t`-mer and a start `p` with `p + t ≤ n`, the leftmost
smallest `t`-mer of `s` under the order `randomOrder π` of a uniformly random permutation `π` of
the `t`-mers starts at `p` with probability `1 / (n + 1 - t)`, one over the number of `t`-mers
of `s`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, proof of Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem expect_minimizerPos_eq [Fintype α] [DecidableEq α] {n t : ℕ} (s : Fin n → α)
    (hs : ¬ HasRepeatedTmer s t) {p : ℕ} (hp : p + t ≤ n) :
    𝔼 π : Equiv.Perm (Fin t → α), (if minimizerPos (randomOrder π) s = p then (1 : ℝ) else 0) =
      1 / ((n + 1 - t : ℕ) : ℝ) := by
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, card_univ]
  have h := card_filter_minimizerPos_eq s hs hp
  have hN : (0 : ℝ) < ((n + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1 - t)
  have hP : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin t → α)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < ((univ.filter fun π : Equiv.Perm (Fin t → α) =>
      minimizerPos (randomOrder π) s = p).card : ℝ) := by
    have : 0 < (univ.filter fun π : Equiv.Perm (Fin t → α) =>
        minimizerPos (randomOrder π) s = p).card := by
      rcases Nat.eq_zero_or_pos (univ.filter fun π : Equiv.Perm (Fin t → α) =>
          minimizerPos (randomOrder π) s = p).card with h0 | h0
      · rw [h0, zero_mul] at h
        exact absurd h.symm Fintype.card_ne_zero
      · exact h0
    exact_mod_cast this
  rw [← h, Nat.cast_mul]
  field_simp

open scoped Classical in
/-- **A context without repeated `k`-mers is charged with probability `2 / (w + 1)`.** For a
finite alphabet `α`, `w ≥ 1` and a context `c` of `w + k` characters whose `w + 1` `k`-mers are
distinct, the context is charged for the random minimizer `minimizerScheme hw (randomOrder π)`,
with `π` a uniformly random permutation of the `k`-mers, with probability `2 / (w + 1)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, proof of Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem expect_charged_of_not_hasRepeatedTmer [Fintype α] [DecidableEq α] {w k : ℕ}
    (hw : 0 < w) (c : Fin (w + k) → α) (hc : ¬ HasRepeatedTmer c k) :
    𝔼 π : Equiv.Perm (Fin k → α),
        (if Charged (minimizerScheme hw (randomOrder π)) c then (1 : ℝ) else 0) =
      2 / ((w : ℝ) + 1) := by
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
  simp only [hsplit, Finset.expect_add_distrib]
  rw [expect_minimizerPos_eq c hc (by omega), expect_minimizerPos_eq c hc (by omega),
    show w + k + 1 - k = w + 1 by omega]
  push_cast
  ring

/-! ### Density of the random minimizer -/

private theorem uniformProb_eq_expect'' [Fintype α] (n : ℕ) (P : (Fin n → α) → Prop)
    [DecidablePred P] : uniformProb n P = 𝔼 c : Fin n → α, (if P c then (1 : ℝ) else 0) := by
  rw [uniformProb, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_boole,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
  norm_cast

/-- **Density of the random minimizer as a charged-context probability.** For a finite nonempty
alphabet `α` and `w ≥ 1`, the random minimizer, the minimizer `minimizerScheme hw (randomOrder π)`
for a uniformly random permutation `π` of the `k`-mers, has as density over both the random
string and the random order the average over `π` of the probability `uniformProb (w + k)` that a
uniformly random context is charged.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.1 (density as the probability of a
charged context) and Section 2.3.1.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem hasRandomDensity_minimizerScheme [Fintype α] [DecidableEq α] [Nonempty α]
    {w k : ℕ} (hw : 0 < w) :
    HasRandomDensity (fun π : Equiv.Perm (Fin k → α) => minimizerScheme hw (randomOrder π))
      (𝔼 π : Equiv.Perm (Fin k → α),
        uniformProb (w + k) (Charged (minimizerScheme hw (randomOrder π)))) := by
  unfold HasRandomDensity
  simp only [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun π _ =>
    (isForward_minimizerScheme hw (randomOrder π)).hasDensity)).div_const _

/-- **Bounds on the charged-context probability of the random minimizer.** For a finite nonempty
alphabet `α` and `w ≥ 1`, let `P(I)` be the probability that a uniformly random context of
`w + k` characters has a repeated `k`-mer. The probability, over a uniformly random context and
the order of a uniformly random permutation of the `k`-mers, that the context is charged for the
minimizer lies between `(1 - P(I)) · 2 / (w + 1)` and `P(I) + 2 / (w + 1)`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, proof of Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem expect_uniformProb_charged_bounds [Fintype α] [DecidableEq α] [Nonempty α]
    {w k : ℕ} (hw : 0 < w) :
    (1 - uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c k)) *
          (2 / ((w : ℝ) + 1)) ≤
        𝔼 π : Equiv.Perm (Fin k → α),
          uniformProb (w + k) (Charged (minimizerScheme hw (randomOrder π))) ∧
      𝔼 π : Equiv.Perm (Fin k → α),
          uniformProb (w + k) (Charged (minimizerScheme hw (randomOrder π))) ≤
        uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c k) +
          2 / ((w : ℝ) + 1) := by
  classical
  have hq0 : (0 : ℝ) ≤ 2 / ((w : ℝ) + 1) := by positivity
  simp only [uniformProb_eq_expect'']
  rw [Finset.expect_comm]
  have hX0 : ∀ c : Fin (w + k) → α, (0 : ℝ) ≤ 𝔼 π : Equiv.Perm (Fin k → α),
      (if Charged (minimizerScheme hw (randomOrder π)) c then (1 : ℝ) else 0) :=
    fun c => Finset.expect_nonneg (fun π _ => by split_ifs <;> norm_num)
  have hX1 : ∀ c : Fin (w + k) → α, 𝔼 π : Equiv.Perm (Fin k → α),
      (if Charged (minimizerScheme hw (randomOrder π)) c then (1 : ℝ) else 0) ≤ 1 := by
    intro c
    calc _ ≤ 𝔼 _π : Equiv.Perm (Fin k → α), (1 : ℝ) :=
          Finset.expect_le_expect (fun π _ => by split_ifs <;> norm_num)
      _ = 1 := Finset.expect_const Finset.univ_nonempty _
  constructor
  · have hrhs : (1 - 𝔼 c : Fin (w + k) → α, (if HasRepeatedTmer c k then (1 : ℝ) else 0)) *
        (2 / ((w : ℝ) + 1)) = 𝔼 c : Fin (w + k) → α,
          (1 - (if HasRepeatedTmer c k then (1 : ℝ) else 0)) * (2 / ((w : ℝ) + 1)) := by
      rw [← Finset.expect_mul, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    rw [hrhs]
    refine Finset.expect_le_expect (fun c _ => ?_)
    by_cases hc : HasRepeatedTmer c k
    · simpa [hc] using hX0 c
    · rw [expect_charged_of_not_hasRepeatedTmer hw c hc]
      simp [hc]
  · have hrhs : 𝔼 c : Fin (w + k) → α, (if HasRepeatedTmer c k then (1 : ℝ) else 0) +
        2 / ((w : ℝ) + 1) = 𝔼 c : Fin (w + k) → α,
          ((if HasRepeatedTmer c k then (1 : ℝ) else 0) + 2 / ((w : ℝ) + 1)) := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    rw [hrhs]
    refine Finset.expect_le_expect (fun c _ => ?_)
    by_cases hc : HasRepeatedTmer c k
    · simp only [hc, ite_true]
      linarith [hX1 c]
    · rw [expect_charged_of_not_hasRepeatedTmer hw c hc]
      simp [hc]

private theorem add_one_rpow_lt_card_pow [Fintype α] (hσ : 2 ≤ Fintype.card α) {ε : ℝ}
    {w k : ℕ} (hk : (3 + ε) * Real.logb (Fintype.card α) (w + 1 : ℕ) < k) :
    ((w : ℝ) + 1) ^ (3 + ε) < (Fintype.card α : ℝ) ^ k := by
  have hσ1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) < Fintype.card α := by linarith
  have hn0 : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
  have h1 : (Fintype.card α : ℝ) ^ ((3 + ε) * Real.logb (Fintype.card α) (w + 1 : ℕ)) <
      (Fintype.card α : ℝ) ^ (k : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hσ1 hk
  rw [mul_comm, Real.rpow_mul hσ0.le, Real.rpow_logb hσ0 hσ1.ne' hn0, Real.rpow_natCast] at h1
  push_cast at h1
  exact h1

/-- **Repeated `k`-mers in a random context are rare.** For an alphabet of size `σ ≥ 2`,
`ε` and `k > (3 + ε) log_σ (w + 1)`, the probability that a uniformly random context of
`w + k` characters has a repeated `k`-mer is at most `(w + 1) ^ (-(1 + ε))`, which is
`o(1 / w)` for `ε > 0`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, Lemma 9 and proof of Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem uniformProb_hasRepeatedTmer_context_le [Fintype α] (hσ : 2 ≤ Fintype.card α)
    {ε : ℝ} {w k : ℕ}
    (hk : (3 + ε) * Real.logb (Fintype.card α) (w + 1 : ℕ) < k) :
    uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c k) ≤
      ((w : ℝ) + 1) ^ (-(1 + ε)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hbase := uniformProb_hasRepeatedTmer_le (α := α) (w + k) k
  rw [show w + k + 1 - k = w + 1 by omega] at hbase
  have hpow := add_one_rpow_lt_card_pow hσ hk
  have hw0 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hp0 : (0 : ℝ) < ((w : ℝ) + 1) ^ (3 + ε) := Real.rpow_pos_of_pos hw0 _
  calc _ ≤ (((w + 1 : ℕ) : ℝ)) ^ 2 / (Fintype.card α : ℝ) ^ k := hbase
    _ ≤ ((w : ℝ) + 1) ^ 2 / ((w : ℝ) + 1) ^ (3 + ε) := by
        push_cast
        gcongr
    _ = ((w : ℝ) + 1) ^ (-(1 + ε)) := by
        rw [← Real.rpow_two, ← Real.rpow_sub hw0]
        congr 1
        ring

/-- **Density of random minimizers.** For an alphabet of size `σ ≥ 2` and `ε > 0`, the random
minimizer has density `2 / (w + 1) + o(1 / w)` as `w → ∞` when `k > (3 + ε) log_σ (w + 1)`:
for every `δ > 0` there is `W₀` such that for all `w ≥ W₀` with `w ≥ 1` and all `k` with
`k > (3 + ε) log_σ (w + 1)`, the minimizer `minimizerScheme hw (randomOrder π)` for a uniformly
random permutation `π` of the `k`-mers has a density `d` over both the random string and the
random order with `|d - 2 / (w + 1)| ≤ δ / w`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem randomMinimizer_density [Fintype α] [DecidableEq α] (hσ : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ δ > 0, ∃ W₀ : ℕ, ∀ w k : ℕ, ∀ hw : 0 < w, W₀ ≤ w →
      (3 + ε) * Real.logb (Fintype.card α) (w + 1 : ℕ) < k →
      ∃ d, HasRandomDensity
          (fun π : Equiv.Perm (Fin k → α) => minimizerScheme (k := k) hw (randomOrder π)) d ∧
        |d - 2 / ((w : ℝ) + 1)| ≤ δ / w := by
  intro δ hδ
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hδ))
  refine ⟨W₀, fun w k hw hW hk => ⟨_, hasRandomDensity_minimizerScheme hw, ?_⟩⟩
  obtain ⟨hlo, hhi⟩ := expect_uniformProb_charged_bounds (α := α) (k := k) hw
  have hP := uniformProb_hasRepeatedTmer_context_le hσ hk
  have hP0 : 0 ≤ uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c k) := by
    unfold uniformProb
    positivity
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hq1 : 2 / ((w : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hw0]
    linarith
  have hq0 : 0 ≤ 2 / ((w : ℝ) + 1) := by positivity
  have habs : |𝔼 π : Equiv.Perm (Fin k → α),
      uniformProb (w + k) (Charged (minimizerScheme hw (randomOrder π))) - 2 / ((w : ℝ) + 1)| ≤
      uniformProb (w + k) (fun c : Fin (w + k) → α => HasRepeatedTmer c k) := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hq1 hP0]
    · linarith
  calc _ ≤ _ := habs
    _ ≤ ((w : ℝ) + 1) ^ (-(1 + ε)) := hP
    _ = ((w : ℝ) + 1) ^ (-ε) / ((w : ℝ) + 1) := by
        rw [neg_add, Real.rpow_add hw0, Real.rpow_neg_one]
        ring
    _ ≤ δ / ((w : ℝ) + 1) := by
        gcongr
        exact hW₀ w hW
    _ ≤ δ / w := by
        gcongr
        linarith

/-- **Density of random minimizers, little-o form.** For an alphabet of size `σ ≥ 2`, `ε > 0`
and `k w > (3 + ε) log_σ (w + 1)` for every `w`, if `d w` is the density of the random minimizer
with window size `w ≥ 1` and `k`-mer length `k w`, then `d w - 2 / (w + 1) = o(1 / w)` as
`w → ∞`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem randomMinimizer_density_isLittleO [Fintype α] [DecidableEq α]
    (hσ : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ) (d : ℕ → ℝ)
    (hk : ∀ w, (3 + ε) * Real.logb (Fintype.card α) (w + 1 : ℕ) < k w)
    (hd : ∀ w (hw : 0 < w), HasRandomDensity
      (fun π : Equiv.Perm (Fin (k w) → α) => minimizerScheme (k := k w) hw (randomOrder π))
        (d w)) :
    (fun w : ℕ => d w - 2 / ((w : ℝ) + 1)) =o[atTop] (fun w : ℕ => 1 / (w : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  obtain ⟨W₀, hW₀⟩ := randomMinimizer_density hσ hε δ hδ
  filter_upwards [eventually_ge_atTop (max W₀ 1)] with w hw
  have hw0 : 0 < w := by have := le_of_max_le_right hw; omega
  obtain ⟨d', hd', hb⟩ := hW₀ w (k w) hw0 (le_of_max_le_left hw) (hk w)
  rw [tendsto_nhds_unique (hd w hw0) hd', Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / w)]
  calc _ ≤ δ / w := hb
    _ = δ * (1 / w) := by ring

/-- **The density factor of random minimizers tends to `2`.** For an alphabet of size `σ ≥ 2`,
`ε > 0` and `k w > (3 + ε) log_σ (w + 1)` for every `w`, if `d w` is the density of the random
minimizer with window size `w ≥ 1` and `k`-mer length `k w`, then its density factor
`d w · (w + 1)` tends to `2` as `w → ∞`.

Source: H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers",
*Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.1, Definition 4, and Section 2.3.1,
Theorem 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem tendsto_randomMinimizer_densityFactor [Fintype α] [DecidableEq α]
    (hσ : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ) (d : ℕ → ℝ)
    (hk : ∀ w, (3 + ε) * Real.logb (Fintype.card α) (w + 1 : ℕ) < k w)
    (hd : ∀ w (hw : 0 < w), HasRandomDensity
      (fun π : Equiv.Perm (Fin (k w) → α) => minimizerScheme (k := k w) hw (randomOrder π))
        (d w)) :
    Tendsto (fun w : ℕ => d w * ((w : ℝ) + 1)) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨W₀, hW₀⟩ := randomMinimizer_density hσ hε (δ / 4) (by positivity)
  refine ⟨max W₀ 1, fun w hw => ?_⟩
  have hw0 : 0 < w := by have := le_of_max_le_right hw; omega
  obtain ⟨d', hd', hb⟩ := hW₀ w (k w) hw0 (le_of_max_le_left hw) (hk w)
  rw [tendsto_nhds_unique (hd w hw0) hd', Real.dist_eq]
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw0
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw0
  have h1 : d' * ((w : ℝ) + 1) - 2 = (d' - 2 / ((w : ℝ) + 1)) * ((w : ℝ) + 1) := by
    field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (w : ℝ) + 1)]
  calc _ ≤ δ / 4 / w * ((w : ℝ) + 1) := by gcongr
    _ ≤ δ / 4 / w * (2 * w) := by gcongr; linarith
    _ = δ / 2 := by field_simp; ring
    _ < δ := by linarith

end Domains.Biology.ComputationalBiology.RandomMinimizerDensity

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Interleaving excursions to opposite infinities

Both extremal limits are taken after embedding the real terms in the extended reals.
The selected indices are strictly increasing across parity changes, not just separately
in the two extracted subsequences.
-/

public section

open Filter Topology

namespace Real

private lemma choose_increasing_positions (p : ℕ → ℕ → Prop)
    (h : ∀ m, ∃ᶠ n in atTop, p m n) : ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ m, p m (i m) := by
  classical
  choose k hk hp using fun m N ↦ frequently_atTop.mp (h m) N
  let i : ℕ → ℕ := Nat.rec (k 0 0) (fun m last ↦ k (m + 1) (last + 1))
  refine ⟨i, strictMono_nat_of_lt_succ fun m ↦ ?_, fun m ↦ ?_⟩
  · exact hk (m + 1) (i m + 1)
  · cases m with
    | zero => exact hp 0 0
    | succ m => exact hp (m + 1) (i m + 1)

/-- **Alternating excursions across prescribed thresholds.** Let $(x_n)_{n\ge0}$ be a
real sequence with extended limit inferior $-\infty$ and extended limit superior $+\infty$.
Write $\mathbb N=\{0,1,2,\ldots\}$. For any real sequences $(a_k)$ and $(b_k)$, there is a strictly
increasing map $i:\mathbb N\to\mathbb N$ such that $x_{i(2k)}<a_k$ and $b_k<x_{i(2k+1)}$ for
every $k\in\mathbb N$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.3,
Exercise 2.3.13(a), p. 82, asks about nonconvergence at opposite infinite extrema; Exercise
2.3.20, p. 83, asks for a subsequence tending to a given infinite extremal limit. The single
selection crossing prescribed thresholds in alternation is derived here. -/
theorem exists_interleaved_excursions_of_infinite_extrema (x : ℕ → ℝ)
    (hlo : liminf (fun n ↦ (x n : EReal)) atTop = ⊥)
    (hhi : limsup (fun n ↦ (x n : EReal)) atTop = ⊤) (a b : ℕ → ℝ) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ k, x (i (2 * k)) < a k ∧ b k < x (i (2 * k + 1)) := by
  let p (m n : ℕ) := if Even m then x n < a (m / 2) else b (m / 2) < x n
  have hf (m : ℕ) : ∃ᶠ n in atTop, p m n := by
    by_cases h : Even m
    · have hlt : liminf (fun n ↦ (x n : EReal)) atTop < (a (m / 2) : EReal) :=
        hlo ▸ EReal.bot_lt_coe _
      simpa [p, h] using frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    · have hlt : (b (m / 2) : EReal) < limsup (fun n ↦ (x n : EReal)) atTop :=
        hhi ▸ EReal.coe_lt_top _
      simpa [p, h] using frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
  obtain ⟨i, hi, hp⟩ := choose_increasing_positions p hf
  refine ⟨i, hi, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa [p] using hp (2 * k)
  · simpa [p, show (2 * k + 1) / 2 = k by omega] using hp (2 * k + 1)

/-- **Opposite infinite extremal limits characterized by an interleaved subsequence.** For
a real sequence $(x_n)_{n\ge0}$ the extended limit inferior is $-\infty$ and the extended
limit superior is $+\infty$ if and only if there is a strictly increasing map
$i:\mathbb N\to\mathbb N$, where $\mathbb N=\{0,1,2,\ldots\}$, such that $x_{i(2k)}\to-\infty$
and $x_{i(2k+1)}\to+\infty$ as $k\to\infty$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.3,
Exercises 2.3.13(a) and 2.3.20, pp. 82–83, pose the nonconvergence and subsequence questions,
respectively. The latter asks for one subsequence at a time. The equivalence with a single
alternating subsequence is derived here. -/
theorem opposite_infinite_extrema_iff_interleaved_subsequence (x : ℕ → ℝ) :
    liminf (fun n ↦ (x n : EReal)) atTop = ⊥ ∧ limsup (fun n ↦ (x n : EReal)) atTop = ⊤ ↔
      ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun k ↦ x (i (2 * k))) atTop atBot ∧
        Tendsto (fun k ↦ x (i (2 * k + 1))) atTop atTop := by
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨i, hi, h⟩ := exists_interleaved_excursions_of_infinite_extrema x hlo hhi
      (fun k ↦ -(k : ℝ)) (fun k ↦ (k : ℝ))
    exact ⟨i, hi, tendsto_atBot_mono (fun k ↦ (h k).1.le)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      tendsto_atTop_mono (fun k ↦ (h k).2.le) tendsto_natCast_atTop_atTop⟩
  · rintro ⟨i, hi, he, ho⟩
    let u (n : ℕ) := (x n : EReal)
    have he' : Tendsto (fun k ↦ i (2 * k)) atTop atTop := hi.tendsto_atTop.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id)
    have ho' : Tendsto (fun k ↦ i (2 * k + 1)) atTop atTop := hi.tendsto_atTop.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id)
    have hbot : MapClusterPt ⊥ atTop u := MapClusterPt.of_comp he'
      (EReal.tendsto_coe_nhds_bot_iff.mpr he).mapClusterPt
    have htop : MapClusterPt ⊤ atTop u := MapClusterPt.of_comp ho'
      (EReal.tendsto_coe_nhds_top_iff.mpr ho).mapClusterPt
    exact ⟨bot_unique hbot.liminf_le, top_unique htop.le_limsup⟩

/-- **Nonconvergence with opposite infinite extremal limits.** If a real sequence has
extended limit inferior $-\infty$ and extended limit superior $+\infty$, then its terms,
viewed in the extended real line, converge neither to a finite point nor to either infinity.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.13(a), p. 82, https://www.jirka.org/ra/. -/
theorem not_convergent_of_opposite_infinite_extrema (x : ℕ → ℝ)
    (hlo : liminf (fun n ↦ (x n : EReal)) atTop = ⊥)
    (hhi : limsup (fun n ↦ (x n : EReal)) atTop = ⊤) :
    ¬ ∃ a : EReal, Tendsto (fun n ↦ (x n : EReal)) atTop (𝓝 a) := by
  rintro ⟨a, ha⟩
  exact bot_ne_top (hlo.symm.trans (ha.liminf_eq.trans (ha.limsup_eq.symm.trans hhi)))

end Real

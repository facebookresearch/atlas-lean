/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Randomized-threshold and random-grid rounding

Replicable algorithms round an estimate with shared randomness, so that two runs whose
estimates are close usually produce the same output. Two rounding schemes are used by
Impagliazzo, Lei, Pitassi and Sorrell:

* **threshold rounding**: the bit `[x ≥ θ]` for a threshold `θ` drawn uniformly from `[a, b)`;
  two reals `x₁` and `x₂` get different bits exactly when `θ` lies in `(min x₁ x₂, max x₁ x₂]`,
  which has probability at most `|x₁ - x₂| / (b - a)`;
* **random-grid rounding**: the midpoint of the cell of `x` in the grid `u + wℤ` of width `w`,
  for an offset `u` drawn uniformly from `[0, w)`; the rounded value is within `w / 2` of `x`,
  and `x₁` and `x₂` fall in different cells exactly when a grid point lies in
  `(min x₁ x₂, max x₁ x₂]`, which has probability at most `|x₁ - x₂| / w`.

For the discrete thresholds `a + (b - a) i / N` and shifts `i w / N`, with `i` uniform in
`{0, …, N - 1}`, the bounds hold up to an additive `1 / N`. The count of shifts uses Hermite's
identity `∑_{i < N} ⌊x + i / N⌋ = ⌊N x⌋` (`Int.sum_floor_add_div`).

## Main definitions

* `thresholdBit θ x`: the bit `[x ≥ θ]`.
* `gridRound w u x`: the midpoint `u + (⌊(x - u) / w⌋ + 1/2) w` of the cell of `x` in the grid
  `u + wℤ`; the cell is `[u + k w, u + (k + 1) w)` with `k = ⌊(x - u) / w⌋`.

## Main results

* `thresholdBit_ne_iff`, `measureReal_thresholdBit_ne_le`: threshold rounding.
* `abs_gridRound_sub_le`, `floor_sub_div_ne_iff`, `gridRound_ne_iff`,
  `measureReal_floor_sub_div_ne_le`: random-grid rounding.
* `card_thresholdBit_grid_ne_le`, `measureReal_thresholdBit_grid_ne_le`,
  `card_floor_sub_shift_ne_le`, `measureReal_floor_sub_shift_ne_le`: the discrete versions.

## Implementation notes

The uniform laws are Mathlib's conditional measures: `volume[|Ico a b]` for a threshold uniform
on `[a, b)`, `volume[|Ico 0 w]` for an offset uniform on `[0, w)`, and `uniformOn univ` on
`Fin N` for a uniform index. The bounds concern these seed laws alone; a replicable algorithm in
the sense of `Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm.IsReplicable` would draw
its seed from one of them. The event that two reals fall in different cells is invariant under
shifting the offset by a multiple of `w`, so its probability is computed on the fundamental
domain `(max x₁ x₂ - w, max x₁ x₂]` of `wℤ` (`MeasureTheory.IsAddFundamentalDomain.measure_set_eq`).

## References

* R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in learning*, Proceedings
  of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), 818–831;
  arXiv:2201.08430v2: Algorithm 1 (rSTAT, p. 6), the proof of Theorem 2.3 (p. 7) and the proof
  of Lemma 3.3 (p. 8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Cslib.MachineLearning.PACLearning.ReplicableRounding

/-- **Threshold bit.** For a threshold `θ` and a real `x`, the bit `[x ≥ θ]`: true exactly when
`θ ≤ x`.

Source: introduced here, for the rounding of an estimate `x` against a threshold `θ` drawn
uniformly from an interval of R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell,
"Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of
Computing (STOC 2022) (read at arXiv, 2201.08430v2), Algorithm 2 and the proof of Lemma 3.3
(p. 8), which is stated there for an estimated probability kept when it is at least the
threshold. -/
noncomputable def thresholdBit (θ x : ℝ) : Bool :=
  decide (θ ≤ x)

/-- **Random-grid rounding.** For a width `w > 0`, an offset `u` and a real `x`, the midpoint
`u + (k + 1/2) w` of the cell `[u + k w, u + (k + 1) w)` of the grid `u + wℤ` that contains `x`,
where `k = ⌊(x - u) / w⌋`.

Source: introduced here, for the output "the midpoint of region `r_v`" of R. Impagliazzo,
R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning", Proceedings of the 54th Annual
ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at arXiv, 2201.08430v2),
Algorithm 1 (p. 6), which is stated there for the regions `[α_off + i α, α_off + (i + 1) α)` of
`[0, 1]`, cut at `0` and `1`, with an offset `α_off` uniform in `[0, α]`. -/
noncomputable def gridRound (w u x : ℝ) : ℝ :=
  u + ((⌊(x - u) / w⌋ : ℝ) + 1 / 2) * w

/-- **Threshold bits differ exactly when the threshold separates the reals.** For reals `θ`,
`x₁` and `x₂`, the bits `[x₁ ≥ θ]` and `[x₂ ≥ θ]` differ if and only if
`min x₁ x₂ < θ ≤ max x₁ x₂`.

Source: R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning",
Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at
arXiv, 2201.08430v2), proof of Lemma 3.3 (p. 8), where thresholding the estimates gives the
exact set unless the threshold falls within the estimation error of a true probability; derived
here: the exact form. -/
theorem thresholdBit_ne_iff (θ x₁ x₂ : ℝ) :
    thresholdBit θ x₁ ≠ thresholdBit θ x₂ ↔ θ ∈ Ioc (min x₁ x₂) (max x₁ x₂) := by
  simp only [thresholdBit, ne_eq, decide_eq_decide, mem_Ioc, le_max_iff, ← not_le, le_min_iff]
  tauto

/-- **Threshold rounding with a uniform threshold.** For `a < b` and reals `x₁` and `x₂`, a
threshold `θ` uniform in `[a, b)` gives `x₁` and `x₂` different bits `[x₁ ≥ θ]` and
`[x₂ ≥ θ]` with probability at most `|x₁ - x₂| / (b - a)`.

Source's version: the threshold is uniform in a closed interval `[v - ε, v + ε]`, and the
probability that it lands in a given subinterval of width `t` is `t / (2ε)`.

Source: R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning",
Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at
arXiv, 2201.08430v2), proof of Lemma 3.3 (p. 8). -/
theorem measureReal_thresholdBit_ne_le {a b : ℝ} (hab : a < b) (x₁ x₂ : ℝ) :
    (volume[|Ico a b]).real {θ | thresholdBit θ x₁ ≠ thresholdBit θ x₂} ≤
      |x₁ - x₂| / (b - a) := by
  have hset : {θ | thresholdBit θ x₁ ≠ thresholdBit θ x₂} = Ioc (min x₁ x₂) (max x₁ x₂) := by
    ext θ
    exact thresholdBit_ne_iff θ x₁ x₂
  have hle : volume (Ico a b ∩ Ioc (min x₁ x₂) (max x₁ x₂)) ≤ ENNReal.ofReal |x₁ - x₂| := by
    calc _ ≤ volume (Ioc (min x₁ x₂) (max x₁ x₂)) := measure_mono inter_subset_right
      _ = ENNReal.ofReal |x₁ - x₂| := by rw [Real.volume_Ioc, max_sub_min_eq_abs']
  rw [hset, measureReal_def, cond_apply measurableSet_Ico, Real.volume_Ico, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.2 hab).le, div_eq_inv_mul]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) hle

/-- **Random-grid rounding stays within half a cell.** For `w > 0` and every offset `u` (in
particular the shifts `i w / N`), the midpoint of the cell of `x` in the grid `u + wℤ` is within
`w / 2` of `x`.

Source: R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning",
Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at
arXiv, 2201.08430v2), proof of Theorem 2.3 (p. 7): "Outputting the midpoint of region `r_v` can
further offset this result by at most `α/2`". -/
theorem abs_gridRound_sub_le {w : ℝ} (hw : 0 < w) (u x : ℝ) : |gridRound w u x - x| ≤ w / 2 := by
  have h1 : (⌊(x - u) / w⌋ : ℝ) ≤ (x - u) / w := Int.floor_le _
  have h2 : (x - u) / w < ⌊(x - u) / w⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  rw [abs_le, gridRound]
  constructor <;> nlinarith

/-- **Different cells exactly when a grid point separates the reals.** For `w > 0`, an offset
`u` and reals `x₁` and `x₂`, the cells of `x₁` and `x₂` in the grid `u + wℤ`, of indices
`⌊(x₁ - u) / w⌋` and `⌊(x₂ - u) / w⌋`, differ if and only if some grid point `u + k w` lies in
`(min x₁ x₂, max x₁ x₂]`.

Source: R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning",
Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at
arXiv, 2201.08430v2), proof of Theorem 2.3 (p. 7): different regions "if some region's endpoint
is between `v₁` and `v₂`"; derived here: the exact form. -/
theorem floor_sub_div_ne_iff {w : ℝ} (hw : 0 < w) (u x₁ x₂ : ℝ) :
    ⌊(x₁ - u) / w⌋ ≠ ⌊(x₂ - u) / w⌋ ↔ ∃ k : ℤ, u + k * w ∈ Ioc (min x₁ x₂) (max x₁ x₂) := by
  have key : ∀ (k : ℤ) (y z : ℝ),
      u + k * w ∈ Ioc y z ↔ ⌊(y - u) / w⌋ < k ∧ k ≤ ⌊(z - u) / w⌋ := by
    intro k y z
    simp only [mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hw, le_div_iff₀ hw]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  wlog h : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [ne_comm, min_comm, max_comm]
    exact this x₂ x₁ (le_of_not_ge h)
  rw [min_eq_left h, max_eq_right h]
  have hmono : ⌊(x₁ - u) / w⌋ ≤ ⌊(x₂ - u) / w⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h u) hw.le)
  constructor
  · intro hne
    exact ⟨⌊(x₂ - u) / w⌋, (key _ _ _).2 ⟨lt_of_le_of_ne hmono hne, le_rfl⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := (key k x₁ x₂).1 hk
    exact (lt_of_lt_of_le h1 h2).ne

/-- **Rounded values differ exactly when the cells differ.** For `w > 0`, an offset `u` and
reals `x₁` and `x₂`, the midpoints of the cells of `x₁` and `x₂` in the grid `u + wℤ` differ if
and only if the cell indices `⌊(x₁ - u) / w⌋` and `⌊(x₂ - u) / w⌋` do.

Source: R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning",
Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at
arXiv, 2201.08430v2), proof of Theorem 2.3 (p. 7): "rSTAT outputs different values for the two
runs if and only if `v₁` and `v₂` are in different regions". -/
theorem gridRound_ne_iff {w : ℝ} (hw : 0 < w) (u x₁ x₂ : ℝ) :
    gridRound w u x₁ ≠ gridRound w u x₂ ↔ ⌊(x₁ - u) / w⌋ ≠ ⌊(x₂ - u) / w⌋ := by
  rw [gridRound, gridRound]
  constructor
  · intro h hc
    exact h (by rw [hc])
  · intro h hc
    apply h
    have hmul : ((⌊(x₁ - u) / w⌋ : ℝ) + 1 / 2) * w = ((⌊(x₂ - u) / w⌋ : ℝ) + 1 / 2) * w := by
      linarith
    have := mul_right_cancel₀ hw.ne' hmul
    exact_mod_cast (by linarith : (⌊(x₁ - u) / w⌋ : ℝ) = ⌊(x₂ - u) / w⌋)

/-- **Random-grid rounding with a uniform offset.** For `w > 0` and reals `x₁` and `x₂`, an
offset `u` uniform in `[0, w)` puts `x₁` and `x₂` in different cells of the grid `u + wℤ`
(different indices `⌊(x₁ - u) / w⌋` and `⌊(x₂ - u) / w⌋`) with probability at most
`|x₁ - x₂| / w`.

Source's version: the offset is uniform in `[0, α]` and the regions are cut at `0` and `1`.

Source: R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning",
Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022) (read at
arXiv, 2201.08430v2), proof of Theorem 2.3 (p. 7): "since `α_off` is chosen uniformly in
`[0, α]`, the probability that `v₁` and `v₂` land in different regions is at most `2τ'/α`". -/
theorem measureReal_floor_sub_div_ne_le {w : ℝ} (hw : 0 < w) (x₁ x₂ : ℝ) :
    (volume[|Ico 0 w]).real {u | ⌊(x₁ - u) / w⌋ ≠ ⌊(x₂ - u) / w⌋} ≤ |x₁ - x₂| / w := by
  wlog h : x₁ ≤ x₂ generalizing x₁ x₂
  · simpa only [ne_comm, abs_sub_comm] using this x₂ x₁ (le_of_not_ge h)
  set D : Set ℝ := {u | ⌊(x₁ - u) / w⌋ ≠ ⌊(x₂ - u) / w⌋} with hD
  have hDm : MeasurableSet D := by
    have h1 : Measurable fun u : ℝ => ⌊(x₁ - u) / w⌋ :=
      Int.measurable_floor.comp (by fun_prop)
    have h2 : Measurable fun u : ℝ => ⌊(x₂ - u) / w⌋ :=
      Int.measurable_floor.comp (by fun_prop)
    exact (measurableSet_eq_fun h1 h2).compl
  have hinv : ∀ g : AddSubgroup.zmultiples w, (fun x => g +ᵥ x) ⁻¹' D = D := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    have key : ∀ u x : ℝ, ⌊(x - (n • w + u)) / w⌋ = ⌊(x - u) / w⌋ - n := by
      intro u x
      rw [← Int.floor_sub_intCast]
      congr 1
      rw [zsmul_eq_mul]
      field_simp
      ring
    ext u
    change ⌊(x₁ - (n • w + u)) / w⌋ ≠ ⌊(x₂ - (n • w + u)) / w⌋ ↔
      ⌊(x₁ - u) / w⌋ ≠ ⌊(x₂ - u) / w⌋
    rw [key, key]
    omega
  have hfd := (isAddFundamentalDomain_Ioc hw 0).measure_set_eq
    (isAddFundamentalDomain_Ioc hw (x₂ - w)) hDm hinv
  rw [zero_add, sub_add_cancel] at hfd
  have hwin : D ∩ Ioc (x₂ - w) x₂ ⊆ Ioc x₁ x₂ := by
    rintro u ⟨hu, hu1, hu2⟩
    refine ⟨?_, hu2⟩
    by_contra hlt
    have hle := not_lt.1 hlt
    apply hu
    have hzero : ∀ x, u ≤ x → x - u < w → ⌊(x - u) / w⌋ = 0 := by
      intro x hx1 hx2
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        exact div_nonneg (by linarith) hw.le
      · push_cast
        rw [div_lt_iff₀ hw]
        linarith
    rw [hzero x₁ hle (by linarith), hzero x₂ (by linarith) (by linarith)]
  have hIco : volume (Ico 0 w ∩ D) = volume (D ∩ Ioc 0 w) := by
    rw [inter_comm]
    exact measure_congr
      (ae_eq_set_inter (Filter.eventuallyEqSet_iff.2 (Filter.Eventually.of_forall fun _ => Iff.rfl))
        Ico_ae_eq_Ioc)
  have hle : volume (D ∩ Ioc (x₂ - w) x₂) ≤ ENNReal.ofReal |x₁ - x₂| := by
    calc _ ≤ volume (Ioc x₁ x₂) := measure_mono hwin
      _ = ENNReal.ofReal |x₁ - x₂| := by
        rw [Real.volume_Ioc, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  rw [measureReal_def, cond_apply measurableSet_Ico, Real.volume_Ico, sub_zero, hIco, hfd,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hw.le, div_eq_inv_mul]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) hle

/-- **Discrete thresholds: the count.** For `a < b`, `N : ℕ` and reals `x₁` and `x₂`, at most
`N |x₁ - x₂| / (b - a) + 1` of the `N` thresholds `a + (b - a) i / N`, `0 ≤ i < N`, give `x₁`
and `x₂` different bits.

Source: derived here, for the thresholds of R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell,
"Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of
Computing (STOC 2022) (read at arXiv, 2201.08430v2), proof of Lemma 3.3 (p. 8), which are drawn
there from a continuous interval. -/
theorem card_thresholdBit_grid_ne_le {a b : ℝ} (hab : a < b) (N : ℕ) (x₁ x₂ : ℝ) :
    ((Finset.univ.filter fun i : Fin N =>
        thresholdBit (a + (b - a) * i / N) x₁ ≠ thresholdBit (a + (b - a) * i / N) x₂).card : ℝ) ≤
      N * |x₁ - x₂| / (b - a) + 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set α : ℝ := N * (min x₁ x₂ - a) / (b - a) with hα
  set β : ℝ := N * (max x₁ x₂ - a) / (b - a) with hβ
  have hmem : ∀ i : Fin N, thresholdBit (a + (b - a) * i / N) x₁ ≠
      thresholdBit (a + (b - a) * i / N) x₂ → (i : ℤ) ∈ Finset.Ioc ⌊α⌋ ⌊β⌋ := by
    intro i hi
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact (Fin.elim0 (hN ▸ i))
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [thresholdBit_ne_iff, mem_Ioc] at hi
    obtain ⟨h1, h2⟩ := hi
    rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
    push_cast
    constructor
    · rw [hα, div_lt_iff₀ hba]
      have : (b - a) * i / N * N = (b - a) * i := by field_simp
      nlinarith
    · rw [hβ, le_div_iff₀ hba]
      have : (b - a) * i / N * N = (b - a) * i := by field_simp
      nlinarith
  have hcard : (Finset.univ.filter fun i : Fin N =>
      thresholdBit (a + (b - a) * i / N) x₁ ≠ thresholdBit (a + (b - a) * i / N) x₂).card ≤
      (Finset.Ioc ⌊α⌋ ⌊β⌋).card := by
    refine Finset.card_le_card_of_injOn (fun i => (i : ℤ)) (fun i hi => ?_) ?_
    · exact hmem i (Finset.mem_filter.1 hi).2
    · intro i _ j _ hij
      simp only at hij
      exact Fin.ext (by exact_mod_cast hij)
  have hαβ : α ≤ β := by
    rw [hα, hβ]
    gcongr
    exact min_le_max
  have hfloor : ((Finset.Ioc ⌊α⌋ ⌊β⌋).card : ℝ) ≤ β - α + 1 := by
    rw [Int.card_Ioc]
    rcases le_total ⌊α⌋ ⌊β⌋ with hle | hle
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (sub_nonneg.2 hle)]
      push_cast
      linarith [Int.floor_le β, Int.sub_one_lt_floor α]
    · rw [Int.toNat_eq_zero.2 (sub_nonpos.2 hle), Nat.cast_zero]
      linarith
  have hβα : β - α = N * |x₁ - x₂| / (b - a) := by
    rw [hα, hβ, ← max_sub_min_eq_abs']
    ring
  calc _ ≤ ((Finset.Ioc ⌊α⌋ ⌊β⌋).card : ℝ) := by exact_mod_cast hcard
    _ ≤ β - α + 1 := hfloor
    _ = N * |x₁ - x₂| / (b - a) + 1 := by rw [hβα]

/-- **Discrete thresholds: the probability.** For `a < b`, `N ≥ 1` and reals `x₁` and `x₂`, a
threshold `a + (b - a) i / N` with `i` uniform in `{0, …, N - 1}` gives `x₁` and `x₂` different
bits with probability at most `|x₁ - x₂| / (b - a) + 1 / N`.

Source: derived here, for the thresholds of R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell,
"Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of
Computing (STOC 2022) (read at arXiv, 2201.08430v2), proof of Lemma 3.3 (p. 8), which are drawn
there from a continuous interval. -/
theorem measureReal_thresholdBit_grid_ne_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (x₁ x₂ : ℝ) :
    (uniformOn (univ : Set (Fin N))).real
        {i | thresholdBit (a + (b - a) * i / N) x₁ ≠ thresholdBit (a + (b - a) * i / N) x₂} ≤
      |x₁ - x₂| / (b - a) + 1 / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : {i : Fin N | thresholdBit (a + (b - a) * i / N) x₁ ≠
      thresholdBit (a + (b - a) * i / N) x₂} = ↑(Finset.univ.filter fun i : Fin N =>
        thresholdBit (a + (b - a) * i / N) x₁ ≠ thresholdBit (a + (b - a) * i / N) x₂) := by
    ext i
    simp
  rw [hs, measureReal_def, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_le_iff₀ hNpos]
  calc _ ≤ N * |x₁ - x₂| / (b - a) + 1 := card_thresholdBit_grid_ne_le hab N x₁ x₂
    _ = (|x₁ - x₂| / (b - a) + 1 / N) * N := by field_simp

-- Hermite's identity with the shifts subtracted: `∑_{i < N} ⌊y - i / N⌋ = ⌊N y⌋ - (N - 1)`.
private lemma sum_floor_sub_div (y : ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ Finset.range N, ⌊y - i / N⌋ = ⌊N * y⌋ - ((N : ℤ) - 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h := Int.sum_floor_add_div (y - (N - 1) / N) N
  rw [← Finset.sum_range_reflect] at h
  have hterm : ∀ j ∈ Finset.range N,
      ⌊y - (N - 1) / N + ((N - 1 - j : ℕ) : ℝ) / N⌋ = ⌊y - j / N⌋ := by
    intro j hj
    rw [Finset.mem_range] at hj
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm] at h
  rw [h]
  have hmul : (N : ℝ) * (y - (N - 1) / N) = N * y - (((N : ℤ) - 1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [hmul, Int.floor_sub_intCast]

/-- **Discrete shifts: the count.** For `w > 0`, `N : ℕ` and reals `x₁` and `x₂`, at most
`N |x₁ - x₂| / w + 1` of the `N` shifts `u = i w / N`, `0 ≤ i < N`, put `x₁` and `x₂` in different
cells of the grid `u + wℤ` (different indices `⌊(x₁ - u) / w⌋` and `⌊(x₂ - u) / w⌋`). The proof
sums the differences of the cell indices with Hermite's identity.

Source: derived here, for the offsets of R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell,
"Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of
Computing (STOC 2022) (read at arXiv, 2201.08430v2), Algorithm 1 (p. 6), which are drawn there
from a continuous interval. -/
theorem card_floor_sub_shift_ne_le {w : ℝ} (hw : 0 < w) (N : ℕ) (x₁ x₂ : ℝ) :
    ((Finset.univ.filter fun i : Fin N =>
        ⌊(x₁ - i * w / N) / w⌋ ≠ ⌊(x₂ - i * w / N) / w⌋).card : ℝ) ≤
      N * |x₁ - x₂| / w + 1 := by
  wlog h : x₁ ≤ x₂ generalizing x₁ x₂
  · simpa only [ne_comm, abs_sub_comm] using this x₂ x₁ (le_of_not_ge h)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hcellEq : ∀ (i : ℕ) (x : ℝ), ⌊(x - i * w / N) / w⌋ = ⌊x / w - i / N⌋ := by
    intro i x
    congr 1
    field_simp
  have hmono : ∀ i : Fin N, ⌊(x₁ - i * w / N) / w⌋ ≤ ⌊(x₂ - i * w / N) / w⌋ :=
    fun i => Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) hw.le)
  have hsum : ((Finset.univ.filter fun i : Fin N =>
      ⌊(x₁ - i * w / N) / w⌋ ≠ ⌊(x₂ - i * w / N) / w⌋).card : ℤ) ≤
      ∑ i : Fin N, (⌊(x₂ - i * w / N) / w⌋ - ⌊(x₁ - i * w / N) / w⌋) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hmono i
    split_ifs with hne
    · have := lt_of_le_of_ne (hmono i) hne
      push_cast
      omega
    · omega
  have hherm : ∑ i : Fin N, (⌊(x₂ - i * w / N) / w⌋ - ⌊(x₁ - i * w / N) / w⌋) =
      ⌊N * (x₂ / w)⌋ - ⌊N * (x₁ / w)⌋ := by
    rw [Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun i => ⌊(x₂ - i * w / N) / w⌋),
      Fin.sum_univ_eq_sum_range (fun i => ⌊(x₁ - i * w / N) / w⌋)]
    simp only [hcellEq]
    rw [sum_floor_sub_div _ hN, sum_floor_sub_div _ hN]
    ring
  have hfloor : ((⌊N * (x₂ / w)⌋ - ⌊N * (x₁ / w)⌋ : ℤ) : ℝ) ≤ N * |x₁ - x₂| / w + 1 := by
    push_cast
    have e : (N : ℝ) * |x₁ - x₂| / w = N * (x₂ / w) - N * (x₁ / w) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      ring
    rw [e]
    linarith [Int.floor_le ((N : ℝ) * (x₂ / w)), Int.sub_one_lt_floor ((N : ℝ) * (x₁ / w))]
  calc _ ≤ ((⌊N * (x₂ / w)⌋ - ⌊N * (x₁ / w)⌋ : ℤ) : ℝ) := by
        rw [← hherm]
        exact_mod_cast hsum
    _ ≤ N * |x₁ - x₂| / w + 1 := hfloor

/-- **Discrete shifts: the probability.** For `w > 0`, `N ≥ 1` and reals `x₁` and `x₂`, a shift
`u = i w / N` with `i` uniform in `{0, …, N - 1}` puts `x₁` and `x₂` in different cells of the
grid `u + wℤ` (different indices `⌊(x₁ - u) / w⌋` and `⌊(x₂ - u) / w⌋`) with probability at most
`|x₁ - x₂| / w + 1 / N`.

Source: derived here, for the offsets of R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell,
"Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of
Computing (STOC 2022) (read at arXiv, 2201.08430v2), Algorithm 1 (p. 6), which are drawn there
from a continuous interval. -/
theorem measureReal_floor_sub_shift_ne_le {w : ℝ} (hw : 0 < w) {N : ℕ} (hN : 0 < N)
    (x₁ x₂ : ℝ) :
    (uniformOn (univ : Set (Fin N))).real
        {i | ⌊(x₁ - i * w / N) / w⌋ ≠ ⌊(x₂ - i * w / N) / w⌋} ≤
      |x₁ - x₂| / w + 1 / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : {i : Fin N | ⌊(x₁ - i * w / N) / w⌋ ≠ ⌊(x₂ - i * w / N) / w⌋} =
      ↑(Finset.univ.filter fun i : Fin N =>
        ⌊(x₁ - i * w / N) / w⌋ ≠ ⌊(x₂ - i * w / N) / w⌋) := by
    ext i
    simp
  rw [hs, measureReal_def, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_le_iff₀ hNpos]
  calc _ ≤ N * |x₁ - x₂| / w + 1 := card_floor_sub_shift_ne_le hw N x₁ x₂
    _ = (|x₁ - x₂| / w + 1 / N) * N := by field_simp

end Cslib.MachineLearning.PACLearning.ReplicableRounding

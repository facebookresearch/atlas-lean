/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Comparing two i.i.d. random variables with values in `{0, …, w - 1}`

For two independent, identically distributed random variables `X` and `Y` with values in
`Fin w = {0, …, w - 1}`, the probability that `X ≥ Y` is at least `1/2 + 1/(2w)`. Writing
`p i = Pr[X = i]`, it equals `∑_{j ≤ i} p i * p j = (1 + ∑ i, p i ^ 2) / 2`, and the
Cauchy–Schwarz inequality gives `∑ i, p i ^ 2 ≥ 1 / w`.

## Main results

* `half_add_le_sum_mul_of_le`: for weights `p : Fin w → ℝ` with `∑ i, p i = 1`,
  `1/2 + 1/(2w) ≤ ∑_{j ≤ i} p i * p j`.
* `IndepFun.half_add_le_measureReal_le`: for independent, identically distributed random
  variables `X Y : Ω → Fin w`, `1/2 + 1/(2w) ≤ Pr[Y ≤ X]`.

## References

* G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
  *Bioinformatics* 34(13) (2018) i13–i22, Section 3.3, Lemma 2 and Eqs. (24)–(26).
  https://doi.org/10.1093/bioinformatics/bty258
-/

open MeasureTheory

namespace ProbabilityTheory

/-- **Lower bound on the ordered sum of products of weights summing to one.** For every
`w : ℕ` and every family `p : Fin w → ℝ` with `∑ i, p i = 1`,

`1/2 + 1/(2w) ≤ ∑ i, ∑ j with j ≤ i, p i * p j`.

No sign condition on `p` is needed.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 3.3, proof of Lemma 2, Eqs. (25) and (26).
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem half_add_le_sum_mul_of_le {w : ℕ} (p : Fin w → ℝ) (hp : ∑ i, p i = 1) :
    1 / 2 + 1 / (2 * w) ≤ ∑ i, ∑ j with j ≤ i, p i * p j := by
  have hw : (0 : ℝ) < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h
      simp at hp
    · exact_mod_cast h
  have hS : ∑ i, ∑ j with j ≤ i, p i * p j = ∑ i, ∑ j, if j ≤ i then p i * p j else 0 := by
    simp only [Finset.sum_filter]
  have hT : ∑ i, ∑ j, (if i ≤ j then p i * p j else 0) =
      ∑ i, ∑ j, (if j ≤ i then p i * p j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hpair : ∀ i j : Fin w, (if j ≤ i then p i * p j else 0) + (if i ≤ j then p i * p j else 0) =
      p i * p j + (if i = j then p i * p j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h.le, not_le.mpr h, h.ne]
    · subst h
      simp
    · simp [h.le, not_le.mpr h, h.ne']
  have hsum : 2 * ∑ i, ∑ j, (if j ≤ i then p i * p j else 0) = 1 + ∑ i, p i ^ 2 := by
    calc 2 * ∑ i, ∑ j, (if j ≤ i then p i * p j else 0)
        = ∑ i, ∑ j, ((if j ≤ i then p i * p j else 0) + (if i ≤ j then p i * p j else 0)) := by
          simp only [Finset.sum_add_distrib, hT]
          ring
      _ = ∑ i, ∑ j, (p i * p j + (if i = j then p i * p j else 0)) := by
          simp only [hpair]
      _ = (∑ i, p i) * (∑ j, p j) + ∑ i, p i ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_mul_sum, sq]
      _ = 1 + ∑ i, p i ^ 2 := by
          rw [hp, one_mul]
  have hcs : (∑ i, p i) ^ 2 ≤ (Finset.univ : Finset (Fin w)).card * ∑ i, p i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hp, Finset.card_univ, Fintype.card_fin, one_pow] at hcs
  have hinv : 1 / (w : ℝ) ≤ ∑ i, p i ^ 2 := by
    rw [div_le_iff₀ hw]
    linarith
  have h2 : 1 / (2 * (w : ℝ)) = 1 / (w : ℝ) / 2 := by
    rw [div_div, mul_comm]
  rw [hS, h2]
  linarith

/-- **Probability that one of two i.i.d. variables is at least the other.** Let `(Ω, P)` be
a probability space, `w : ℕ`, and `X Y : Ω → Fin w` random variables with values in
`{0, …, w - 1}` that are independent (`IndepFun X Y P`) and identically distributed
(`IdentDistrib X Y P P`, which includes almost-everywhere measurability of `X` and `Y`). Then

`1/2 + 1/(2w) ≤ P[Y ≤ X]`,

where `P[Y ≤ X]` is the real-valued probability `P.real {ω | Y ω ≤ X ω}` of the event `X ≥ Y`.

Source: G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes",
*Bioinformatics* 34(13) (2018) i13–i22, Section 3.3, Lemma 2.
https://doi.org/10.1093/bioinformatics/bty258 -/
public theorem IndepFun.half_add_le_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ} {X Y : Ω → Fin w}
    (hind : IndepFun X Y P) (hid : IdentDistrib X Y P P) :
    1 / 2 + 1 / (2 * w) ≤ P.real {ω | Y ω ≤ X ω} := by
  classical
  set μ : Measure (Fin w) := P.map X with hμ
  have hXm : AEMeasurable X P := hid.aemeasurable_fst
  have hYm : AEMeasurable Y P := hid.aemeasurable_snd
  have hμY : P.map Y = μ := hid.map_eq.symm
  have hZ : P.map (fun ω => (X ω, Y ω)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm hYm).mp hind, hμY]
  set S : Finset (Fin w × Fin w) := Finset.univ.filter (fun q => q.2 ≤ q.1) with hSdef
  have hev : {ω | Y ω ≤ X ω} = (fun ω => (X ω, Y ω)) ⁻¹' (S : Set (Fin w × Fin w)) := by
    ext ω
    simp [hSdef]
  have hprob : P.real {ω | Y ω ≤ X ω} = (μ.prod μ).real (S : Set (Fin w × Fin w)) := by
    rw [hev, measureReal_def, measureReal_def, ← hZ,
      Measure.map_apply₀ (hXm.prodMk hYm) (S.finite_toSet.measurableSet.nullMeasurableSet)]
  have hsing : ∀ q : Fin w × Fin w, (μ.prod μ).real {q} = μ.real {q.1} * μ.real {q.2} := by
    intro q
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  have hp : ∑ i, μ.real {i} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hval : (μ.prod μ).real (S : Set (Fin w × Fin w)) =
      ∑ i, ∑ j with j ≤ i, μ.real {i} * μ.real {j} := by
    rw [← sum_measureReal_singleton, hSdef, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hsing, Finset.sum_filter]
  rw [hprob, hval]
  exact half_add_le_sum_mul_of_le (fun i => μ.real {i}) hp

end ProbabilityTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Projection bound for continuous Turán numbers

For a pattern in $\mathbb{R}^{d+1}$ and $n>0$, taking the product of an open set avoiding its
projection onto the first $d$ coordinates with $(0,n)$ gives an open set avoiding the original
pattern. Its volume is $n$ times the volume of the base. The bound also holds for $n \le 0$ by
nonnegativity, beyond the positive side lengths in the source.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Lemma 5.5 and the definition of $\Pr(P)$, p. 25. <https://math.colgate.edu/~integers/y1/y1.pdf>
* The supremum comparison uses `volumeReal_le_opxD` from
  `MathlibExt.Combinatorics.ContinuousTuran`, the former private helper
  `opxD_add_lt.volume_le_opxD` used by the increment bound.
-/

namespace MetaMathlibExt

open Set MeasureTheory in
/-- **Projection bound for the d-dimensional continuous Turán number.** Let $d$ be a natural
number, $n$ a real number and $P \subseteq \mathbb{R}^{d+1}$, and let $\Pr(P)$ be the subset of
$\mathbb{R}^d$ obtained by dropping the last coordinate of every point of $P$. Writing
$\mathrm{opx}(n, Q, k)$ for the $k$-dimensional continuous Turán number, we have
$n \cdot \mathrm{opx}(n, \Pr(P), d) \le \mathrm{opx}(n, P, d + 1)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 5.5
(`integers-2024-A1-lem-5-5`); `Pr(P)` as defined before it. -/
public theorem mul_opxD_init_le {d : ℕ} (n : ℝ) (P : Set (Fin (d + 1) → ℝ)) :
    n * opxD d n (Fin.init '' P) ≤ opxD (d + 1) n P := by
  obtain hn | hn := le_or_gt n 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (opxD_nonneg ..)).trans (opxD_nonneg ..)
  rw [mul_comm, ← le_div_iff₀ hn]
  apply Real.sSup_le _ (div_nonneg (opxD_nonneg ..) hn.le)
  rintro _ ⟨S, ⟨hS, hSn, hfree⟩, rfl⟩
  let T : Set (Fin (d + 1) → ℝ) := {x | x (Fin.last d) ∈ Ioo 0 n ∧ Fin.init x ∈ S}
  have hinit : Continuous (Fin.init : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have hT : IsOpen T := (isOpen_Ioo.preimage (continuous_apply _)).inter (hS.preimage hinit)
  have hTn : T ⊆ Icc 0 (fun _ => n) := by
    intro x hx
    exact ⟨Fin.lastCases (motive := fun i => 0 ≤ x i) hx.1.1.le (fun i => (hSn hx.2).1 i),
      Fin.lastCases (motive := fun i => x i ≤ n) hx.1.2.le (fun i => (hSn hx.2).2 i)⟩
  have hfreeT : ¬ ContainsPatternD T P := by
    rintro ⟨f, hf, hmem⟩
    apply hfree
    refine ⟨fun i => f i.castSucc, ?_, ?_⟩
    · rintro i _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hqp
      exact hf i.castSucc p hp q hq hqp
    · rintro _ ⟨p, hp, rfl⟩
      exact (hmem p hp).2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have hpre : e ⁻¹' (Ioo 0 n ×ˢ S) = T := by
    ext x
    change (x (Fin.last d) ∈ Ioo 0 n ∧ (fun i => x ((Fin.last d).succAbove i)) ∈ S) ↔
      x (Fin.last d) ∈ Ioo 0 n ∧ Fin.init x ∈ S
    rw [Fin.succAbove_last]
    rfl
  have hvol : volume.real T = n * volume.real S := by
    rw [← hpre, measureReal_def,
      (volume_preserving_piFinSuccAbove _ (Fin.last d)).measure_preimage
        (measurableSet_Ioo.prod hS.measurableSet).nullMeasurableSet]
    simp only [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hn.le, measureReal_def]
  apply (le_div_iff₀ hn).mpr
  change volume.real S * n ≤ opxD (d + 1) n P
  rw [mul_comm, ← hvol]
  exact volumeReal_le_opxD hT hTn hfreeT

end MetaMathlibExt

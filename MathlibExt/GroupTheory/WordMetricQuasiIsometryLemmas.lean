/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WordMetricQuasiIsometry
import MathlibExt.GroupTheory.WordMetricComparison

/-!
# Independence of finite word metrics under quasi-isometry

The identity between word metrics of finite generating families is a quasi-isometry: the
word-length comparison bounds both distortions and surjectivity gives covering radius zero.
Transport along this identity changes generating families on the source or on both groups.

## References

* Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes, 29 July 2022,
  Proposition 4.2.5 and Definition 4.2.7 (pp. 93–94).
* `Group.Generators.exists_wordLength_bilipschitz` supplies the comparison of word lengths.
-/

public section

namespace MathlibExt.GroupTheory

open Group (Generators)

variable {G H X ι κ : Type*} [Group G] [Group H] [PseudoMetricSpace X]

-- The identity between the two word metrics has additive and covering constants zero.
private theorem wordMetrics_quasiIsometric [Finite ι] [Finite κ]
    (P : Generators G ι) (Q : Generators G κ) :
    @Metric.QuasiIsometric G G P.normedGroup.toPseudoMetricSpace
      Q.normedGroup.toPseudoMetricSpace := by
  obtain ⟨K, hK, hCompare⟩ := P.exists_wordLength_bilipschitz Q
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨id, (K : ℝ), 0, ⟨hK', le_rfl, fun g h => ?_⟩, fun y => ⟨y, by simp⟩⟩
  change (P.wordLength (g⁻¹ * h) : ℝ) / K - 0 ≤ Q.wordLength (g⁻¹ * h) ∧
    (Q.wordLength (g⁻¹ * h) : ℝ) ≤ K * P.wordLength (g⁻¹ * h) + 0
  rw [sub_zero, div_le_iff₀ (zero_lt_one.trans_le hK'), mul_comm _ (K : ℝ), add_zero]
  exact_mod_cast hCompare (g⁻¹ * h)

/-- **Any finite generating family tests quasi-isometry to a space.** For a finite generating
family `P` of `G`, quasi-isometry to `X` for some word metric is equivalent to quasi-isometry
for the word metric of `P`, including families not indexed by `Fin n` (Löh, Proposition 4.2.5). -/
theorem wordMetricQuasiIsometricTo_iff_of_generators [Finite ι] (P : Generators G ι) :
    WordMetricQuasiIsometricTo G X ↔
      @Metric.QuasiIsometric G X P.normedGroup.toPseudoMetricSpace _ := by
  constructor
  · rintro ⟨n, Q, h⟩
    exact @Metric.QuasiIsometric.trans G G X
      P.normedGroup.toPseudoMetricSpace Q.normedGroup.toPseudoMetricSpace _
      (wordMetrics_quasiIsometric P Q) h
  · intro h
    obtain ⟨n, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp P.fg
    refine ⟨n, Q, @Metric.QuasiIsometric.trans G G X
      Q.normedGroup.toPseudoMetricSpace P.normedGroup.toPseudoMetricSpace _
      (wordMetrics_quasiIsometric Q P) h⟩

/-- **Quasi-isometric groups: some or every pair of word metrics.** Let `G` be finitely generated
and let `Q` be a finite generating family of `H`. Quasi-isometry of `G` to `H` with `Q`'s metric
is equivalent both to its holding for some pair of finite generating families of `G` and `H`
and to its holding for every pair, where the pairs are enumerated by finite index types
`Fin n`, `Fin m` (Löh, Definition 4.2.7 and Proposition 4.2.5). -/
theorem wordMetricQuasiIsometricTo_group_iff [Group.FG G] [Finite κ] (Q : Generators H κ) :
    let A := @WordMetricQuasiIsometricTo G H _ Q.normedGroup.toPseudoMetricSpace
    (A ↔ ∃ (n m : ℕ) (P : Generators G (Fin n)) (R : Generators H (Fin m)),
      @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
        R.normedGroup.toPseudoMetricSpace) ∧
    (A ↔ ∀ (n m : ℕ) (P : Generators G (Fin n)) (R : Generators H (Fin m)),
      @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
        R.normedGroup.toPseudoMetricSpace) := by
  obtain ⟨m, ⟨R⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp Q.fg
  constructor
  · constructor
    · rintro ⟨n, P, h⟩
      refine ⟨n, m, P, R, @Metric.QuasiIsometric.trans G H H
        P.normedGroup.toPseudoMetricSpace Q.normedGroup.toPseudoMetricSpace
        R.normedGroup.toPseudoMetricSpace h (wordMetrics_quasiIsometric Q R)⟩
    · rintro ⟨n, _, P, R', h⟩
      refine ⟨n, P, @Metric.QuasiIsometric.trans G H H
        P.normedGroup.toPseudoMetricSpace R'.normedGroup.toPseudoMetricSpace
        Q.normedGroup.toPseudoMetricSpace h (wordMetrics_quasiIsometric R' Q)⟩
  · constructor
    · intro h n _ P R'
      let _ := Q.normedGroup.toPseudoMetricSpace
      exact @Metric.QuasiIsometric.trans G H H
        P.normedGroup.toPseudoMetricSpace Q.normedGroup.toPseudoMetricSpace
        R'.normedGroup.toPseudoMetricSpace
        ((wordMetricQuasiIsometricTo_iff_of_generators P).mp h) (wordMetrics_quasiIsometric Q R')
    · intro h
      obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
      refine ⟨n, P, @Metric.QuasiIsometric.trans G H H
        P.normedGroup.toPseudoMetricSpace R.normedGroup.toPseudoMetricSpace
        Q.normedGroup.toPseudoMetricSpace (h n m P R) (wordMetrics_quasiIsometric R Q)⟩

end MathlibExt.GroupTheory

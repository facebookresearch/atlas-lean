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
family `P` of `G` and a pseudometric space `X`, quasi-isometry to `X` for the word metric of some
finite generating family of `G` is equivalent to quasi-isometry for the word metric of `P`,
including families not indexed by `Fin n` (Löh, Proposition 4.2.5). -/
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

/-- **Quasi-isometric groups: some pair of finite generating families.** Let `Q` be a finite
generating family of `H`. Then `G` is quasi-isometric to `H` with `Q`'s word metric exactly
when the word metrics of some finite generating families of `G` and `H` are quasi-isometric,
with the families indexed by `Fin n` and `Fin m` (Löh, Definition 4.2.7). -/
theorem wordMetricQuasiIsometricTo_iff_exists_generators [Finite κ] (Q : Generators H κ) :
    @WordMetricQuasiIsometricTo G H _ Q.normedGroup.toPseudoMetricSpace ↔
      ∃ (n m : ℕ) (P : Generators G (Fin n)) (R : Generators H (Fin m)),
        @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
          R.normedGroup.toPseudoMetricSpace := by
  constructor
  · intro h
    have hfg := @WordMetricQuasiIsometricTo.fg G H _ Q.normedGroup.toPseudoMetricSpace h
    obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp hfg
    obtain ⟨m, ⟨R⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp Q.fg
    exact ⟨n, m, P, R, @Metric.QuasiIsometric.trans G H H
      P.normedGroup.toPseudoMetricSpace Q.normedGroup.toPseudoMetricSpace
      R.normedGroup.toPseudoMetricSpace
      ((@wordMetricQuasiIsometricTo_iff_of_generators _ _ _ _
        Q.normedGroup.toPseudoMetricSpace _ P).mp h) (wordMetrics_quasiIsometric Q R)⟩
  · rintro ⟨_, _, P, R, h⟩
    exact (@wordMetricQuasiIsometricTo_iff_of_generators _ _ _ _
      Q.normedGroup.toPseudoMetricSpace _ P).mpr
      (@Metric.QuasiIsometric.trans G H H
        P.normedGroup.toPseudoMetricSpace R.normedGroup.toPseudoMetricSpace
        Q.normedGroup.toPseudoMetricSpace h (wordMetrics_quasiIsometric R Q))

/-- **Quasi-isometric groups: every pair of finite generating families.** Let `G` be finitely
generated and `Q` a finite generating family of `H`. Then `G` is quasi-isometric to `H` with
`Q`'s word metric exactly when the word metrics of every pair of generating families indexed
by `Fin n` and `Fin m` are quasi-isometric (Löh, Proposition 4.2.5 and Definition 4.2.7). -/
theorem wordMetricQuasiIsometricTo_iff_forall_generators [Group.FG G] [Finite κ]
    (Q : Generators H κ) :
    @WordMetricQuasiIsometricTo G H _ Q.normedGroup.toPseudoMetricSpace ↔
      ∀ (n m : ℕ) (P : Generators G (Fin n)) (R : Generators H (Fin m)),
        @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
          R.normedGroup.toPseudoMetricSpace := by
  constructor
  · intro h _ _ P R
    exact @Metric.QuasiIsometric.trans G H H
      P.normedGroup.toPseudoMetricSpace Q.normedGroup.toPseudoMetricSpace
      R.normedGroup.toPseudoMetricSpace
      ((@wordMetricQuasiIsometricTo_iff_of_generators _ _ _ _
        Q.normedGroup.toPseudoMetricSpace _ P).mp h) (wordMetrics_quasiIsometric Q R)
  · intro h
    obtain ⟨n, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ‹Group.FG G›
    obtain ⟨m, ⟨R⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp Q.fg
    exact (wordMetricQuasiIsometricTo_iff_exists_generators Q).mpr ⟨n, m, P, R, h n m P R⟩

end MathlibExt.GroupTheory

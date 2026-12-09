/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.CombinationIndex
public import Domains.Biology.Biophysics.Pharmacodynamics
import Mathlib.Tactic.Linarith


/-!
# Loewe additivity and the combination index

`Domains.Biology.Biophysics.LoeweAdditivity.loeweAdditivity_characterization` proves inverse-dose
uniqueness, the segment description of unit isoboles, strict decrease and the three comparisons with
an additive effect, and the positive-dose range and explicit index for Hill responses.

## Main results

* `Domains.Biology.Biophysics.LoeweAdditivity.loeweAdditivity_characterization`

## References

B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex
dose-response landscapes using an interaction potency model", Computational and Structural
Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(8),
https://doi.org/10.1016/j.csbj.2015.09.001; S. Loewe, "The problem of synergism and antagonism of
combined drugs", Arzneimittelforschung 3 (1953), 285–290.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoeweAdditivity

open MathlibExt.Biology.Biophysics.Pharmacodynamics
open Domains.Biology.Biophysics.CombinationIndex

private theorem isobole_segment (A B u v : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (0 ≤ u ∧ 0 ≤ v ∧ u / A + v / B = 1) ↔
      (u, v) ∈ segment ℝ (A, 0) (0, B) := by
  constructor
  · rintro ⟨hu, hv, huv⟩
    refine ⟨u / A, v / B, div_nonneg hu hA.le, div_nonneg hv hB.le, huv, ?_⟩
    ext <;> simp [smul_eq_mul, ne_of_gt hA, ne_of_gt hB]
  · rintro ⟨a, b, ha, hb, hab, hp⟩
    have hu : a * A = u := by simpa [smul_eq_mul] using congrArg Prod.fst hp
    have hv : b * B = v := by simpa [smul_eq_mul] using congrArg Prod.snd hp
    rw [← hu, ← hv]
    exact ⟨mul_nonneg ha hA.le, mul_nonneg hb hB.le,
      by simpa [ne_of_gt hA, ne_of_gt hB] using hab⟩

private theorem index_strictAnti (f X : Fin 2 → ℝ → ℝ) (D : Fin 2 → Set ℝ)
    (S : Set ℝ) (x : Fin 2 → ℝ)
    (hMono : ∀ j, StrictMonoOn (f j) (D j))
    (hInverse : ∀ j y, y ∈ S → X j y ∈ D j ∧ 0 < X j y ∧ f j (X j y) = y)
    (hDose : ∀ j, 0 ≤ x j) (hNonzero : 0 < x 0 ∨ 0 < x 1) :
    StrictAntiOn (combinationIndex X x) S := by
  intro a ha b hb hab
  have hX (j : Fin 2) : X j a < X j b := by
    apply ((hMono j).lt_iff_lt (hInverse j a ha).1 (hInverse j b hb).1).mp
    simpa [(hInverse j a ha).2.2, (hInverse j b hb).2.2] using hab
  have hle (j : Fin 2) : x j / X j b ≤ x j / X j a :=
    div_le_div_of_nonneg_left (hDose j) (hInverse j a ha).2.1 (hX j).le
  have hlt (j : Fin 2) (hx : 0 < x j) : x j / X j b < x j / X j a :=
    div_lt_div_of_pos_left hx (hInverse j a ha).2.1 (hX j)
  change x 0 / X 0 b + x 1 / X 1 b < x 0 / X 0 a + x 1 / X 1 a
  rcases hNonzero with hx | hx
  · exact add_lt_add_of_lt_of_le (hlt 0 hx) (hle 1)
  · exact add_lt_add_of_le_of_lt (hle 0) (hlt 1 hx)

private theorem hill_range (Emin Eupper m h y : ℝ)
    (hE : Emin < Eupper) (hm : 0 < m) (hh : 0 < h) :
    (∃ C : ℝ, 0 < C ∧ response Emin (Eupper - Emin) m h C = y) ↔
      y ∈ Set.Ioo Emin Eupper := by
  have hInc : 0 < Eupper - Emin := sub_pos.mpr hE
  constructor
  · rintro ⟨C, hC, rfl⟩
    have hlo := response_strictMonoOn (E0 := Emin) hm hh hInc
      (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hC.le hC
    rw [response_at_zero hm hh hInc.le] at hlo
    have hmh : 0 < m ^ h := Real.rpow_pos_of_pos hm h
    have hCh : 0 < C ^ h := Real.rpow_pos_of_pos hC h
    have hfrac : C ^ h / (m ^ h + C ^ h) < 1 :=
      (div_lt_one (add_pos hmh hCh)).mpr (by linarith)
    have hlt := mul_lt_mul_of_pos_left hfrac hInc
    refine ⟨hlo, ?_⟩
    rw [response_eq]
    linarith
  · intro hy
    refine ⟨inverseConcentration Emin (Eupper - Emin) m h y, ?_, ?_⟩
    · unfold inverseConcentration
      exact mul_pos hm (Real.rpow_pos_of_pos
        (div_pos (sub_pos.mpr hy.1) (by linarith [hy.2])) _)
    · exact response_inverseConcentration hm hh hInc hy.1 (by linarith [hy.2])

private theorem hill_quotient (Emin Eupper m h x y : ℝ)
    (hy : y ∈ Set.Ioo Emin Eupper) :
    x / inverseConcentration Emin (Eupper - Emin) m h y =
      (x / m) * ((y - Emin) / (Eupper - y)) ^ (-1 / h) := by
  have hr : 0 < (y - Emin) / (Eupper - y) :=
    div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  have hden : Emin + (Eupper - Emin) - y = Eupper - y := by ring
  unfold inverseConcentration
  rw [hden, show (-1 : ℝ) / h = -(1 / h) by ring, Real.rpow_neg hr.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Characterization of Loewe additivity by the combination index.** Let $S \subseteq [0, 1]$ be a
set of effects and, for each agent $j$, let $f_j$ be strictly increasing on a dose domain
$D_j \subseteq [0, \infty)$, with $X_j(y) \in D_j$, $X_j(y) > 0$ and $f_j(X_j(y)) = y$ for every
$y \in S$. Let the doses $x_0, x_1$ be nonnegative and not both zero. Then $X_j(y)$ is the unique
dose in $D_j$ with effect $y$; the unit isobole $\{u, v \ge 0 : u / X_0(y) + v / X_1(y) = 1\}$ is
the segment from $(X_0(y), 0)$ to $(0, X_1(y))$; the combination index decreases strictly on $S$;
and if it equals one at $y_L \in S$, then at $y_c \in S$ it equals, is less than, or is greater than
one exactly when $y_c = y_L$, $y_c > y_L$, or $y_c < y_L$.

For $0 \le E_{\min,j} < E_{\mathrm{upper},j} \le 1$, $m_j > 0$ and $h_j > 0$, take the Hill curves
$f_j(C) = E_{\min,j} + (E_{\mathrm{upper},j} - E_{\min,j})\, C^{h_j} / (m_j^{h_j} + C^{h_j})$ and
their inverses $X_j(y) = m_j ((y - E_{\min,j}) / (E_{\mathrm{upper},j} - y))^{1/h_j}$. Then, for
every $y$, some positive dose $C$ has $f_j(C) = y$ exactly when
$E_{\min,j} < y < E_{\mathrm{upper},j}$; and on the shared interior range
$S = (\max_j E_{\min,j}, \min_j E_{\mathrm{upper},j})$ the combination index is
$\sum_j (x_j / m_j) ((y - E_{\min,j}) / (E_{\mathrm{upper},j} - y))^{-1/h_j}$. The Hill curve, its
inverse, its monotonicity and the identical-agents case are `response`, `inverseConcentration`,
`response_strictMonoOn`, `response_inverseConcentration`, `response_eq` and
`loewe_additivity_consistency_condition`.

Sources: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex
dose-response landscapes using an interaction potency model", Computational and Structural
Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(8),
https://doi.org/10.1016/j.csbj.2015.09.001; S. Loewe, "The problem of synergism and antagonism of
combined drugs", Arzneimittelforschung 3 (1953), 285–290.

The inverse-dose uniqueness on the stated domains, strict decrease on the effect set, positive-dose
range equivalence, and extension of the Hill index identity to arbitrary real dose vectors are
derived here. -/
public theorem loeweAdditivity_characterization :
    (∀ (f X : Fin 2 → ℝ → ℝ) (D : Fin 2 → Set ℝ) (S : Set ℝ) (x : Fin 2 → ℝ)
      (hScale : S ⊆ Set.Icc 0 1)
      (hDomain : ∀ j, D j ⊆ Set.Ici 0)
      (hMono : ∀ j, StrictMonoOn (f j) (D j))
      (hInverse : ∀ j y, y ∈ S → X j y ∈ D j ∧ 0 < X j y ∧ f j (X j y) = y)
      (hDose : ∀ j, 0 ≤ x j) (hNonzero : 0 < x 0 ∨ 0 < x 1),
      (∀ j y, y ∈ S → ∀ C ∈ D j, f j C = y ↔ C = X j y) ∧
      (∀ y ∈ S, ∀ u v : ℝ,
        (0 ≤ u ∧ 0 ≤ v ∧ u / X 0 y + v / X 1 y = 1) ↔
          (u, v) ∈ segment ℝ (X 0 y, 0) (0, X 1 y)) ∧
      StrictAntiOn (combinationIndex X x) S ∧
      (∀ yL ∈ S, combinationIndex X x yL = 1 → ∀ yc ∈ S,
        (combinationIndex X x yc = 1 ↔ yc = yL) ∧
        (combinationIndex X x yc < 1 ↔ yL < yc) ∧
        (1 < combinationIndex X x yc ↔ yc < yL))) ∧
    (∀ (Emin Eupper m h : Fin 2 → ℝ)
      (hParameters : ∀ j, 0 ≤ Emin j ∧ Emin j < Eupper j ∧ Eupper j ≤ 1 ∧
        0 < m j ∧ 0 < h j),
      let f := fun j => response (Emin j) (Eupper j - Emin j) (m j) (h j)
      let X := fun j => inverseConcentration (Emin j) (Eupper j - Emin j) (m j) (h j)
      let S := Set.Ioo (max (Emin 0) (Emin 1)) (min (Eupper 0) (Eupper 1))
      (∀ j y, (∃ C : ℝ, 0 < C ∧ f j C = y) ↔ y ∈ Set.Ioo (Emin j) (Eupper j)) ∧
      (∀ (x : Fin 2 → ℝ) y, y ∈ S → combinationIndex X x y =
        (x 0 / m 0) * ((y - Emin 0) / (Eupper 0 - y)) ^ (-1 / h 0) +
        (x 1 / m 1) * ((y - Emin 1) / (Eupper 1 - y)) ^ (-1 / h 1)))
    := by
  constructor
  · intro f X D S x _hScale _hDomain hMono hInverse hDose hNonzero
    have hanti := index_strictAnti f X D S x hMono hInverse hDose hNonzero
    refine ⟨?_, ?_, hanti, ?_⟩
    · intro j y hy C hC
      simpa [(hInverse j y hy).2.2] using
        (hMono j).eq_iff_eq hC (hInverse j y hy).1
    · intro y hy u v
      exact isobole_segment (X 0 y) (X 1 y) u v
        (hInverse 0 y hy).2.1 (hInverse 1 y hy).2.1
    · intro yL hyL hL yc hyc
      refine ⟨?_, ?_, ?_⟩
      · simpa [hL, eq_comm] using hanti.eq_iff_eq hyc hyL
      · simpa [hL] using hanti.lt_iff_gt hyc hyL
      · simpa [hL] using hanti.lt_iff_gt hyL hyc
  · intro Emin Eupper m h hParameters
    dsimp only
    refine ⟨?_, ?_⟩
    · intro j y
      exact hill_range (Emin j) (Eupper j) (m j) (h j) y
        (hParameters j).2.1 (hParameters j).2.2.2.1 (hParameters j).2.2.2.2
    · intro x y hy
      have hy0 : y ∈ Set.Ioo (Emin 0) (Eupper 0) :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hy.1,
          lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
      have hy1 : y ∈ Set.Ioo (Emin 1) (Eupper 1) :=
        ⟨lt_of_le_of_lt (le_max_right _ _) hy.1,
          lt_of_lt_of_le hy.2 (min_le_right _ _)⟩
      unfold combinationIndex
      rw [hill_quotient (Emin 0) (Eupper 0) (m 0) (h 0) (x 0) y hy0,
        hill_quotient (Emin 1) (Eupper 1) (m 1) (h 1) (x 1) y hy1]

end Domains.Biology.Biophysics.LoeweAdditivity

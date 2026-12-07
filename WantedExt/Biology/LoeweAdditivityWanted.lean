/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.Pharmacodynamics
public import Domains.Biology.Biophysics.DrugInteractionReference
public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Analysis.Convex.Segment

/-! # Loewe additivity and the combination index -/

@[expose] public section

namespace WantedExt.Biology.LoeweAdditivityWanted

open MathlibExt.Biology.Biophysics.Pharmacodynamics

/-- The combination index $x_0 / X_0(y) + x_1 / X_1(y)$ of doses $x$ at effect $y$, for single-agent
inverse doses $X_j(y)$, with the convention $x / 0 = 0$. -/
noncomputable def combinationIndex (X : Fin 2 → ℝ → ℝ) (x : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  x 0 / X 0 y + x 1 / X 1 y

/-- **Loewe additivity and the combination index.** Let $S \subseteq [0, 1]$ be a set of effects
and, for each agent $j$, let $f_j$ be strictly increasing on a dose domain
$D_j \subseteq [0, \infty)$, with $X_j(y) \in D_j$, $X_j(y) > 0$ and $f_j(X_j(y)) = y$ for every
$y \in S$. Let the doses $x_0, x_1$ be nonnegative and not both zero. Then $X_j(y)$ is the unique
dose in $D_j$ with effect $y$; the unit isobole $\{u, v \ge 0 : u / X_0(y) + v / X_1(y) = 1\}$ is
the segment from $(X_0(y), 0)$ to $(0, X_1(y))$; the combination index decreases strictly on $S$;
and if it equals one at $y_L \in S$, then at $y_c \in S$ it equals, is less than, or is greater than
one exactly when $y_c = y_L$, $y_c > y_L$, or $y_c < y_L$.

For Hill curves with $0 \le E_{\min,j} < E_{\mathrm{upper},j} \le 1$, $m_j > 0$ and $h_j > 0$, the
shared interior range $S = (\max_j E_{\min,j}, \min_j E_{\mathrm{upper},j})$ lies in $[0, 1]$;
positive doses attain exactly the interior range $(E_{\min,j}, E_{\mathrm{upper},j})$; and on $S$
the combination index is
$\sum_j (x_j / m_j) ((y - E_{\min,j}) / (E_{\mathrm{upper},j} - y))^{-1/h_j}$, so a reference effect
with index one satisfies the negative-power reference equation. The Hill curve, its inverse, its
monotonicity and the identical-agents case are `response`, `inverseConcentration`,
`response_strictMonoOn`, `response_inverseConcentration`, `response_eq` and
`loewe_additivity_consistency_condition`.

Sources: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex
dose-response landscapes using an interaction potency model", Computational and Structural
Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(7), (10) and (11),
https://doi.org/10.1016/j.csbj.2015.09.001; S. Loewe, "The problem of synergism and antagonism of
combined drugs", Arzneimittelforschung 3 (1953), 285–290. -/
public theorem_wanted loeweAdditivity_characterization :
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
      (S ⊆ Set.Icc 0 1) ∧
      (∀ j y, (∃ C : ℝ, 0 < C ∧ f j C = y) ↔ y ∈ Set.Ioo (Emin j) (Eupper j)) ∧
      (∀ (x : Fin 2 → ℝ) y, y ∈ S → combinationIndex X x y =
        (x 0 / m 0) * ((y - Emin 0) / (Eupper 0 - y)) ^ (-1 / h 0) +
        (x 1 / m 1) * ((y - Emin 1) / (Eupper 1 - y)) ^ (-1 / h 1)) ∧
      (∀ (x : Fin 2 → ℝ) yL, yL ∈ S → combinationIndex X x yL = 1 →
        (x 0 / m 0) * ((yL - Emin 0) / (Eupper 0 - yL)) ^ (-1 / h 0) +
          (x 1 / m 1) * ((yL - Emin 1) / (Eupper 1 - yL)) ^ (-1 / h 1) = 1))

end WantedExt.Biology.LoeweAdditivityWanted

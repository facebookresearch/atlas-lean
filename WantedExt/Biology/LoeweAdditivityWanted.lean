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

/-- The dose-normalized sum for two agents, indexed by `0` and `1`. Its interpretation as a
combination index requires positive single-agent inverse doses at the effect `y`. -/
noncomputable def combinationIndex (X : Fin 2 → ℝ → ℝ) (x : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  x 0 / X 0 y + x 1 / X 1 y

/-- Loewe additivity on a common attainable effect scale in `[0, 1]`: strictly increasing
single-agent curves determine positive inverse doses, the unit combination-index isobole is
the segment joining the two single-agent doses, and the index decreases strictly with effect.
Given an admissible reference with index one, an observed effect is equal to, greater than,
or less than that reference exactly when its index is equal to, less than, or greater than one.

The Hill specialization uses the existing baseline-plus-increment response, with increment
`Eupper - Emin`, and its inverse concentration. It gives the negative-power reference equation
on the shared interior range. Positive doses attain precisely each single-agent interior range;
an observed effect outside either range therefore has no positive inverse dose for CI evaluation.
Existence of a reference for distinct agents is conditional, rather than implied by monotonicity.
Nonnegative doses with at least one positive and positive inverse doses exclude zero-denominator
and zero-dose degeneracies. Identical agents have the single-agent response at the pooled dose.

Sources: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in
complex dose-response landscapes using an interaction potency model", Computational and
Structural Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (2)–(11) and Figure 1,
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
      (∀ j, StrictMonoOn (f j) (Set.Ici 0)) ∧
      (∀ j y, y ∈ S → 0 < X j y ∧ f j (X j y) = y ∧
        X j y = m j * ((y - Emin j) / (Eupper j - y)) ^ (1 / h j)) ∧
      (∀ j C, 0 ≤ C → f j C = Emin j + (Eupper j - Emin j) *
        ((C / m j) ^ h j / (1 + (C / m j) ^ h j))) ∧
      (∀ j y, (∃ C : ℝ, 0 < C ∧ f j C = y) ↔ y ∈ Set.Ioo (Emin j) (Eupper j)) ∧
      (∀ (x : Fin 2 → ℝ) y, y ∈ S → combinationIndex X x y =
        (x 0 / m 0) * ((y - Emin 0) / (Eupper 0 - y)) ^ (-1 / h 0) +
        (x 1 / m 1) * ((y - Emin 1) / (Eupper 1 - y)) ^ (-1 / h 1)) ∧
      (∀ (x : Fin 2 → ℝ) yL, yL ∈ S → combinationIndex X x yL = 1 →
        (x 0 / m 0) * ((yL - Emin 0) / (Eupper 0 - yL)) ^ (-1 / h 0) +
          (x 1 / m 1) * ((yL - Emin 1) / (Eupper 1 - yL)) ^ (-1 / h 1) = 1 ∧
        yL < min (Eupper 0) (Eupper 1))) ∧
    (∀ (Emin Eupper m h x1 x2 : ℝ)
      (hParameters : 0 ≤ Emin ∧ Emin < Eupper ∧ Eupper ≤ 1 ∧ 0 < m ∧ 0 < h)
      (hDose : 0 ≤ x1 ∧ 0 ≤ x2) (hNonzero : 0 < x1 ∨ 0 < x2),
      let X := inverseConcentration Emin (Eupper - Emin) m h
      (∀ yL : ℝ, (Emin < yL ∧ yL < Eupper ∧ x1 / X yL + x2 / X yL = 1) ↔
        yL = response Emin (Eupper - Emin) m h (x1 + x2)) ∧
      response Emin (Eupper - Emin) m h (x1 + x2) =
        Emin + (Eupper - Emin) *
          (((x1 + x2) / m) ^ h / (1 + ((x1 + x2) / m) ^ h)))

end WantedExt.Biology.LoeweAdditivityWanted

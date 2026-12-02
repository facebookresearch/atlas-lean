/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.Covering
import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence

/-! # Equivalence of the two covering formulations of Hadwiger's conjecture -/

namespace ConvexCovering

open Set

/-- Increasing the index set of an interior-translate cover preserves coverage. -/
private lemma interiorTranslates_mono_count {n q r : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hqr : q ≤ r) (h : CoveredByInteriorTranslates K q) : CoveredByInteriorTranslates K r := by
  obtain ⟨v, hv⟩ := (coveredByTranslates_iff (q := q) K (interior K)).mp h
  let w (j : Fin r) : EuclideanSpace ℝ (Fin n) :=
    if hj : j.val < q then v (j.castLT hj) else 0
  apply (coveredByTranslates_iff (q := r) K (interior K)).mpr
  refine ⟨w, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hv x hx
  have hw : w (i.castLE hqr) = v i := by
    change (if hi : i.val < q then v ⟨i.val, hi⟩ else 0) = v i
    rw [dite_eq_left i.isLt]
  exact ⟨i.castLE hqr, by simpa only [hw] using hi⟩

/-- **Two equivalent formulations of Hadwiger's covering conjecture.** The following statements
are equivalent: for every $n \ge 1$, every convex body $K \subseteq \mathbb{R}^n$ is covered by at
most $2^n$ homothets $v_i + r_i K$ with $v_i \in \mathbb{R}^n$ and $0 < r_i < 1$; and for every
$n \ge 1$, every convex body $K \subseteq \mathbb{R}^n$ is covered by $2^n$ translates of its
interior $\operatorname{int} K$, repetitions allowed.

Source: Bezdek and Khan, arXiv:1602.06040v2, introduction; Arman, Kaire and Prymak,
arXiv:2510.25968v3, introduction. The left side is the explicit closed formulation,
not an assumed OpenConjectures declaration. -/
public lemma homothetInteriorTranslateFormulationsEquivalent :
    (∀ n : ℕ, 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
      ∃ q : ℕ, q ≤ 2 ^ n ∧ CoveredBySmallerPositiveHomothets K q) ↔
      ∀ n : ℕ, 0 < n → UniformInteriorTranslateBound n (2 ^ n) := by
  have fixedCount (n : ℕ) (hn : 0 < n) (K : Set (EuclideanSpace ℝ (Fin n)))
      (hK : IsConvexBody K) (q : ℕ) :
      CoveredBySmallerPositiveHomothets K q ↔ CoveredByInteriorTranslates K q :=
    (directionalHomothetFormulationsEquivalent n hn K hK q).symm.trans
      (directionalInteriorFormulationsEquivalent n hn K hK q)
  constructor
  · intro h n hn K hK
    obtain ⟨q, hq, hcover⟩ := h n hn K hK
    exact interiorTranslates_mono_count hq ((fixedCount n hn K hK q).mp hcover)
  · intro h n hn K hK
    exact ⟨2 ^ n, le_rfl, (fixedCount n hn K hK (2 ^ n)).mpr (h n hn K hK)⟩

end ConvexCovering

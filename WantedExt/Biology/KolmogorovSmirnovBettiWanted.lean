/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.GraphFiltrationWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace WantedExt.Biology.KolmogorovSmirnovBettiWanted

open WantedExt.Biology.GraphFiltrationWanted

/-- The finite sample set `W`: `0` together with every off-diagonal weight of `w₁` and `w₂`. -/
noncomputable def ksLevels {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) : Finset ℝ := by
  classical
  exact
    insert 0
      ((Finset.univ.filter (fun e : Sym2 V => ¬e.IsDiag)).image w₁ ∪
        (Finset.univ.filter (fun e : Sym2 V => ¬e.IsDiag)).image w₂)

/-- Absolute difference of the degree-`j` Betti numbers of the two binary networks at `t`. -/
noncomputable def ksDiff {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  |(bettiCurve w₁ j t : ℝ) - bettiCurve w₂ j t|

/-- The finitely many absolute Betti-number differences over the sample set `W`. -/
noncomputable def ksValues {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) : Finset ℝ := by
  classical
  exact (ksLevels w₁ w₂).image (ksDiff w₁ w₂ j)

/-- The Kolmogorov–Smirnov distance between the degree-`j` Betti curves: the supremum over
thresholds `ε ≥ 0` of the absolute difference of the Betti numbers. -/
noncomputable def ksDistance {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) : ℝ :=
  sSup (ksDiff w₁ w₂ j '' Set.Ici 0)

/-- **Kolmogorov–Smirnov distance between Betti curves of two graph filtrations.** For two
weightings `w₁`, `w₂` with pairwise distinct positive off-diagonal weights on the same finite
nonempty vertex type, and `j ∈ {0, 1}`, the Kolmogorov–Smirnov distance `D_KS` between the
degree-`j` Betti curves equals the maximum of the absolute Betti-number difference over the
finite set `W` of `0` and all edge weights of both graphs, so the supremum is attained.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Kolmogorov–Smirnov distance”.
https://doi.org/10.1162/netn_a_00091 -/
public theorem_wanted kolmogorov_smirnov_betti_distance {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (w₁ w₂ : Sym2 V → ℝ)
    (hpositive₁ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₁ e)
    (hpositive₂ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₂ e)
    (hdistinct₁ : Set.InjOn w₁ {e : Sym2 V | ¬e.IsDiag})
    (hdistinct₂ : Set.InjOn w₂ {e : Sym2 V | ¬e.IsDiag})
    (j : ℕ) (hj : j ≤ 1) :
    1 ≤ Fintype.card V ∧
    ksDistance w₁ w₂ j =
      (ksValues w₁ w₂ j).max' (Finset.image_nonempty.mpr ⟨0, by simp [ksLevels]⟩) ∧
    ∃ t ∈ ksLevels w₁ w₂, ksDistance w₁ w₂ j = ksDiff w₁ w₂ j t

end WantedExt.Biology.KolmogorovSmirnovBettiWanted

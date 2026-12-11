/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.GDelta.Basic
public import MathlibExt.Analysis.Calculus.SmoothUnitInterval

@[expose] public section

open Set

namespace Real.SmoothUnitInterval

/-- In the topology of uniform convergence of every derivative on the closed unit interval,
there is a dense $G_\delta$ set of smooth real functions that are real analytic nowhere.
At either endpoint, analyticity means agreement with a power series on a relative neighborhood;
only containment of the dense $G_\delta$ in the nowhere-analytic class is asserted.

Source: F. Paulin, *Topologie, analyse et calcul différentiel*, §5.7, proof of Théorème 5.50,
pp. 176–177 (the interval category theorem of Morgenstern). -/
public theorem_wanted exists_dense_Gδ_nowhere_analytic :
    ∃ G : Set SmoothUnitInterval, Dense G ∧ IsGδ G ∧
      ∀ f ∈ G, ∀ x : Icc (0 : ℝ) 1,
        ¬ AnalyticWithinAt ℝ (IccExtend zero_le_one f.toFun) (Icc 0 1) x

end Real.SmoothUnitInterval

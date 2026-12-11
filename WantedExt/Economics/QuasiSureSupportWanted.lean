/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Quasi-sure support of a family of laws -/

namespace WantedExt.Economics.QuasiSureSupport

open MeasureTheory Set

/-- On Euclidean space $E=\mathbb R^d$ with its Borel sigma-algebra, let $\mathcal R$ be any
nonempty family of probability measures. Its support is the intersection of all closed sets
$A\subseteq E$ with $R(A)=1$ for every $R\in\mathcal R$. The intersection is itself such a set
and is contained in every other such set. The family need not be countable, and $d=0$ is allowed.

For a nonempty family $\mathcal P$ of probability measures on any measurable space and a
measurable map $X$ to $E$, the quasi-sure support of $X$ is the support of the image family of
pushforward laws. It is the least closed $A\subseteq E$ with $P(X^{-1}(A))=1$ for every
$P\in\mathcal P$.

Source: B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*,
Ann. Appl. Probab. 25(2) (2015), 823–859, <https://doi.org/10.1214/14-AAP1011>,
§4.1, Lemma 4.2 (arXiv:1305.6008v3, PDF pp. 18–19). -/
public theorem_wanted quasiSureSupport_isLeast (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let carriers (ℛ : Set (ProbabilityMeasure E)) : Set (Set E) :=
      {A | IsClosed A ∧ ∀ R ∈ ℛ, (R : Measure E) A = 1}
    let support (ℛ : Set (ProbabilityMeasure E)) : Set E := ⋂₀ carriers ℛ
    (∀ ℛ : Set (ProbabilityMeasure E), ℛ.Nonempty → IsLeast (carriers ℛ) (support ℛ)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (priors : Set (ProbabilityMeasure Ω)), priors.Nonempty →
        ∀ X : Ω → E, Measurable X →
          IsLeast {A : Set E | IsClosed A ∧ ∀ P ∈ priors, (P : Measure Ω) (X ⁻¹' A) = 1}
            (support ((fun P : ProbabilityMeasure Ω => P.map X) '' priors))

end WantedExt.Economics.QuasiSureSupport

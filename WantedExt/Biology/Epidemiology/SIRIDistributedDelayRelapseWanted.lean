/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse

/-!
# Threshold stability of the delayed SIRI model

The phase space uses continuous, componentwise nonnegative histories on `[-h,0]`, not just
initial points. Stability measures the whole finite history. The stability region is the
interior of the feasible population simplex, whereas positive invariance includes its upper
face. In particular, the endemic equilibrium need not attract a disease-free history.

Source: A. Elazzouzi, A. Lamrani Alaoui, M. Tilioua and D. F. M. Torres, *Analysis of a SIRI
Epidemic Model with Distributed Delay and Relapse*, Stat. Optim. Inf. Comput. 7 (2019),
545–557, doi:10.19139/soic-2310-5070-831, Theorems 1, 3 and 4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted

open Set Filter Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
open scoped Topology

/-- The history is nonnegative throughout `[-h,0]` and all three compartments are strictly
positive at its right endpoint (§2). Continuity is required by `IsSolution`. -/
def AdmissibleHistory (K : Kernel) (x : ℝ → State) : Prop :=
  (∀ θ ∈ Icc (-K.h) 0, 0 ≤ x θ) ∧ 0 < (x 0).1 ∧ 0 < (x 0).2.1 ∧ 0 < (x 0).2.2

/-- Every solution of (1) with admissible initial history stays strictly positive. If the
initial total is at most `Λ/μ`, the same bound holds at every nonnegative time (Theorem 1). -/
theorem_wanted positive_invariant (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (x : ℝ → State) (hx : IsSolution p K f x) (hφ : AdmissibleHistory K x) :
    ∀ t ≥ 0, 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 ∧
      ((x 0).1 + (x 0).2.1 + (x 0).2.2 ≤ p.Λ / p.μ →
        (x t).1 + (x t).2.1 + (x t).2.2 ≤ p.Λ / p.μ)

/-- Solutions with admissible histories whose current state has total population strictly below
`Λ/μ`: precisely the positive interior used in the Lyapunov argument in §§4.2–4.3. -/
def InteriorSolution (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (x : ℝ → State) : Prop :=
  IsSolution p K f x ∧ AdmissibleHistory K x ∧ (x 0).1 + (x 0).2.1 + (x 0).2.2 < p.Λ / p.μ

/-- Lyapunov stability and global attraction relative to the feasible interior: sufficiently
close initial histories (uniformly on `[-h,0]`) stay close at every nonnegative time, and every
interior solution tends to the equilibrium. The product distance is the maximum component
distance, the componentwise form of the history sup norm (§2). -/
def GloballyAsymptoticallyStable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (e : State) : Prop :=
  (∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x, InteriorSolution p K f x →
    (∀ θ ∈ Icc (-K.h) 0, dist (x θ) e < η) → ∀ t ≥ 0, dist (x t) e < ε) ∧
    ∀ x, InteriorSolution p K f x → Tendsto x atTop (𝓝 e)

/-- The disease-free equilibrium `(Λ/μ,0,0)` is globally asymptotically stable relative to
the positive feasible interior if and only if `R₀ ≤ 1`, including equality. Theorem 3, §4.2. -/
theorem_wanted diseaseFree_stable_iff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) :
    GloballyAsymptoticallyStable p K f (diseaseFree p) ↔ reproductionNumber p f ≤ 1

/-- When `R₀ > 1`, the positive equilibrium is globally asymptotically stable relative to
the positive feasible interior (Theorem 4, §4.3). `existsUnique_endemic` proves that such an
equilibrium exists and is unique. -/
theorem_wanted endemic_stable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (hR : 1 < reproductionNumber p f) (e : State) (he : IsEndemic p f e) :
    GloballyAsymptoticallyStable p K f e

end WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted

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

open Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
open Set

/-- Every continuous history on `[-h,0]` that is nonnegative throughout and strictly positive
in all three compartments at zero extends to a solution for all `t ≥ 0`. The solution agrees
with the prescribed history at every time in `[-h,0]`, including both endpoints. The delay
density is normalized and `f` satisfies (H1)–(H3), is `C¹` in the interior and continuous on the
closed nonnegative quadrant (`IsIncidence`). Elazzouzi et al., §§2–3, pp. 547–548. -/
theorem_wanted global_existence (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (φ : ℝ → State) (hcont : ContinuousOn φ (Icc (-K.h) 0)) (hφ : AdmissibleHistory K φ) :
    ∃ x : ℝ → State, EqOn x φ (Icc (-K.h) 0) ∧ IsSolution p K f x

/-- Every solution of (1) with nonnegative history on `[-h,0]` and all components positive at
zero stays strictly positive. If the initial total is at most `Λ/μ`, the same bound holds at
every nonnegative time. The incidence satisfies (H1)–(H3), is `C¹` in the interior and is
continuous on the closed nonnegative quadrant (`IsIncidence`). Elazzouzi et al., Theorem 1. -/
theorem_wanted positive_invariant (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (x : ℝ → State) (hx : IsSolution p K f x) (hφ : AdmissibleHistory K x) :
    ∀ t ≥ 0, 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 ∧
      ((x 0).1 + (x 0).2.1 + (x 0).2.2 ≤ p.Λ / p.μ →
        (x t).1 + (x t).2.1 + (x t).2.2 ≤ p.Λ / p.μ)

/-- The disease-free equilibrium `(Λ/μ,0,0)` is globally asymptotically stable relative to
the positive feasible interior if and only if `R₀ ≤ 1`, including equality. The incidence
satisfies (H1)–(H3), is `C¹` in the interior and is continuous on the closed nonnegative
quadrant (`IsIncidence`). Elazzouzi et al., §4.2, Theorem 3. -/
theorem_wanted diseaseFree_stable_iff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) :
    GloballyAsymptoticallyStable p K f (diseaseFree p) ↔ reproductionNumber p f ≤ 1

/-- When `R₀ > 1`, the positive equilibrium is globally asymptotically stable relative to
the positive feasible interior. The incidence satisfies (H1)–(H3), is `C¹` in the interior and
is continuous on the closed nonnegative quadrant (`IsIncidence`). `existsUnique_endemic`
proves existence and uniqueness of this equilibrium. Elazzouzi et al., §4.3, Theorem 4. -/
theorem_wanted endemic_stable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (hR : 1 < reproductionNumber p f) (e : State) (he : IsEndemic p f e) :
    GloballyAsymptoticallyStable p K f e

end WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted

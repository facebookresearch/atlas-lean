/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.LactateDamageCompactness

/-!
# Weak-control compactness in the lactate–damage state system

This states the compactness and identification step of the direct method. It is independent
of whether the sequence minimizes any cost. The result is a proof target, not a Lean theorem.
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LactateDamageCompactnessWanted

/-- **Compactness and identification under weak convergence of controls.** Assume (H1)–(H9)
for the fixed lactate–damage model on a bounded `C²` domain, the source's admissible box with
nonnegative lactate-targeting controls, and admissible `χₙ` and `χ`. Assume `χₙ,₁ ⇀ χ₁` in
`L²(0,T;H¹(Ω))`, both controls converge weak-* in `L∞(Q)`, and `sₙ` is a weak solution for `χₙ`.
There is an increasing subsequence of these states converging to a weak solution of the same
four equations for `χ`, with uniform strict damage separation along the subsequence and at the
limit. The phase and damage converge strongly in `C([0,T];L²(Ω)) ∩ L²(0,T;H¹(Ω))`, displacement
in `C([0,T];H¹₀(Ω)^d)`, and lactate in `C([0,T];(H¹(Ω))') ∩ L²(Q)`. Terminal lactate and the
lactate trace in the Robin term converge weakly in their respective `L²` spaces.

Sources: G. Cavalleri and A. Miranville, arXiv:2503.17049v1, Theorem 2.6 (ii), Proposition 2.8,
and the first part of the proof of Theorem 3.1, including (3.5)–(3.8); G. Cavalleri, PhD thesis,
Università di Pavia, §5.2.2, Theorem 5.18 proof, (5.2.12)–(5.2.25). Their compactness and
identification steps use bounded admissible controls, not the minimizing-sequence property.
The nonnegative lower bound on `χ₂` is kept as in the existing model's proof targets. -/
public theorem_wanted weakControl_subsequence_isWeakSolution {d : ℕ} (P : Model d)
    (hP : P.Hypotheses) (Ad : AdmissibleData d) (hAd : Ad.Hypotheses P)
    (hlo₂ : ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ Ad.lo₂ y.1 y.2)
    (χs : ℕ → ControlProfiles d) (χ : ControlProfiles d)
    (hχs : ∀ n, χs n ∈ Ad.admissible P) (hχ : χ ∈ Ad.admissible P)
    (hχweak : P.WeakControlConvergence χs χ)
    (states : ℕ → State d) (hstates : ∀ n, P.IsWeakSolution (χs n) (states n)) :
    ∃ (r : ℕ → ℕ) (s : State d), StrictMono r ∧ P.IsWeakSolution χ s ∧
      P.CompactStateConvergence (fun n ↦ states (r n)) s ∧
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
        (∀ n, ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
          a ≤ (states (r n)).z y.1 y.2 ∧ (states (r n)).z y.1 y.2 ≤ b) ∧
        ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), a ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ b

end WantedExt.Biology.CancerGenomics.LactateDamageCompactnessWanted

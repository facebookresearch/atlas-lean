/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.DistributionDistinguishing

public section

universe u v w

open ProbabilityTheory

namespace WantedExt.Probability.DistributionDistinguishingWanted

/-- A distribution distinguishing problem is a pair of normalized discrete laws, null and
alternative, on the same observation type. A randomized test sees only the observation; its
experiment samples from the law selected by the hypothesis bit. Acceptance is the probability
of output `true`, and advantage is the absolute difference of alternative and null acceptance
probabilities. Applying a common deterministic map or discrete Markov kernel to both laws and
then testing agrees with composing that transformation with the test, including its advantage.
The family `P` permits observation types `X i` and transformed types `Y i` to vary with the index.
No countability or finiteness of these types, computation model, encoding, or resource bound is
assumed: discreteness and normalization are supplied by `PMF`.

Sources: O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge University
Press, 2008; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023. -/
theorem_wanted distributionDistinguishing_spec
    {ι : Type u} {X : ι → Type v} {Y : ι → Type w}
    (P : (i : ι) → DistinguishingProblem (X i)) (i : ι) :
    (P i).law false = (P i).null ∧
    (P i).law true = (P i).alternative ∧
    (∀ (c : Bool) (A : X i → PMF Bool),
      (P i).experiment c A = ((P i).law c).bind A) ∧
    (∀ (c : Bool) (A : X i → PMF Bool),
      (P i).acceptance c A = ((P i).experiment c A true).toReal) ∧
    (∀ (A : X i → PMF Bool),
      (P i).advantage A =
        |(((P i).alternative.bind A) true).toReal - (((P i).null.bind A) true).toReal|) ∧
    (∀ (f : X i → Y i),
      ((P i).map f).null = (P i).null.map f ∧
      ((P i).map f).alternative = (P i).alternative.map f) ∧
    (∀ (K : X i → PMF (Y i)),
      ((P i).bind K).null = (P i).null.bind K ∧
      ((P i).bind K).alternative = (P i).alternative.bind K) ∧
    (∀ (f : X i → Y i) (c : Bool) (B : Y i → PMF Bool),
      ((P i).map f).experiment c B = (P i).experiment c (B ∘ f)) ∧
    (∀ (K : X i → PMF (Y i)) (c : Bool) (B : Y i → PMF Bool),
      ((P i).bind K).experiment c B =
        (P i).experiment c (fun x ↦ (K x).bind B)) ∧
    (∀ (f : X i → Y i) (B : Y i → PMF Bool),
      ((P i).map f).advantage B = (P i).advantage (B ∘ f)) ∧
    (∀ (K : X i → PMF (Y i)) (B : Y i → PMF Bool),
      ((P i).bind K).advantage B = (P i).advantage (fun x ↦ (K x).bind B))

end WantedExt.Probability.DistributionDistinguishingWanted

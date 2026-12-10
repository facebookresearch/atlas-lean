/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Sketching.MinHash
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.MinHashSignatureWanted

open MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Sketching.MinHash
open scoped unitInterval

/-- For nonempty sets of DNA `q`-grams, the number `K` of agreeing coordinates in
MinHash signatures formed with mutually independent uniform permutations has law
`Binomial(s, J)`, where `J` is the Jaccard coefficient. For `s > 0`, `K / s` has
expectation `J` and variance `J * (1 - J) / s`.

The alphabet `Fin 4` encodes `A, C, G, T`, respectively, and `Fin q → Fin 4` is
the finite universe of `q`-grams, with any chosen linear order. The permutation
measurable space has measurable singletons, and `HasLaw` includes almost-everywhere
measurability. Positive signature length is required only for the estimator claims.
The existing MinHash collision probability theorem supplies the single-coordinate
probability.

Sources: J. Quedenfeld and S. Rahmann, "Variant tolerant read mapping using
min-hashing" (2017), Section 2, https://doi.org/10.48550/arXiv.1702.01703;
C. Jain, A. Dilthey, S. Koren, S. Aluru and A. M. Phillippy, "A Fast Approximate
Algorithm for Mapping Long Reads to Large Reference Databases", Journal of
Computational Biology 25 (2018), 766–779, https://doi.org/10.1089/cmb.2018.0036;
A. Z. Broder, "On the resemblance and containment of documents" (1997), 21–29,
https://doi.org/10.1109/SEQUEN.1997.666900. -/
theorem_wanted signatureAgreement_binomial
    (q s : ℕ) (hq : 1 ≤ q) [LinearOrder (Fin q → Fin 4)]
    [MeasurableSpace (Equiv.Perm (Fin q → Fin 4))]
    [MeasurableSingletonClass (Equiv.Perm (Fin q → Fin 4))]
    (Q Q' : Finset (Fin q → Fin 4)) (hQ : Q.Nonempty) (hQ' : Q'.Nonempty)
    (J : unitInterval) (hJ : (J : ℝ) = (Q ∩ Q').card / ((Q ∪ Q').card : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Fin s → Ω → Equiv.Perm (Fin q → Fin 4))
    (h_indep : iIndepFun π μ)
    (h_uniform : ∀ r : Fin s, HasLaw (π r) (uniformOn Set.univ) μ) :
    let K : Ω → ℕ := fun ω =>
      (Finset.univ.filter fun r : Fin s => minHash (π r ω) Q = minHash (π r ω) Q').card
    HasLaw K (binomial s J) μ ∧
      (0 < s →
        (∫ ω, (K ω : ℝ) / (s : ℝ) ∂μ) = (J : ℝ) ∧
        variance (fun ω => (K ω : ℝ) / (s : ℝ)) μ =
          (J : ℝ) * (1 - (J : ℝ)) / (s : ℝ))

end WantedExt.Biology.MinHashSignatureWanted

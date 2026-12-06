/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.Semantics.LTS.Bisimulation

public section

namespace Cslib.LTS

open scoped Ordinal

/-- **Observational equivalence by stratification.** For processes `P` and observation labels
`I`, let `L.Tr p i p'` mean that the observation relation indexed by `i` relates `p` to `p'`.
The zeroth stratum is universal. At depth `n + 1`, transitions from either process must have
same-label matches whose targets are related at depth `n`, with the first process's target
first in both matching clauses. The matching operator is `bisimulationStep L L`, and the
finite strata are its iterates starting at the universal relation. Observational equivalence
is membership at every finite depth, hence the omega stratum and the intersection of these
iterates. Image-finiteness means that each process has finitely many targets for each label;
it is not required for this characterization.

Source: Matthew Hennessy and Robin Milner, "Algebraic Laws for Nondeterminism and
Concurrency", Journal of the ACM 32(1):137–161, 1985, §2.1, p. 139,
https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf.
The strata and operator use CSLib's `BisimilarityApprox` and `bisimulationStep`, as in
`BisimilarityApprox.natCast_eq_iterate` and `BisimilarityApprox.omega_iff`. -/
theorem_wanted observationalEquivalence_stratification {P I : Type*} (L : LTS P I) :
    HomBisimilarityApprox L 0 = ⊤ ∧
    (∀ (n : ℕ) (p q : P),
      HomBisimilarityApprox L (n + 1 : ℕ) p q ↔
        ∀ i : I,
          (∀ p', L.Tr p i p' →
            ∃ q', L.Tr q i q' ∧ HomBisimilarityApprox L n p' q') ∧
          (∀ q', L.Tr q i q' →
            ∃ p', L.Tr p i p' ∧ HomBisimilarityApprox L n p' q')) ∧
    (∀ (S : P → P → Prop) (p q : P),
      bisimulationStep L L S p q ↔
        ∀ i : I,
          (∀ p', L.Tr p i p' → ∃ q', L.Tr q i q' ∧ S p' q') ∧
          (∀ q', L.Tr q i q' → ∃ p', L.Tr p i p' ∧ S p' q')) ∧
    (∀ n : ℕ, HomBisimilarityApprox L n = (bisimulationStep L L)^[n] ⊤) ∧
    (∀ p q : P, HomBisimilarityApprox L ω p q ↔
      ∀ n : ℕ, HomBisimilarityApprox L n p q) ∧
    (HomBisimilarityApprox L ω = ⨅ n : ℕ, (bisimulationStep L L)^[n] ⊤) ∧
    (L.ImageFinite ↔ ∀ (p : P) (i : I), {p' : P | L.Tr p i p'}.Finite)

end Cslib.LTS

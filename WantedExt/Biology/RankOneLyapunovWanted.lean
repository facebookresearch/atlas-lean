/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.RankOneLyapunov.Common

/-! # The general locally Lipschitz rank-one Lyapunov equivalence -/

open Domains.Biology.SystemsBiology.RankOneLyapunov

@[expose] public section

namespace WantedExt.Biology.RankOneLyapunov

/-- For a general locally Lipschitz candidate, common weak Dini decrease implies
weak Dini decrease for every member of the closed Jacobian cone. Both tests are
on the ambient rate space, as in Methods Definition 1. Pairing them with the
same stoichiometric zero set gives the robust/common equivalence. When AS1 holds,
that zero set can equivalently be the joint generator kernel; without such a
condition the kernel equality is not part of this statement.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and Definition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/); [S1 Text §1.2 and Lemma A-1](https://doi.org/10.1371/journal.pcbi.1007681.s001).

At differentiability points the derivative is linear and the generator signs
sum with nonnegative weights. For each fixed cone matrix, extend the smooth-point
inequality to all points by Rademacher's theorem and the Clarke derivative
bound in Lemma A-1. This does not assume subadditivity of a general pointwise
Dini derivative. The other direction is already proved. -/
theorem_wanted coneDecrease_of_commonDecrease {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ)
    (Γ : Matrix (Fin n) (Fin m) ℝ) (V : (Fin m → ℝ) → ℝ) (hV : LocallyLipschitz V)
    (h : CommonDecrease A Γ V) : ConeDecrease A Γ V

end WantedExt.Biology.RankOneLyapunov

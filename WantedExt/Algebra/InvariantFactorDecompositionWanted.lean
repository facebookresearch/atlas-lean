/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import MathlibExt.LinearAlgebra.SmithNormalForm

@[expose] public section

namespace MathlibExt.Algebra.InvariantFactorDecompositionWanted

/-- **Structure theorem in invariant-factor form.** Every finitely generated module `M` over a
principal ideal domain `R` is `R`-linearly isomorphic to a free module of rank `r` together with
finitely many quotients `R / (a i)`, where the invariant factors `a i` are nonzero nonunits and
form a divisibility chain. Finite products represent the finite direct sums; `r` and `k` may be
zero.

Sources: Keith Conrad, *Modules over a PID*, Theorem 2.14, Corollary 2.16 and Theorem 4.1,
https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf;
Paul Garrett, *Abstract Algebra*, course notes 2023–24, §10.1, Theorem 1.0.1 and §§11.4–11.5,
https://www-users.cse.umn.edu/~garrett/m/algebra/. -/
public theorem_wanted exists_invariantFactorDecomposition
    {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r k : ℕ) (a : Fin k → R),
      (∀ i, a i ≠ 0) ∧ (∀ i, ¬ IsUnit (a i)) ∧
      (∀ i j : Fin k, i ≤ j → a i ∣ a j) ∧
      Nonempty (M ≃ₗ[R] (Fin r → R) × (∀ i, R ⧸ Ideal.span ({a i} : Set R)))

end MathlibExt.Algebra.InvariantFactorDecompositionWanted

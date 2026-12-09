/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Physics.OccupationKets
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The occupation shifts realize the bosonic ladder relations -/

namespace WantedExt.Physics

/-- For a nonempty finite label type `K`, let `creation` and `annihilation` be the occupation
shifts on the finite-particle domain `(K → ℕ) →₀ ℂ`: complex-linear endomorphisms sending the
occupation ket `Finsupp.single n 1` to `(√(n k + 1) : ℂ) • Finsupp.single (n + Pi.single k 1) 1`
(creation), and to `(√(n k) : ℂ) • Finsupp.single (n - Pi.single k 1) 1` when `0 < n k` and to
`0` when `n k = 0` (annihilation). Such operators exist and are unique, by
`MathlibExt.Physics.occupationKets_ladderMaps`. Then, with `[A, B] = A * B - B * A` where
multiplication of endomorphisms is composition, for all `k j : K`,
`annihilation k * creation j - creation j * annihilation k = if k = j then 1 else 0`,
`annihilation k * annihilation j - annihilation j * annihilation k = 0`, and
`creation k * creation j - creation j * creation k = 0`: the concrete shifts are an instance
of the bosonic ladder relations, rather than imposing those relations as axioms.

Sources: David Tong, *Quantum Field Theory*, §2.1.1, Eqs. (2.84)–(2.92),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1 (one oscillator), and
§2.2, Eq. (2.95), https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2 (independent
modes); Michael Dine, *Free Scalar Fields*, §1, Eqs. (3)–(4),
https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf, for the box's Kronecker
normalization. -/
public theorem_wanted bosonic_ladder_relations (K : Type*) [Fintype K] [Nonempty K]
    [DecidableEq K]
    (creation annihilation : K → Module.End ℂ ((K → ℕ) →₀ ℂ))
    (hCreation : ∀ (k : K) (n : K → ℕ),
      creation k (Finsupp.single n 1) =
        (Real.sqrt ((n k : ℝ) + 1) : ℂ) • Finsupp.single (n + Pi.single k 1) 1)
    (hAnnihilation_pos : ∀ (k : K) (n : K → ℕ), 0 < n k →
      annihilation k (Finsupp.single n 1) =
        (Real.sqrt (n k : ℝ) : ℂ) • Finsupp.single (n - Pi.single k 1) 1)
    (hAnnihilation_zero : ∀ (k : K) (n : K → ℕ), n k = 0 →
      annihilation k (Finsupp.single n 1) = 0) :
    (∀ k j : K, annihilation k * creation j - creation j * annihilation k =
      if k = j then 1 else 0) ∧
    (∀ k j : K, annihilation k * annihilation j - annihilation j * annihilation k = 0) ∧
    ∀ k j : K, creation k * creation j - creation j * creation k = 0

end WantedExt.Physics

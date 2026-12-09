/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Occupation kets and ladder maps on the finite-particle domain -/

namespace WantedExt.Physics

open scoped ComplexConjugate lp

/-- For a nonempty finite label type `K`, occupations are unrestricted functions `K → ℕ`.
The finite-particle domain `D = (K → ℕ) →₀ ℂ` has the conjugate-first inner product
`v.sum (fun n c => conj c * w n)`, hence is linear in `w`. Its coordinate inclusion into
the complete Hilbert space `ℓ²(K → ℕ, ℂ)` is a linear isometry with dense range, so that
space is its completion.

The occupation kets are the delta functions `ket n = Finsupp.single n 1`, which are orthonormal;
the vacuum is `ket 0`, of norm one, and the unit occupation at `k` is `Pi.single k 1`.
There are unique complex-linear creation, annihilation, and number endomorphisms of `D` with
`creation k (ket n) = √(n k + 1) • ket (n + e k)`,
`annihilation k (ket n) = √(n k) • ket (n - e k)` when `0 < n k`, and zero when `n k = 0`.
The number operator is creation composed with annihilation, with annihilation applied first.
Finite support restricts superpositions, not the occupation of an individual oscillator.

Sources: David Tong, *Quantum Field Theory*, §2.1.1, Eqs. (2.84)–(2.92),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1,
and §2.4, Eqs. (2.123)–(2.126),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx1;
Michael Dine, *Free Scalar Fields*, §1, Eq. (4) and the following number-operator definition,
https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf.
Tong's repeatedly created kets can be unnormalized; the delta kets here have unit norm. -/
public theorem_wanted occupationKets_ladderMaps (K : Type*) [Fintype K] [Nonempty K]
    [DecidableEq K] :
    let S := K → ℕ
    let D := S →₀ ℂ
    let ket : S → D := fun n => Finsupp.single n 1
    let vacuum : D := ket 0
    let e : K → S := fun k => Pi.single k 1
    ∃ core : InnerProductSpace.Core ℂ D,
      (∀ v w : D, core.inner v w = v.sum (fun n c => conj c * w n)) ∧
      (letI := core
       letI : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup
       letI : InnerProductSpace ℂ D := InnerProductSpace.ofCore core.toCore
       ∃ inclusion : D →ₗᵢ[ℂ] ℓ²(S, ℂ),
         (∀ (v : D) (n : S), inclusion v n = v n) ∧ DenseRange inclusion ∧
         (∀ n m : S, inner ℂ (ket n) (ket m) = if n = m then 1 else 0) ∧
         ‖vacuum‖ = 1 ∧
         ∃! operators : (K → Module.End ℂ D) × (K → Module.End ℂ D) ×
             (K → Module.End ℂ D),
           let creation := operators.1
           let annihilation := operators.2.1
           let number := operators.2.2
           (∀ (k : K) (n : S),
             creation k (ket n) = (Real.sqrt ((n k : ℝ) + 1) : ℂ) • ket (n + e k)) ∧
           (∀ (k : K) (n : S), 0 < n k →
             annihilation k (ket n) = (Real.sqrt (n k : ℝ) : ℂ) • ket (n - e k)) ∧
           (∀ (k : K) (n : S), n k = 0 → annihilation k (ket n) = 0) ∧
           (∀ k : K, number k = (creation k).comp (annihilation k)))

end WantedExt.Physics

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Weak ergodicity: age structures forget their initial condition under changing rates

López (1961) and Coale showed that a population projected by a time-varying sequence of
nonnegative (Leslie-type) matrices `A_0, A_1, …` forgets its initial age structure: for any
two nonzero nonnegative initial vectors, the normalized structures of
`A_{t-1} ⋯ A_0 y_0` and `A_{t-1} ⋯ A_0 y_0'` approach each other, although each may keep
changing in time. The uniform positivity condition is Hajnal's ergodic set, as defined by
Cohen (1982): for `n > 0`, a set of `n × n` nonnegative matrices such that every product of `q`
of them is strictly positive (a primitive set of order `q`) and, for every matrix in the set, the
ratio of its smallest positive entry to its largest entry is at least `R > 0`. For such sets the
Hilbert projective distance between the two projected vectors decays geometrically with constants
that do not depend on the initial vectors (Cohen 1982, p. 482, after Golubitsky, Keeler and
Rothschild 1975).

`Domains.Biology.Demography.Leslie` proves the strong ergodic theorem for a single primitive
Leslie matrix; the time-varying case recorded here is not covered.
`Domains.Biology.Ecology.WeakErgodicityHilbertMetricForwardProductLe` proves the geometric
Hilbert-distance bound `hilbertMetric_forwardProduct_le` and defines `forwardProduct`,
`hilbertMetric` and `IsErgodicSet`.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems" (1982), §3, pp. 481–484, citing J. Hajnal (1976) for ergodic sets and
Golubitsky, Keeler and Rothschild (1975) for the uniform contraction.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Domains.Biology.Ecology.WeakErgodicityHilbertMetricForwardProductLe

@[expose] public section

namespace WantedExt.Biology.Ecology.WeakErgodicityWanted

open Matrix Filter Topology

variable {n : ℕ}

/-- The `ℓ¹` normalization `y / ∑_i |y_i|` of a population vector (the age structure). -/
noncomputable def normalize (y : Fin n → ℝ) : Fin n → ℝ :=
  (∑ i, |y i|)⁻¹ • y

/-- **Weak ergodicity** (López 1961; Cohen 1977, p. 19; Cohen 1982, §3). For any sequence
`A_0, A_1, …` of matrices from an ergodic set and any two nonzero nonnegative initial vectors
`u, v`, the normalized population structures of `A_{t-1} ⋯ A_0 u` and `A_{t-1} ⋯ A_0 v`
converge to each other.

Sources: López (1961), chs. III–IV; Cohen (1977), p. 19; Cohen (1982), §3. -/
public theorem_wanted tendsto_normalize_sub (hn : 0 < n) {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) {u v : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) (hv : 0 ≤ v)
    (hv0 : v ≠ 0) :
    Tendsto (fun t => ‖normalize (forwardProduct A t *ᵥ u) - normalize (forwardProduct A t *ᵥ v)‖)
      atTop (𝓝 0)

end WantedExt.Biology.Ecology.WeakErgodicityWanted

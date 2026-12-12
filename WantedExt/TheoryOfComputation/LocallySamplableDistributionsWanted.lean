/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Probability.PMF
public import CSLibExt.Computability.RandomAccess

@[expose] public section

set_option autoImplicit false

namespace Cslib.LocallySamplableDistributionsWanted

open Cslib.Computability.RandomAccess

/-- A record of the predicates `localSampler m t S` and `locallySamplable t D`, required to
satisfy these fields: `sampler_iff`, a family `S` is a local sampler exactly when one finite
random-access machine evaluates every output bit `S N r i` from the encoded pair `(N, i)` within
`t N` primitive steps with random access to the seed `r`; `distribution_iff`, a distribution family
is locally samplable exactly when it is the uniform-seed image of a local sampler; `read_bound`, a
successful evaluation within `t` steps reads at most `t` addresses; `read_locality`, a seed of the
same length agreeing at the read addresses gives the same bit and the same address transcript;
`uniform`, for some `C > 0` the identity sampler is a local sampler and the uniform distribution
is locally samplable within `C * (N.size + 1)` steps; and `keyed`, a keyed family with one such
`t N`-step evaluator is a local sampler and induces a locally samplable distribution under a
uniform key. These are requirements of the record, not proved results. -/
structure LocalSamplingTheory where
  localSampler : (m : ℕ → ℕ) → (ℕ → ℕ) →
    ((N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)) → Prop
  locallySamplable : (ℕ → ℕ) → ((N : ℕ) → PMF (Fin N → Bool)) → Prop
  sampler_iff : ∀ (m t : ℕ → ℕ)
    (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
    localSampler m t S ↔
      ∃ M : RandomAccessMachine, ∀ N : ℕ,
        ∀ (r : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
          eval M (m N) r N i.val (t N) = some (S N r i, qs)
  distribution_iff : ∀ (t : ℕ → ℕ) (D : (N : ℕ) → PMF (Fin N → Bool)),
    locallySamplable t D ↔
      ∃ (m : ℕ → ℕ) (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
        localSampler m t S ∧ ∀ N : ℕ,
          D N = (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (S N)
  read_bound : ∀ (M : RandomAccessMachine) (m : ℕ) (r : Fin m → Bool)
    (N i t : ℕ) (b : Bool) (qs : List ℕ),
    eval M m r N i t = some (b, qs) → qs.length ≤ t
  read_locality : ∀ (M : RandomAccessMachine) (m : ℕ) (r r' : Fin m → Bool)
    (N i t : ℕ) (b : Bool) (qs : List ℕ),
    eval M m r N i t = some (b, qs) →
      (∀ j ∈ qs, seedOracle m r j = seedOracle m r' j) →
        eval M m r' N i t = some (b, qs)
  uniform : ∃ C : ℕ, 0 < C ∧
    localSampler (fun N => N) (fun N => C * (N.size + 1)) (fun _ r => r) ∧
      locallySamplable (fun N => C * (N.size + 1))
        (fun N => Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool))
  keyed : ∀ (m t : ℕ → ℕ)
    (F : (N : ℕ) → (Fin (m N) → Bool) → Fin N → Bool),
    (∃ M : RandomAccessMachine, ∀ N : ℕ,
      ∀ (k : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
        eval M (m N) k N i.val (t N) = some (F N k i, qs)) →
      localSampler m t F ∧ locallySamplable t
        (fun N => (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (F N))

/-- **Locally samplable distributions on truth tables.** Construct the local-sampling
predicates specified by `LocalSamplingTheory`: a sampler family outputs exactly `N` bits,
each evaluated from the encoded pair `(N, i)` in at most `t N` primitive steps with random
access to a uniform seed of arbitrary finite length `m N`. One finite machine evaluates
all output lengths, seeds and indices. The induced distribution is its pushforward of the
uniform seed distribution. Every execution reads at most `t N` seed coordinates, and its
output depends only on the coordinates in that execution's adaptive transcript.

The identity sampler induces the uniform distribution in `O(log N)` time, expressed by
the bound `C * (N.size + 1)` with one global constant `C`. A keyed Boolean
function family with one `t N`-time random-access evaluator shared across all lengths,
keys and indices induces a `t`-locally samplable distribution when its key is uniform;
this includes pseudorandom function families and does not require pseudorandomness for
the sampling conclusion.

Taking `N = 2^n` gives truth tables of `n`-variable Boolean functions. The time function
is unrestricted; typical bounds use the integer part of `N^δ`, for a real exponent `δ`,
or a smaller bound. Local work uses Mathlib's finite multi-stack instructions, counted
individually; a seed read from the binary address stack is one additional primitive.
Outside the finite seed, reads return zero. No one-way-function assumption is needed
for these definitions or examples.

Source: Rahul Ilango, Hanlin Ren and Rahul Santhanam, "Robustness of Average-Case
Meta-Complexity via Pseudorandomness", STOC 2022, doi:10.1145/3519935.3520051. -/
def_wanted locallySamplableDistributions : LocalSamplingTheory

end Cslib.LocallySamplableDistributionsWanted

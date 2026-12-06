/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Quantum.Shor.OutcomeBound

/-!
# Shor's per-outcome probability bound
-/

@[expose] public section

namespace Cslib.Shor

/-- **Shor's per-outcome probability bound, asymptotic source form.** Let `N ≥ 2`, let `x` be
a unit modulo `N` of order `r`, and let `q = 2 ^ L` satisfy `N ^ 2 ≤ q < 2 * N ^ 2`. For an
outcome `(c, x ^ k)` with `c < q`, `k < r` and an integer `d` satisfying
`-r / 2 ≤ r * c - d * q ≤ r / 2`, its joint measurement probability after the Fourier
transform is asymptotically bounded below by `4 / (π ^ 2 * r ^ 2)`, and is at least
`1 / (3 * r ^ 2)` for all sufficiently large `N`.

More precisely, for every `ε > 0` there is a threshold `N₀`, uniform over the eligible inputs
and outcomes, beyond which both `(4 / π ^ 2 - ε) / r ^ 2` and `1 / (3 * r ^ 2)` are lower
bounds. No explicit threshold is asserted. `outcomeProb` is the squared modulus of the
corresponding entry of `transformedState`, obtained by applying `qftMatrix q` to the first
register of `periodState q (fun a => (x : ZMod N) ^ a)`. The instance `NeZero N` records that
the residue register is finite; it follows from `N ≥ 2`. The phase condition is written in
integers as `2 * |r * c - d * q| ≤ r`, avoiding truncated division by two.

Source: P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer*, SIAM J. Comput. 26 (1997), 1484–1509, arXiv:quant-ph/9508027v2,
Section 5, equations (5.11)–(5.13) and the accompanying per-state bound. -/
theorem_wanted perOutcomeProbabilityLowerBound (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] (hN : 2 ≤ N) (hN₀ : N₀ ≤ N)
      (x : (ZMod N)ˣ) (r q L : ℕ) (hr : orderOf x = r) (hq : q = 2 ^ L)
      (hsize : N ^ 2 ≤ q ∧ q < 2 * N ^ 2) (c : Fin q) (k : ℕ) (hk : k < r) (d : ℤ)
      (hphase : 2 * |(r : ℤ) * (c : ℕ) - d * q| ≤ (r : ℤ)),
      (4 / Real.pi ^ 2 - ε) / (r : ℝ) ^ 2 ≤
          outcomeProb q (fun a => (x : ZMod N) ^ a) c ((x : ZMod N) ^ k) ∧
        1 / (3 * (r : ℝ) ^ 2) ≤
          outcomeProb q (fun a => (x : ZMod N) ^ a) c ((x : ZMod N) ^ k)

end Cslib.Shor

end

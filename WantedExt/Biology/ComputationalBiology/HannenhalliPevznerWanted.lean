/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Hannenhalli–Pevzner duality theorem for signed reversal distance

A signed permutation `π = (π_1, …, π_n)` contains each of `1, …, n` exactly once, each with a
sign. A reversal `ρ(i, j)` reverses the block `π_i … π_j` and changes the sign of each of its
elements; the reversal distance `d(π)` is the least number of reversals that turn `π` into the
identity `(+1, …, +n)`. Frame `π` by `π_0 = 0` and `π_{n+1} = n + 1`; a breakpoint is a position
`0 ≤ t ≤ n` with `π_{t+1} - π_t ≠ 1`, and `b(π)` is their number.

The unsigned image of `π` replaces `+x` by `2x - 1, 2x` and `-x` by `2x, 2x - 1`, between the
framing values `0` and `2n + 1`; it is a sequence `u_0, …, u_{2n+1}`. The breakpoint graph has a
black edge between the positions `2t` and `2t + 1` and a gray edge between the positions of the
values `2t` and `2t + 1`, for `0 ≤ t ≤ n`; it decomposes uniquely into alternating cycles. A
cycle with one black edge is an adjacency; `c(π)` counts the other cycles.

The gray edge `t` spans the interval between the positions of `2t` and `2t + 1`. It is trivial if
these positions are `2s, 2s + 1` (it is part of an adjacency), and oriented if the two positions
have the same parity (equivalently, the elements `t` and `t + 1` of `π` have opposite signs).
Two nontrivial gray edges overlap if their intervals intersect without either containing the
other; the components of the overlap graph are the components of `π`, and a component is
unoriented if none of its gray edges is oriented. Place the positions `0, …, 2n + 1` on a circle.
An unoriented component `U` separates two components if the points of `U` lie on both arcs
between them. A hurdle is an unoriented component that separates no two other unoriented
components; a superhurdle is a hurdle whose removal turns an unoriented component that is not a
hurdle into a hurdle; `h(π)` is the number of hurdles, and `π` is a fortress if it has an odd
number of hurdles, all of them superhurdles.

**Theorem 5** (Hannenhalli–Pevzner 1999). `d(π) = b(π) - c(π) + h(π) + 1` if `π` is a fortress,
and `d(π) = b(π) - c(π) + h(π)` otherwise.

Signed permutations, signed reversals, the breakpoint count `b(π)`, the unsigned image and the
reversal distance are the canonical `SValid`, `srevBlock`, `sbreaks`, `dbl` and `sdist` of
`CSLibExt.Bioinformatics.Rearrangement.SortingByReversals` (lists over `ℤ`, zero-based positions),
where `sbreaks_eq_ubreaks_dbl_of_valid` relates `b(π)` to the breakpoints of the unsigned image.
Theorem 6 (the algorithm Reversal_Sort sorts optimally in `O(n^4)` time) is not stated.

Sources: S. Hannenhalli and P. A. Pevzner, "Transforming cabbage into turnip: polynomial
algorithm for sorting signed permutations by reversals", J. ACM 46(1):1-27, 1999,
doi:10.1145/300515.300516, Theorem 5.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevznerDefs

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

open Cslib.Bioinformatics.Rearrangement.SortingByReversals

open Classical in
/-- **Hannenhalli–Pevzner duality** (1999, Theorem 5). For every signed permutation `π` of
`1, …, n` (`SValid n π`), the reversal distance `sdist n π` equals `b(π) - c(π) + h(π) + 1` if `π`
is a fortress and `b(π) - c(π) + h(π)` otherwise, where `b(π) = sbreaks n π`.

Source: S. Hannenhalli and P. A. Pevzner, J. ACM 46 (1999) 1-27, Theorem 5.

Source: R. Shamir and I. Pe'er, *Algorithms for Molecular Biology*, lecture 11 scribe notes,
Tel Aviv University, 1998, Theorem 11.12,
<https://www.cs.tau.ac.il/~rshamir/algmb/98/scribe/html/lec11/node13.html>. -/
theorem_wanted sdist_eq (n : ℕ) {π : List ℤ} (hπ : SValid n π) :
    (sdist n π hπ : ℤ) = (sbreaks n π : ℤ) - cycles n π + hurdles n π +
      (if IsFortress n π then 1 else 0)

end WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

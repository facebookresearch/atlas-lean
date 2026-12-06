/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

/-!
# Orientation of ordered scaffolds: NP-hardness and the non-branching case

Assemblies, realizations, consistent orientations, the objective `oosValue` and the decision
problems are those of `Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation`. A
decision problem reads a bitstring through the canonical bitstring encoding of `OOSInstance`, an
assembly given as a list of encoded points, a list of encoded orientation-imposing points with
natural-number weights, and a bound `K`; it accepts when the instance decodes, satisfies the
problem's condition, and passes `OOSAccepts`: the assembly points are pairwise distinct, every
orientation-imposing point has both scaffolds among the scaffolds of the assembly and a positive
weight, and some non-conflicting realization of the assembly reaches the objective `K`.
NP-hardness is `Cslib.Complexity.NPHard` (every decision problem in NP has a polynomial-time
many-one reduction to it) and polynomial time is membership in `Cslib.Complexity.P`.

## Statements

* `oosLinearDec_npHard`: the OOS problem is NP-hard already when the assembly is the linear genome
  `(0, 1), (1, 2), …, (n - 1, n)` with unknown orientations (Lemma 6, by reduction from MAX 2-DNF;
  the proved part of the reduction is `isOOSSolution_linear_iff`).
* `oosCircularDec_npHard`: the OOS problem is NP-hard already when the assembly is the circular
  genome on `n + 3` scaffolds with unknown orientations (Lemma 7, by reduction from MAX-CUT; the
  proved part of the reduction is `isOOSSolution_circular_iff`).
* `oosDec_npHard`: the OOS problem is NP-hard (Theorem 8).
* `noosDec_mem_P`: the OOS problem restricted to non-branching orientation-imposing points, the
  NOOS problem, is decided in polynomial time (Theorem 14).

Not recorded: the decompositions along connected components of the orientation-imposing points
and along their articulation vertices (Theorems 12 and 13), and the running-time bound of the
general algorithm in the number of unoriented branching vertices per complex component
(Lemma 15 and Theorem 16), which need the component and subproblem-tree constructions of
Section 3.5 and a time model finer than polynomial time.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Sections 3.3 and 3.5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

/-- **NP-hardness of orienting a linear genome.** The decision problem `oosLinearDec`, which
accepts the encoded OOS instances whose assembly is the linear genome
`List.ofFn (linearGenome n)` for some `n` (the unoriented points `(0, 1), …, (n - 1, n)`) and
that pass `OOSAccepts` (positively weighted orientation-imposing points on scaffolds of the
assembly, and a non-conflicting realization reaching the objective `K`), is NP-hard.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 6. -/
theorem_wanted oosLinearDec_npHard : Cslib.Complexity.NPHard oosLinearDec

/-- **NP-hardness of orienting a circular genome.** The decision problem `oosCircularDec`, which
accepts the encoded OOS instances whose assembly is the circular genome
`(0, 1), …, (n + 1, n + 2), (0, n + 2)` with unknown orientations for some `n` and that pass
`OOSAccepts` (positively weighted orientation-imposing points on scaffolds of the assembly, and a
non-conflicting realization reaching the objective `K`), is NP-hard.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 7. -/
theorem_wanted oosCircularDec_npHard : Cslib.Complexity.NPHard oosCircularDec

/-- **NP-hardness of the orientation of ordered scaffolds problem.** The decision problem
`oosDec`, which accepts the encoded OOS instances `(A, O, K)` with `OOSAccepts A O K` (pairwise
distinct points of `A`, positively weighted points of `O` on scaffolds of `A`, and a
non-conflicting realization of `A` reaching the objective `K`), is NP-hard.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Theorem 8. -/
theorem_wanted oosDec_npHard : Cslib.Complexity.NPHard oosDec

/-- **Polynomial time for non-branching orientation-imposing points.** The decision problem
`noosDec`, which accepts the encoded OOS instances `(A, O, K)` whose orientation-imposing points
`O` are non-branching (every scaffold is joined by points of `O` to at most two other scaffolds)
and with `OOSAccepts A O K` (pairwise distinct points of `A`, positively weighted points of `O`
on scaffolds of `A`, and a non-conflicting realization of `A` reaching the objective `K`), belongs
to `P`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.5, Theorem 14. -/
theorem_wanted noosDec_mem_P : noosDec ∈ Cslib.Complexity.P

end WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted

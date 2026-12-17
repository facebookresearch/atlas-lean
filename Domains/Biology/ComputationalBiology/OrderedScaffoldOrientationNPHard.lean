/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationIndSetMachine
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# NP-hardness of orienting a linear genome

`oosLinearDec_npHard`: the OOS problem restricted to the linear genome `(0, 1), …, (n - 1, n)`
with unknown orientations is NP-hard. INDEPENDENT-SET (exact size `k`, `indSetDec`) reduces to it
by `IndSetReduction.reduceOOS`, which is polynomial-time by
`IndSetReduction.isPolyTime_reduceOOS` and preserves the answer on every input by
`IndSetReduction.indSetDec_eq_oosLinearDec_reduceOOS`; INDEPENDENT-SET is NP-hard by
`Cslib.Complexity.Karp.indSetDec_npHard`. The source proves the statement by a reduction from
MAX 2-DNF; this reduction from INDEPENDENT-SET is derived here.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 6.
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
theorem oosLinearDec_npHard : Cslib.Complexity.NPHard oosLinearDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.indSetDec_npHard
    ⟨IndSetReduction.reduceOOS, IndSetReduction.isPolyTime_reduceOOS,
      IndSetReduction.indSetDec_eq_oosLinearDec_reduceOOS⟩

end WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted

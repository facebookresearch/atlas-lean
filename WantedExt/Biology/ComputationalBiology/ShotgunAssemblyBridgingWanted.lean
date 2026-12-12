/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The bridging form of Ukkonen's condition

A DNA sequence `s` is read by reads of length `L` starting at the positions listed in `T`, each read
being `UniqueLmerAbundance.lmer L s t = (s.drop t).take L`. A copy of a length-`ℓ` subsequence at a
position `c` is bridged when some read covers it together with at least one letter on each side
(`IsBridged`). Ukkonen's condition rules out reconstruction when a repeat is longer than the reads;
its bridging form replaces the length comparison by the weaker requirement that every copy of the
repeats stay unbridged, and keeps the same conclusion: another sequence of the same length carries
exactly the same reads.

The statement for an interleaved pair assumes that the repeated factors are nonempty, that the
copies of the repeats are pairwise disjoint and lie inside the sequence (through
`IsInterleavedRepeatPair`), that every read starts early enough to have its `L` letters inside
the sequence, and that `2 ≤ L`. The conclusion gives a different sequence of the same length
together with a list of starting positions in it, of the same length as `T`, at which the reads
are exactly the reads observed in `s`, in the same order.

The exchange of the segments lying between the repeats is already proved for window lengths at
or below the critical length, where no read can reach across a copy, in
`Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen`
(`exists_confusable_of_interleaved` and `exists_confusable_of_tripleRepeat`). The theorem
`exists_confusable_of_unbridged_tripleRepeat` is proved in
`Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat`,
and `exists_confusable_of_unbridged_interleaved` is proved in
`Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 with Figures 4 and 5.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance
public import Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat
public import Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)

end WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

end

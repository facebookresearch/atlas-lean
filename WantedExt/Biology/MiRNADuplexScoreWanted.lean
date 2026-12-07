/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.MiRNADuplexScore

@[expose] public section

namespace WantedExt.Biology.MiRNADuplexScoreWanted

open Domains.Biology.Omics.MiRNADuplexScore

/-- **Position-weighted complementarity score for miRNA-target duplexes.** With each
recorded score computed by `duplexScore`, the reported hits satisfy
`PositionWeightedComplementarity`: the score is an attained maximum over local antiparallel
alignments, with Watson–Crick pairs scoring `5`, G:U pairs `2`, mismatches `-3`, weights `2`
at original one-based microRNA positions 1–11 and `1` thereafter, and affine gap opening
`-8` and extension `-2`. Both strands are supplied 5′ to 3′; reversing the target gives
antiparallel pairing because `pairScore` already scores complementarity.

Retention requires `S > 90`, formation energy below `-17` kcal/mol, and a conserved counterpart
for the reference species. That same counterpart passes both candidate thresholds, belongs to
aligned orthologous UTRs, differs in aligned position by at most 10 residues, and has identity
at least 90% for human–mouse or human–rat, or 70% for zebrafish–fugu. Identity counts are
nonempty and valid. Formation energies and comparative observations are supplied evidence.

Reports preserve descending score and ascending energy order, contain no competing hits, and
cover every retained input by reporting it or an at-least-as-good competing winner.
Competition is between different microRNAs on the same reference transcript within 25 nt.
Exact ties and overlapping neighborhoods follow the existing `reportHits` convention: input
order breaks exact ties, and only reported winners suppress competitors.

Source: B. John, A. J. Enright, A. Aravin, T. Tuschl, C. Sander and D. S. Marks,
“Human MicroRNA Targets”, PLoS Biology 2(11) (2004), e363, Materials and Methods,
“miRNA target prediction”. https://doi.org/10.1371/journal.pbio.0020363 -/
public theorem_wanted duplexScore_spec {Transcript MiRNA : Type*}
    [DecidableEq Transcript] [DecidableEq MiRNA] (hits : List (Hit Transcript MiRNA))
    (strand : MiRNA → List Base) (segment : Hit Transcript MiRNA → List Base)
    (hScores : ∀ h ∈ hits, h.score = duplexScore (strand h.mirna) (segment h)) :
    PositionWeightedComplementarity hits strand segment (reportHits hits)

end WantedExt.Biology.MiRNADuplexScoreWanted

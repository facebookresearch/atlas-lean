/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphSatTime

/-! # Polynomial-time SAT reduction to MWER

The existing SAT-to-coloring machine produces valid graphs on every SAT word, including its
fixed complete graph for malformed inputs. The MWER emitter's actual valid-word execution,
quadratic input-length bound and generic host cleanup compose with that machine and the
canonical encoding converters. The original wanted statement is retained under its full name.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

/-- **SAT reduces to MWER.** The reduction is polynomial-time and preserves the decision on every
bitstring.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 2 (reduction from
removing the fewest edges of a graph to make it bipartite). -/
public theorem satDec_polyManyOneRed_mwer :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwerDec :=
  ⟨reduceSatMwer, EmitMwer.isPolyTime_reduceSatMwer, satDec_eq_mwerDec_reduceSatMwer⟩

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

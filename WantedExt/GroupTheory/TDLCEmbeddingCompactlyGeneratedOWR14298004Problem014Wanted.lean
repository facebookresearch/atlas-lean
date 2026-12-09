/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Embedding σ-compact TDLC groups into compactly generated ones (Oberwolfach Report 55/2023)

Mini-Workshop: Homological aspects of TDLC-groups, Oberwolfach Report 55/2023, problem session,
Question 5 (I. Leary and I. Castellano): suppose `G` is a `σ`-compact TDLC group. Does `G` embed
into a compactly generated TDLC group?

This module re-exports the proved statement from
`MathlibExt.GroupTheory.TDLCEmbeddingCompactlyGeneratedOWR14298004Problem014`, along with its other
import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.TDLCEmbeddingCompactlyGeneratedOWR14298004Problem014

/-!
Source: Open problems on TDLC-groups (I. Leary and I. Castellano), in Mini-Workshop: Homological
aspects of TDLC-groups, Oberwolfach Reports 20 (2023), no. 55, p. 3135, Question 5, DOI
10.4171/OWR/2023/55. UnsolvedMath record UM-30005706 (`OWR-14298004-014`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A TDLC group is a totally disconnected locally compact topological group; compactly generated means
generated as a group by a compact subset. An embedding is a continuous injective homomorphism with
possibly non-closed image, the weakest notion and the one Caprace and Cornulier use (Introduction);
their counterexample excludes every nontrivial continuous homomorphism, so the answer is negative
for closed embeddings too. Leary's own abstract in the same report (Remark 5, p. 3133) asks for a
TDLC version of the Higman-Neumann-Neumann embedding theorem or a counterexample.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace MathlibExt.GraphTheory.ReferenceRowsCitationCountsWanted

/-- The set of observed citing-to-cited work pairs supported by admitted rows, with sources in
`S`, targets in `P`, and self-links excluded. `resolve` gives the source and target work keys. -/
noncomputable def citationPairs {Work Row : Type*} (P S : Finset Work) (rows : Set Row)
    (resolve : Row → Work × Work) : Finset (Work × Work) := by
  classical
  exact (S.product P).filter fun e => e.1 ≠ e.2 ∧ ∃ r ∈ rows, resolve r = e

/-- The observed work-level citation count assigns every target in the finite corpus `P` the
number of distinct eligible sources in `S` with an incoming pair in `citationPairs`. Multiple
supporting rows give one unit-weight pair. Sources may lie outside `P`; distinct works by the same
creator remain eligible. A target with no observed eligible incoming pair has count zero.

When reporting `P`, `S`, and the admitted rows, specify database coverage, document types,
snapshot, and citing-publication window. Zero describes absence of observed eligible citations
under that policy, without asserting absence of citations elsewhere or complete database coverage.
Finiteness of `P` and `S` and exclusion of self-links are the counting policy of this definition.

Source: The OpenCitations Index: description of a database providing open citation data,
DOI 10.1007/s11192-024-05160-7, “Representing citation data,” Fig. 1 and citing/cited entity
descriptions; “Provenance, change tracking, and dataset metadata.” -/
public def_wanted observedCitationCount {Work Row : Type*} [DecidableEq Work]
    (P S : Finset Work) (rows : Set Row) (resolve : Row → Work × Work) :
    { c : ↥P → ℕ // ∀ p : ↥P,
      c p = (S.filter fun s => (s, (p : Work)) ∈ citationPairs P S rows resolve).card }

end MathlibExt.GraphTheory.ReferenceRowsCitationCountsWanted

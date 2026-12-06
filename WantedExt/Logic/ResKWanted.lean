/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Resolution
public import CSLibExt.Logics.Propositional.CNF.ResK

/-!
# k-DNF resolution

Res(`k`) is the extension of resolution whose lines are `k`-DNFs: disjunctions of
conjunctions (terms) of at most `k` literals. A term is a conjunction of literals and a
`k`-DNF is a disjunction of terms each with at most `k` literals. A Res(`k`) proof
(refutation) of an unsatisfiable CNF `φ` is a sequence of `k`-DNFs `C₁, …, Cₛ` with
`Cₛ = ∅`, the empty formula, in which each `Cᵢ` is a clause of `φ` or follows from
earlier lines by weakening, AND-introduction, AND-elimination or cut. The size of a proof
is its number of lines.

Terms and lines are finite sets (`ResK.Term` and `ResK.DNF`), so disjunctions and
conjunctions are read up to order and repetition: exchange and contraction need no proof
steps. Res(1) is resolution: 1-DNFs are clauses (disjunctions of singleton terms), and
cut on a singleton term is the resolution rule.

Sources:
- Anastasia Sofronova and Dmitry Sokolov, "A Lower Bound for k-DNF Resolution on Random
  CNF Formulas via Expansion", 40th Computational Complexity Conference (CCC 2025),
  LIPIcs vol. 339, paper 32, 2025, https://doi.org/10.4230/LIPIcs.CCC.2025.32; numbering
  as in the ECCC Report TR22-054 edition, https://eccc.weizmann.ac.il/report/2022/054/
  (Section 2, definition of Res(k)).
- Ran Raz and Iddo Tzameret, "Resolution over linear equations and multilinear proofs",
  Annals of Pure and Applied Logic 155, 2008,
  https://doi.org/10.1016/j.apal.2008.04.001; numbering as in arXiv:0708.1529v1
  (Definition 6.4 of Res(2)).
-/

@[expose] public section

namespace Cslib.Logic.ResKWanted

open Cslib.Logic.LegacyPL

/-- **Res(k) proof system.** The data of `k`-DNF resolution for a CNF `φ` and a width
bound `k`: one-step derivability from earlier lines, valid proof traces, refutations,
and proof size, together with the clauses they satisfy: the axiom and the four rules
(weakening, AND-introduction, AND-elimination, cut) with lines read as finite sets of
terms, so premises match up to order and repetition; every line of a valid trace follows
from its strict prefix and is a `k`-DNF; a refutation is a valid trace whose final line
is the empty DNF `∅`; and the size of a proof is its number of lines.

Terms and `k`-DNFs are `ResK.Term` and `ResK.DNF`: a term is a finite set of literals
read as their conjunction, and a DNF a finite set of terms read as their disjunction,
with the empty DNF `∅` denoting false. A clause is read as the DNF with one singleton
term per literal (`ResK.DNF.ofClause`), and the negation of a term as the DNF with one
negated singleton term per literal (`ResK.Term.negatedDNF`). AND-introduction and cut
range over nonempty terms, following the sources. Res(1) is resolution: a 1-DNF is a
clause, and cut on a singleton term is the resolution rule. -/
structure ResKProofSystem (φ : CNF) (k : Nat) where
  /-- One-step derivability: the lines obtainable from `earlier` lines by an axiom or a
  single rule application. The width bound is enforced separately by `isProof_iff`, so
  every line, and hence every introduced term, is a `k`-DNF. -/
  Step : List ResK.DNF → ResK.DNF → Prop
  /-- Axiom, weakening, AND-introduction, AND-elimination and cut. Weakening appends one
  literal disjunct; AND-introduction combines same-context premises for every literal of
  a nonempty term; AND-elimination replaces a term by one of its literals; cut resolves
  a nonempty term against the disjunction of its negations. Premises match as sets, at
  any position and up to repetition. -/
  step_iff : ∀ earlier F, Step earlier F ↔
    (∃ C, C ∈ φ ∧ F = ResK.DNF.ofClause C) ∨
    (∃ F₀ l, F₀ ∈ earlier ∧ F = insert {l} F₀) ∨
    (∃ F₀ t, t.Nonempty ∧ (∀ l ∈ t, insert {l} F₀ ∈ earlier) ∧ F = insert t F₀) ∨
    (∃ F₀ t l, l ∈ t ∧ insert t F₀ ∈ earlier ∧ F = insert {l} F₀) ∨
    (∃ F₀ G₀ t, t.Nonempty ∧ insert t F₀ ∈ earlier ∧
      G₀ ∪ ResK.Term.negatedDNF t ∈ earlier ∧ F = F₀ ∪ G₀)
  /-- Valid proof traces. -/
  IsProof : List ResK.DNF → Prop
  /-- Every line of a valid trace follows from its strict prefix by `Step` and is a
  `k`-DNF. -/
  isProof_iff : ∀ lines, IsProof lines ↔
    ∀ i : Fin lines.length, Step (lines.take ↑i) lines[i] ∧ ResK.DNF.WidthLE k lines[i]
  /-- Refutations: valid traces whose final line is the empty formula. -/
  IsRefutation : List ResK.DNF → Prop
  /-- A refutation is a valid trace `C₁, …, Cₛ` with `Cₛ = ∅`. -/
  isRefutation_iff : ∀ lines, IsRefutation lines ↔
    ∃ earlier, lines = earlier ++ [∅] ∧ IsProof lines
  /-- Proof size. -/
  size : List ResK.DNF → Nat
  /-- The size of a proof is its number of lines. Measuring instead the total size of
  the lines gives a weaker notion for lower bounds, so lower bounds for the line count
  also hold for total size. -/
  size_spec : ∀ lines, size lines = lines.length

/-- **k-DNF resolution.** The Res(`k`) proof system for a CNF `φ` and a width bound `k`:
lines are `k`-DNFs, disjunctions of conjunctions of at most `k` literals; each line of a
proof is a clause of `φ` or follows from earlier lines by weakening, AND-introduction,
AND-elimination or cut; a refutation ends in the empty formula `∅`; and proof size is
the number of lines. Res(1) is resolution.

Source: Anastasia Sofronova and Dmitry Sokolov, "A Lower Bound for k-DNF Resolution on
Random CNF Formulas via Expansion", 40th Computational Complexity Conference (CCC 2025),
LIPIcs vol. 339, paper 32, 2025, https://doi.org/10.4230/LIPIcs.CCC.2025.32 (Section 2,
definition of Res(k), numbering as in the ECCC Report TR22-054 edition,
https://eccc.weizmann.ac.il/report/2022/054/); Ran Raz and Iddo Tzameret, "Resolution
over linear equations and multilinear proofs", Annals of Pure and Applied Logic 155,
2008, https://doi.org/10.1016/j.apal.2008.04.001 (Definition 6.4 of Res(2), numbering as
in arXiv:0708.1529v1). -/
public def_wanted resKProofSystem (φ : CNF) (k : Nat) : ResKProofSystem φ k

end Cslib.Logic.ResKWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ArrayDNASynthesis
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace WantedExt.Biology.ChainTerminationFragmentLengthsWanted

open Domains.Biology.ComputationalBiology.ArrayDNASynthesis (Base)

/-- **Sugar kind of an incorporated nucleotide.** Either deoxy, a normal deoxynucleotide
(dNTP), which retains the 3′ hydroxyl, or dideoxy, a dideoxynucleotide (ddNTP), which lacks
it. -/
inductive SugarKind where
  | deoxy | dideoxy
  deriving DecidableEq, Repr

/-- **An incorporated nucleotide: a DNA base with its sugar kind.** A pair of a base and a
sugar kind. -/
structure Nucleotide where
  base : Base
  sugar : SugarKind
  deriving DecidableEq, Repr

/-- **Whether a growing chain can be extended.** A chain is extendable exactly when its last
nucleotide (if any) is a deoxynucleotide, that is, it still has the 3′ hydroxyl; the empty
chain is extendable. -/
def Extendable (frag : List Nucleotide) : Bool :=
  match frag.getLast? with
  | none => true
  | some nt => decide (nt.sugar = SugarKind.deoxy)

/-- **One polymerase step.** If the chain is extendable, append the complement of the given
template base with the given sugar kind; otherwise (the chain ends with a dideoxynucleotide)
there is no result. -/
def extendFrag (frag : List Nucleotide) (templateBase : Base)
    (sugar : SugarKind) : Option (List Nucleotide) :=
  if Extendable frag then
    some (frag ++ [{ base := templateBase.complement, sugar := sugar }])
  else none

/-- **The primer's nucleotides.** The deoxy complements of the first primerLen template bases
(of the whole template when it is shorter). -/
def primerNts (template : List Base) (primerLen : Nat) : List Nucleotide :=
  (template.take primerLen).map
    (fun b => { base := b.complement, sugar := SugarKind.deoxy })

/-- **The copy terminated at template position j.** For primerLen ≤ j < template.length
(positions counted from 0): the primer followed by the complements of the template bases at
positions primerLen to j, all deoxy except the dideoxynucleotide at position j. For
j < primerLen it is the primer alone; for j ≥ template.length it is the primer followed by
the deoxy complements of all remaining template bases. -/
def terminatedCopy (template : List Base) (primerLen j : Nat) :
    List Nucleotide :=
  let prim := primerNts template primerLen
  let suffix := (template.drop primerLen).take (j + 1 - primerLen)
  let synth := suffix.mapIdx (fun i b =>
    { base := b.complement,
      sugar := if primerLen + i = j then SugarKind.dideoxy
        else SugarKind.deoxy })
  prim ++ synth

/-- **Idealized products of a chain-termination reaction.** The set of terminated copies, one
for each template position j with primerLen ≤ j < template.length. This idealizes the
small-proportion ddNTP mixture, which in practice yields many copies ending at different
points. -/
def chainTerminationProducts (template : List Base) (primerLen : Nat) :
    Finset (List Nucleotide) :=
  (Finset.range template.length \ Finset.range primerLen).image
    (terminatedCopy template primerLen)

/-- **Gel ladder: the reaction products by increasing length.** The reaction products listed
in increasing order of length (shortest first), modelling separation by gel electrophoresis. -/
noncomputable def gelLadder (template : List Base) (primerLen : Nat) :
    List (List Nucleotide) :=
  (chainTerminationProducts template primerLen).toList.mergeSort
    (fun a b => decide (a.length ≤ b.length))

/-- **Base read off a chain's last nucleotide.** The complement of the base of the chain's last
nucleotide (its terminal label), and A for the empty chain. -/
def terminalComplement (frag : List Nucleotide) : Base :=
  (frag.getLast?.map (fun nt => nt.base.complement)).getD Base.A

/-- **Fragment lengths in chain-termination (dideoxy/Sanger) sequencing.** Fix a finite
single-stranded `template` (in synthesis order) and a primer covering its first `primerLen`
bases, with at least one base left to sequence (`primerLen < template.length`). The
idealized complete reaction yields one terminated copy per template position beyond the
primer: `products.card = template.length - primerLen`, each product ends at some position
`j` with length `j + 1` and a dideoxy terminator, extension of every product is impossible
while every product prefix was extendable, the gel ladder holds exactly these products with
the `i`-th band of length `primerLen + i + 1` ending in the ddNTP complementary to
`template[primerLen + i]`, and complementing the terminal labels along the ladder recovers
`template.drop primerLen`.

The finite `List` template supplies finiteness; `primerLen < template.length` supplies
nonemptiness of the sequenced region. The complete ladder (one band per position) idealizes
the small-proportion ddNTP mixture. Gel order is by size: the ladder sorts the unordered
products by length.

Sources: F. Sanger, S. Nicklen and A. R. Coulson, _DNA sequencing with chain-terminating
inhibitors_, Proc. Natl. Acad. Sci. USA 74(12) (1977) 5463–5467,
https://doi.org/10.1073/pnas.74.12.5463; OpenStax, _Biology 2e_ (2018), Section 17.3
"Whole-Genome Sequencing", https://openstax.org/books/biology-2e/pages/17-3-whole-genome-sequencing;
E. E. Abali et al., _Lippincott Illustrated Reviews: Biochemistry_, 9th ed., Wolters Kluwer,
2025, Chapter 34, Section III.C, "Sequencing cloned DNA fragments". -/
theorem_wanted fragment_lengths_determine_template
    (template : List Base) (primerLen : Nat)
    (hPrimer : primerLen < template.length) :
    let products := chainTerminationProducts template primerLen
    let ladder := gelLadder template primerLen
    products.card = template.length - primerLen ∧
    (∀ frag ∈ products, ∃ j, ∃ (_ : primerLen ≤ j), ∃ (hjhi : j < template.length),
      frag = terminatedCopy template primerLen j ∧ frag.length = j + 1 ∧
      frag.getLast? =
        some { base := (template[j]'hjhi).complement, sugar := SugarKind.dideoxy }) ∧
    (∀ frag ∈ products, Extendable frag = false ∧
      (∀ (b : Base) (s : SugarKind), extendFrag frag b s = none)) ∧
    (∀ frag ∈ products, (∀ nt ∈ frag.dropLast, nt.sugar = SugarKind.deoxy) ∧
      Extendable frag.dropLast = true) ∧
    ladder.toFinset = products ∧
    ladder.length = template.length - primerLen ∧
    (∀ i (h : i < ladder.length),
      (ladder[i]'h).length = primerLen + i + 1) ∧
    (∀ i (h : i < ladder.length),
      template[primerLen + i]? = some (terminalComplement (ladder[i]'h))) ∧
    ladder.map terminalComplement = template.drop primerLen

end WantedExt.Biology.ChainTerminationFragmentLengthsWanted

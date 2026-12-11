/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-! # Guided genome halving with one outgroup -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GuidedGenomeHalving

open MetaMathlibExt.BitstringEncoding (bitDecode)

/-- Linear chromosomes, encoded as lists of signed symbols. The Boolean is the orientation. -/
abbrev Genome (α : Type) := List (List (α × Bool))

/-- The underlying alphabet of a doubled genome records a Boolean copy label per symbol. -/
abbrev DoubledGenome := Genome (ℕ × Bool)

/-- Signed chromosomes on `1, …, n`: there are `χ` nonempty chromosomes and each symbol
occurs once, in one of its two orientations. -/
def WellFormed (n χ : ℕ) (g : Genome ℕ) : Prop :=
  g.length = χ ∧ (∀ c ∈ g, c ≠ []) ∧ (g.flatten.map Prod.fst).Perm (List.range' 1 n)

/-- A doubled genome on $1, \dots, n$: there are $2 \chi$ nonempty chromosomes, and each labeled
copy $(i, \mathrm{false})$ and $(i, \mathrm{true})$ of each symbol $i \in \{1, \dots, n\}$ occurs
exactly once, in one of its two orientations; no other symbol occurs. -/
def WellFormedDoubled (n χ : ℕ) (g : DoubledGenome) : Prop :=
  g.length = 2 * χ ∧ (∀ c ∈ g, c ≠ []) ∧
    (g.flatten.map Prod.fst).Perm
      ((List.range' 1 n).flatMap fun i => [(i, false), (i, true)])

/-- The number of adjacencies of `g` absent from `h`, including the two telomeres of each
nonempty chromosome. In a well-formed genome of `n` symbols and `χ` chromosomes there are
`n + χ` adjacencies. Internal links are unordered pairs of extremities; a telomere is a
single extremity. Reversing and changing every sign of a chromosome preserves its links. -/
def breakpointDistance {α : Type} [DecidableEq α] (g h : Genome α) : ℕ :=
  let rightExtremity (s : α × Bool) : α × Bool := (s.1, !s.2)
  let links (c : List (α × Bool)) : List ((α × Bool) × Option (α × Bool)) :=
    -- The sign encodes the left extremity; the right has the opposite orientation.
    (c.zip c.tail).map (fun (s, t) => (rightExtremity s, some t)) ++
      c.head?.toList.map (fun s => (s, none)) ++
      c.getLast?.toList.map (fun s => (rightExtremity s, none))
  let otherLinks := h.flatMap links
  (g.flatMap links).countP fun e =>
    let swapped := match e.2 with
      | none => e
      | some t => (t, some e.1)
    !(otherLinks.any fun f => decide (e = f ∨ swapped = f))

/-- Label every occurrence by the copy label assigned to its underlying symbol, preserving
its orientation and chromosome. -/
def labelCopies (label : ℕ → Bool) (g : Genome ℕ) : DoubledGenome :=
  g.map (fun c => c.map fun s => ((s.1, label s.1), s.2))

/-- The doubled ancestor built from a signed genome and any choice of a first copy for each
symbol, with exactly the twin copy in the corresponding chromosome of the second half. -/
def doubledAncestor (g : Genome ℕ) (label : ℕ → Bool) : DoubledGenome :=
  labelCopies label g ++ labelCopies (fun i => !label i) g

/-- The guided score is the distance from the doubled ancestor to `t` plus the distance
from the ordinary ancestor to the one outgroup `r`. -/
def guidedScore (t : DoubledGenome) (r a : Genome ℕ) (label : ℕ → Bool) : ℕ :=
  breakpointDistance (doubledAncestor a label) t + breakpointDistance a r

/-- Input consists of the doubled terminal genome, the undoubled outgroup, and a score bound. -/
abbrev InstanceData := DoubledGenome × Genome ℕ × ℕ

/-- The decision version of guided halving: the outgroup specifies the alphabet size and
chromosome count; a feasible witness is a well-formed ancestor and a labeling achieving the
bound. Malformed instances, including undecodable bitstrings, are no-instances. -/
noncomputable def guidedGenomeHalvingDec : Cslib.Complexity.DecisionProblem := fun bits =>
  match bitDecode (α := InstanceData) bits with
  | none => false
  | some (t, r, k) => open Classical in
    let n := r.flatten.length
    let χ := r.length
    decide (WellFormed n χ r ∧ WellFormedDoubled n χ t ∧
      ∃ (a : Genome ℕ) (label : ℕ → Bool), WellFormed n χ a ∧ guidedScore t r a label ≤ k)

/-- The first two median inputs become the doubled terminal genome by assigning opposite
constant copy labels to the two inputs. -/
def medianTerminal (p q : Genome ℕ) : DoubledGenome :=
  labelCopies (fun _ => false) p ++ labelCopies (fun _ => true) q

/-- **An optimal guided halving solution gives a breakpoint median.** Let `p`, `q`, `r` and `a` be
signed genomes on $1, \dots, n$, each with `χ` nonempty linear chromosomes and each symbol occurring
once. If the ancestor `a` with the labeling `label` minimizes the guided score for the terminal
genome made from `p` and `q`, with `r` as the outgroup, among all such genomes and all labelings,
then `a` is a breakpoint median of `p`, `q` and `r` among all such genomes: no such genome has a
smaller sum of breakpoint distances to `p`, `q` and `r`. No constant-label restriction is imposed on
the minimizing witness.

Source: C. Zheng, Q. Zhu, Z. Adam and D. Sankoff, *Guided genome halving: hardness, heuristics
and the history of the Hemiascomycetes*, Bioinformatics 24 (2008), i96–i104, Section 5,
Lemmas 1–2 and Theorem 1, https://doi.org/10.1093/bioinformatics/btn146. -/
public theorem_wanted median_of_guidedGenomeHalving_optimal {n χ : ℕ} {p q r a : Genome ℕ}
    {label : ℕ → Bool} (hp : WellFormed n χ p) (hq : WellFormed n χ q)
    (hr : WellFormed n χ r) (ha : WellFormed n χ a)
    (hmin : ∀ (b : Genome ℕ) (other : ℕ → Bool), WellFormed n χ b →
      guidedScore (medianTerminal p q) r a label ≤ guidedScore (medianTerminal p q) r b other) :
    ∀ b : Genome ℕ, WellFormed n χ b →
      breakpointDistance a p + breakpointDistance a q + breakpointDistance a r ≤
      breakpointDistance b p + breakpointDistance b q + breakpointDistance b r

/-- **NP-hardness of guided genome halving.** The one-outgroup decision problem with
breakpoint distance and a score bound is NP-hard under polynomial-time many-one reductions.

Source: C. Zheng, Q. Zhu, Z. Adam and D. Sankoff, *Guided genome halving: hardness, heuristics
and the history of the Hemiascomycetes*, Bioinformatics 24 (2008), i96–i104, Section 5,
Theorem 1, https://doi.org/10.1093/bioinformatics/btn146. -/
public theorem_wanted guidedGenomeHalving_npHard :
    Cslib.Complexity.NPHard guidedGenomeHalvingDec

end MetaMathlibExt.Complexity.NPComplete.GuidedGenomeHalving

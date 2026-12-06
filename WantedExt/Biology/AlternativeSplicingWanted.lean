/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Infix

/-! # Alternative splicing events and their codes -/

@[expose] public section

namespace WantedExt.Biology.AlternativeSplicingWanted

inductive SiteType where
  | start | donor | acceptor | polyadenylation
  deriving DecidableEq

/-- Coordinates increase from 5′ to 3′ along the locus's transcriptional orientation. -/
structure Site where
  pos : ℤ
  kind : SiteType
  deriving DecidableEq

structure Transcript where
  sites : List Site
  nonempty : sites ≠ []
  ordered : sites.Pairwise (fun s t => s.pos < t.pos)

inductive Boundary where
  | first
  | site (s : Site)
  | last
  deriving DecidableEq

def Before : Boundary → Boundary → Prop
  | .first, .site _ => True
  | .first, .last => True
  | .site s, .site t => s.pos < t.pos
  | .site _, .last => True
  | _, _ => False

def augmentedSites (t : Transcript) : List Boundary :=
  [.first] ++ t.sites.map Boundary.site ++ [.last]

def Common (t u : Transcript) (b : Boundary) : Prop :=
  b ∈ augmentedSites t ∧ b ∈ augmentedSites u

def Variable (t u : Transcript) (s : Site) : Prop :=
  (s ∈ t.sites ∧ s ∉ u.sites) ∨ (s ∈ u.sites ∧ s ∉ t.sites)

def Covered (t : Transcript) (s : Site) : Prop :=
  ∃ a ∈ t.sites, ∃ b ∈ t.sites, a.pos ≤ s.pos ∧ s.pos ≤ b.pos

def AlternativeSpliceSite (t u : Transcript) (s : Site) : Prop :=
  Variable t u s ∧ (s.kind = .donor ∨ s.kind = .acceptor) ∧ Covered t s ∧ Covered u s

def Between (left right : Boundary) (s : Site) : Prop :=
  Before left (.site s) ∧ Before (.site s) right

/-- The complete variable run between consecutive common boundaries; `IsInfix` expresses
consecutiveness within each transcript, including an empty contribution. -/
def IsEvent (t u : Transcript) (left right : Boundary) (sites : List Site) : Prop :=
  Before left right ∧ Common t u left ∧ Common t u right ∧
    (∀ b, Before left b → Before b right → ¬ Common t u b) ∧
    sites.Pairwise (fun s r => s.pos < r.pos) ∧
    (∀ s, s ∈ sites ↔ (s ∈ t.sites ∨ s ∈ u.sites) ∧ Between left right s) ∧
    (∀ s ∈ sites, Variable t u s) ∧
    (sites.filter (fun s => decide (s ∈ t.sites))).IsInfix t.sites ∧
    (sites.filter (fun s => decide (s ∈ u.sites))).IsInfix u.sites ∧
    ∃ s ∈ sites, AlternativeSpliceSite t u s

structure Event where
  t : Transcript
  u : Transcript
  left : Boundary
  right : Boundary
  sites : List Site
  isEvent : IsEvent t u left right sites

def siteSymbol : SiteType → String
  | .start => "["
  | .donor => "^"
  | .acceptor => "-"
  | .polyadenylation => "]"

def numberedStructure (t : Transcript) (sites : List Site) : List (ℕ × SiteType) :=
  sites.zipIdx.filterMap fun (s, i) =>
    if s ∈ t.sites then some (i + 1, s.kind) else none

def firstNumber (tokens : List (ℕ × SiteType)) : ℕ :=
  (tokens.head?.map Prod.fst).getD 0

/-- Empty structures precede nonempty structures; otherwise the first numbered site decides. -/
def tComesFirst (e : Event) : Bool :=
  decide (firstNumber (numberedStructure e.t e.sites) ≤
    firstNumber (numberedStructure e.u e.sites))

def firstTranscript (e : Event) : Transcript :=
  if tComesFirst e then e.t else e.u

def renderStructure (tokens : List (ℕ × SiteType)) : String :=
  if tokens.isEmpty then "0"
  else tokens.foldl (fun text token => text ++ toString token.1 ++ siteSymbol token.2) ""

def code (e : Event) : String :=
  let t := renderStructure (numberedStructure e.t e.sites)
  let u := renderStructure (numberedStructure e.u e.sites)
  if tComesFirst e then t ++ "," ++ u else u ++ "," ++ t

/-- The ordered site types and assignments to the canonically first transcript, without
coordinates or common flanking sites. Variable sites belong to exactly one transcript. -/
def relativeStructure (e : Event) : List (SiteType × Bool) :=
  e.sites.map fun s => (s.kind, decide (s ∈ (firstTranscript e).sites))

def SameStructure (e f : Event) : Prop :=
  relativeStructure e = relativeStructure f

/-- A code contains exactly the numbered symbols assigned to each transcript, in order. -/
def Encodes (e : Event) (c : String) : Prop :=
  ∃ a b : List (ℕ × SiteType),
    a.Pairwise (fun x y => x.1 < y.1) ∧ b.Pairwise (fun x y => x.1 < y.1) ∧
    (∀ i k, (i, k) ∈ a ↔ ∃ j : Fin e.sites.length,
      i = j.val + 1 ∧ k = (e.sites[j]).kind ∧ e.sites[j] ∈ (firstTranscript e).sites) ∧
    (∀ i k, (i, k) ∈ b ↔ ∃ j : Fin e.sites.length,
      i = j.val + 1 ∧ k = (e.sites[j]).kind ∧ e.sites[j] ∉ (firstTranscript e).sites) ∧
    firstNumber a ≤ firstNumber b ∧
    c = renderStructure a ++ "," ++ renderStructure b

/-- Alternative splicing codes completely characterize relative exon–intron event structure:
two events have the same code exactly when their variable sites, in transcriptional genomic
order, have the same types and assignments to the two canonically ordered transcripts.
Every admissible pairwise event receives a code, with no restriction to classical categories.
Events use finite ordered annotated-transcript site lists, virtual first and last boundaries,
maximal variable runs between consecutive common sites, consecutive transcript contributions,
and at least one variable donor or acceptor covered by both primary transcripts.
Site numbering runs from one through the run length; the symbols are `[`, `^`, `-`, and `]`,
and an empty contribution is `0`. Transcript names are immaterial: the empty contribution
comes first, and otherwise structures are ordered by their first numbered site. Coordinates
are oriented from 5′ to 3′, reversing the reference genomic axis on a reverse-strand locus.

Source: M. Sammeth, S. Foissac and R. Guigó, "A general definition and nomenclature for
alternative splicing events", PLoS Computational Biology (2008), Definitions 1–4 and
"A Flexible Code for Alternative Splicing Events", https://doi.org/10.1371/journal.pcbi.1000147.
-/
public theorem_wanted code_complete_invariant :
  (∀ e f : Event, code e = code f ↔ SameStructure e f) ∧
    (∀ e : Event, ∃ c : String, c = code e ∧ Encodes e c)

end WantedExt.Biology.AlternativeSplicingWanted

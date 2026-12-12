/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CodonOmega
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! # The standard genetic code

The canonical translation table and its fibre specification.
-/

namespace WantedExt.Biology.StandardGeneticCodeWanted

open MathlibExt.Biology.Phylogenetics.CodonModel

/-- The 20 standard amino acids. -/
inductive AminoAcid
  | ala | arg | asn | asp | cys | gln | glu | gly | his | ile
  | leu | lys | met | phe | pro | ser | thr | trp | tyr | val
  deriving DecidableEq

local notation "A" => (0 : Fin 4)
local notation "C" => (1 : Fin 4)
local notation "G" => (2 : Fin 4)
local notation "U" => (3 : Fin 4)

/-- The codons assigned to each standard amino acid or to Stop (`none`).
Coordinates `0`, `1`, `2` are read from 5′ to 3′; nucleotide indices are
A = 0, C = 1, G = 2, U = 3, with U occupying the codon model's T slot. -/
def codonsFor : Option AminoAcid → List Codon
  | some .ala => [![G, C, U], ![G, C, C], ![G, C, A], ![G, C, G]]
  | some .arg => [![C, G, U], ![C, G, C], ![C, G, A],
      ![C, G, G], ![A, G, A], ![A, G, G]]
  | some .asn => [![A, A, U], ![A, A, C]]
  | some .asp => [![G, A, U], ![G, A, C]]
  | some .cys => [![U, G, U], ![U, G, C]]
  | some .gln => [![C, A, A], ![C, A, G]]
  | some .glu => [![G, A, A], ![G, A, G]]
  | some .gly => [![G, G, U], ![G, G, C], ![G, G, A], ![G, G, G]]
  | some .his => [![C, A, U], ![C, A, C]]
  | some .ile => [![A, U, U], ![A, U, C], ![A, U, A]]
  | some .leu => [![U, U, A], ![U, U, G], ![C, U, U],
      ![C, U, C], ![C, U, A], ![C, U, G]]
  | some .lys => [![A, A, A], ![A, A, G]]
  | some .met => [![A, U, G]]
  | some .phe => [![U, U, U], ![U, U, C]]
  | some .pro => [![C, C, U], ![C, C, C], ![C, C, A], ![C, C, G]]
  | some .ser => [![U, C, U], ![U, C, C], ![U, C, A],
      ![U, C, G], ![A, G, U], ![A, G, C]]
  | some .thr => [![A, C, U], ![A, C, C], ![A, C, A], ![A, C, G]]
  | some .trp => [![U, G, G]]
  | some .tyr => [![U, A, U], ![U, A, C]]
  | some .val => [![G, U, U], ![G, U, C], ![G, U, A], ![G, U, G]]
  | none => [![U, A, A], ![U, A, G], ![U, G, A]]

/-- Every fibre of the translation map is exactly its row in the standard code table. -/
def IsStandardCode (g : Codon → Option AminoAcid) : Prop :=
  ∀ (c : Codon) (a : Option AminoAcid), g c = a ↔ c ∈ codonsFor a

/-- A sense codon translates to one of the 20 standard amino acids. -/
def IsSenseCodon (g : Codon → Option AminoAcid) (c : Codon) : Prop :=
  (g c).isSome = true

/-- A stop (termination or nonsense) codon translates to Stop. -/
def IsStopCodon (g : Codon → Option AminoAcid) (c : Codon) : Prop :=
  g c = none

/-- The standard genetic code translates every three-base mRNA codon, read 5′ to 3′,
to one of the 20 standard amino acids (`some a`) or Stop (`none`), with exactly the
assignments in `codonsFor`. Sense and stop codons are specified by `IsSenseCodon`
and `IsStopCodon`. The existing codon model's A, C, G, T indices are interpreted
as A, C, G, U, respectively.

Sources: A. Elzanowski and J. Ostell, "The Genetic Codes", NCBI, updated
23 September 2024, translation table 1, "The Standard Code",
https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi;
E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer (2025),
Chapter 32, Section II.A, "Codons". -/
def standardGeneticCode :
    {g : Codon → Option AminoAcid // IsStandardCode g} := by
  let aminoAcids : List AminoAcid :=
    [.ala, .arg, .asn, .asp, .cys, .gln, .glu, .gly, .his, .ile,
      .leu, .lys, .met, .phe, .pro, .ser, .thr, .trp, .tyr, .val]
  let lookup : Codon → Option AminoAcid := fun c =>
    aminoAcids.find? (fun a => decide (c ∈ codonsFor (some a)))
  refine ⟨lookup, ?_⟩
  intro c a
  cases a with
  | none =>
    revert c
    decide
  | some a => cases a <;> revert c <;> decide

end WantedExt.Biology.StandardGeneticCodeWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! # α-carbon configurations of amino acids and peptides -/

namespace AminoAcidStereochemistry

/-- **α-carbon configurations of amino acids and peptides.** Label the 20 common amino
acids by `Fin 20`, with `0` denoting glycine. The α carbon of glycine has two hydrogens
and is achiral; each other amino acid has four different substituents there. In the model,
these have two α configurations, `false` for L and `true` for D. Thus exactly 19 amino acids
have a chiral α carbon, each with two configurations, while glycine has none.

A peptide of positive length `n` is a fixed sequence `Fin n → Fin 20`. If `g` positions
are glycine, an α-configuration pattern assigns L or D only at the remaining positions.
There are `2 ^ (n - g)` patterns and exactly one all-L pattern. Switching L and D at every
such position is an involution with no fixed point if `n - g ≥ 1`. In particular the count
includes peptides consisting entirely of glycine. No other stereo feature is counted here.

For threonine the first bit records L or D at carbon 2, and the second records S or R at
carbon 3 (`false` or `true`, respectively). The four pairs of bits are the four
stereoisomers. Flipping both bits gives the mirror configuration, and the L form of
threonine `(false, true)` and the L form of its diastereomer `(false, false)` each pair with
the corresponding D form. These two pairs are disjoint and exhaustive.

Source for the chemical setting: J. McMurry, *Organic Chemistry*, OpenStax (2023), §26.1,
“Structures of Amino Acids”, Table 26.1, the discussion of chirality, and Problem 26-3,
https://openstax.org/books/organic-chemistry/pages/26-1-structures-of-amino-acids.
The counts and pairing statements are consequences of the finite configuration model, not
separate results stated in the source. -/
public theorem_wanted alphaCarbonConfigurations :
    let gly : Fin 20 := 0
    let alpha (a : Fin 20) := {_b : Bool // a ≠ gly}
    let mirror (p : Bool × Bool) := (!p.1, !p.2)
    let lThr : Bool × Bool := (false, true)
    let lAllo : Bool × Bool := (false, false)
    let thr : Finset (Bool × Bool) := {lThr, mirror lThr}
    let allo : Finset (Bool × Bool) := {lAllo, mirror lAllo}
    (Fintype.card {a : Fin 20 // a ≠ gly} = 19 ∧
      (∀ a : Fin 20, a ≠ gly → Fintype.card (alpha a) = 2) ∧ Fintype.card (alpha gly) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ residues : Fin n → Fin 20,
      let g := Fintype.card {i : Fin n // residues i = gly}
      let Site := {i : Fin n // residues i ≠ gly}
      let Pattern := Site → Bool
      let switch (p : Pattern) : Pattern := fun i => !(p i)
      Fintype.card Pattern = 2 ^ (n - g) ∧ (∃! p : Pattern, ∀ i, p i = false) ∧
        Function.Involutive switch ∧ (1 ≤ n - g → ∀ p : Pattern, switch p ≠ p)) ∧
    (Fintype.card (Bool × Bool) = 4 ∧ Disjoint thr allo ∧ thr ∪ allo = Finset.univ)

end AminoAcidStereochemistry

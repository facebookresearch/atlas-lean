/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import WantedExt.Biology.StandardGeneticCodeWanted

/-! # α-carbon configurations of amino acids and peptides -/

namespace WantedExt.Biology.Biochemistry.AminoAcidStereochemistry

open StandardGeneticCodeWanted (AminoAcid)

/-- **α-carbon configurations of amino acids and peptides.** For each standard `AminoAcid`,
`alphaGroups` lists its four α-carbon substituents: hydrogen, the nitrogen-bearing group,
the carboxyl group, and the side chain. Only equality of group identities matters. Glycine's
side chain is hydrogen; each other row has four distinct groups. A carbon with four distinct
groups is chiral in this model, with two α configurations, `false` for L and `true` for D.
Exactly 19 amino acids have a chiral α carbon, each with two configurations; glycine has none.

A peptide of positive length `n` is a fixed sequence `Fin n → AminoAcid`. If `g` positions
are glycine, an α-configuration pattern assigns L or D only at the remaining positions.
There are `2 ^ (n - g)` patterns and exactly one all-L pattern. Switching L and D at every
such position is an involution with no fixed point if `n - g ≥ 1`. The bound `1 ≤ n` is the
page's definition of a peptide; the counts also hold for `n = 0`.

Threonine's tetrahedral carbons are 2, 3 and 4, in that order; the planar carboxyl carbon
is not a candidate. The group row for carbon 2 is `alphaGroups .thr`. At carbon 3 the four
distinct groups are hydrogen, hydroxyl, methyl, and the branch toward carbon 2. At carbon 4
the substituents are three hydrogens and the branch toward carbon 3. Thus precisely carbons
2 and 3 are chiral. The four assignments on those centres form two disjoint mirror pairs.
The L-threonine assignment is L at carbon 2 and R at carbon 3; its L diastereomer is L and S.
The D partner in each pair is obtained by switching the configuration at both centres.

Source for the chemical setting: J. McMurry, *Organic Chemistry*, OpenStax (2023), §26.1,
“Structures of Amino Acids”, Table 26.1, the discussion of chirality, and Problem 26-3,
https://openstax.org/books/organic-chemistry/pages/26-1-structures-of-amino-acids.
The counts and pairing statements follow from the given group and configuration data; the
source does not state them separately. -/
public theorem_wanted alphaCarbonConfigurations :
    (∀ {Group : Type*} (alphaGroups : AminoAcid → Fin 4 → Group),
      alphaGroups .gly 0 = alphaGroups .gly 3 →
      (∀ a : AminoAcid, a ≠ .gly → Function.Injective (alphaGroups a)) →
      let Chiral (a : AminoAcid) := Function.Injective (alphaGroups a)
      let AlphaConfig (a : AminoAcid) := {_b : Bool // Chiral a}
      Nat.card {a : AminoAcid // Chiral a} = 19 ∧
      (∀ a : AminoAcid, Chiral a → Nat.card (AlphaConfig a) = 2) ∧
      Nat.card (AlphaConfig .gly) = 0 ∧
      ∀ (betaGroups : Fin 4 → Group) (methylBranch : Group),
        Function.Injective betaGroups →
        let hydrogen := alphaGroups .thr 0
        let thrGroups : Fin 3 → Fin 4 → Group :=
          ![alphaGroups .thr, betaGroups, ![hydrogen, hydrogen, hydrogen, methylBranch]]
        let Centre := {i : Fin 3 // Function.Injective (thrGroups i)}
        let Pattern := Centre → Bool
        let mirror (p : Pattern) : Pattern := fun i => !(p i)
        let lThr : Pattern := fun i => decide (i.val = 1)
        let lAllo : Pattern := fun _ => false
        let thr : Set Pattern := {lThr, mirror lThr}
        let allo : Set Pattern := {lAllo, mirror lAllo}
        (∀ i : Fin 3, Function.Injective (thrGroups i) ↔ i = 0 ∨ i = 1) ∧
        Nat.card Centre = 2 ∧ Nat.card Pattern = 4 ∧ Function.Involutive mirror ∧
        (∀ p : Pattern, mirror p ≠ p) ∧ Disjoint thr allo ∧ thr ∪ allo = Set.univ) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (residues : Fin n → AminoAcid),
      let g := Fintype.card {i : Fin n // residues i = .gly}
      let Site := {i : Fin n // residues i ≠ .gly}
      let Pattern := Site → Bool
      let switch (p : Pattern) : Pattern := fun i => !(p i)
      Fintype.card Pattern = 2 ^ (n - g) ∧ (∃! p : Pattern, ∀ i, p i = false) ∧
        Function.Involutive switch ∧ (1 ≤ n - g → ∀ p : Pattern, switch p ≠ p))

end WantedExt.Biology.Biochemistry.AminoAcidStereochemistry

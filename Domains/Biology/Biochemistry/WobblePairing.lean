/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CodonOmega
public import Mathlib.Data.Finset.Card

/-!
# Wobble pairing at the third codon position

`WantedExt.Biology.WobblePairingWanted.wobbleThirdBases` records Crick's table of codon
third bases permitted by each anticodon first base, including inosine.

## Main results

* `WantedExt.Biology.WobblePairingWanted.wobbleThirdBases_card` gives the five cardinalities
  and excludes pairing with C alone or A alone, by checking every anticodon first base.

Source: F. H. C. Crick, "Codon–anticodon pairing: the wobble hypothesis",
Journal of Molecular Biology 19(2) (1966), 548–555, Table 1, p. 552, and the
prediction that it is not possible to code for C alone or A alone,
https://doi.org/10.1016/S0022-2836(66)80022-0.
-/

@[expose] public section

namespace WantedExt.Biology.WobblePairingWanted
open MathlibExt.Biology.Phylogenetics.CodonModel

/-- The codon third bases that each anticodon first (5′) base can pair with, as in
Table 1 of Crick (1966): `U` pairs with `A` or `G`, `C` with `G`, `A` with `U`, `G` with
`U` or `C`, and inosine with `U`, `C` or `A`. Bases are indexed `A = 0`, `C = 1`, `G = 2`,
`U = 3`; an ordinary anticodon first base is `some b`, and `none` denotes inosine. The
fourth nucleotide index of `Codon` is interpreted as U in this RNA setting.

Source: F. H. C. Crick, "Codon–anticodon pairing: the wobble hypothesis", Journal of
Molecular Biology 19 (1966), 548–555, Table 1, p. 552. -/
def wobbleThirdBases : Option (Fin 4) → Finset (Fin 4)
  | none => {3, 1, 0}
  | some ⟨0, _⟩ => {3}
  | some ⟨1, _⟩ => {2}
  | some ⟨2, _⟩ => {3, 1}
  | some _ => {0, 2}

/-- Codon and anticodon are both indexed from 5′ to 3′ and pair antiparallel.
The anticodon third and second bases pair strictly with the codon first and second
bases, respectively: Watson–Crick partners have indices summing to three.
The anticodon first base pairs with the codon third base under Crick's table. -/
def ReadsCodon (first : Option (Fin 4)) (second third : Fin 4) (c : Codon) : Prop :=
  (c 0).val + third.val = 3 ∧ (c 1).val + second.val = 3 ∧ c 2 ∈ wobbleThirdBases first

/-- Under Crick's wobble rules, an anticodon starting with C or A reads one codon
third base, one starting with G or U reads two, and one starting with inosine reads
three. No anticodon first base permits pairing with C alone or A alone.
Here `R(a) = wobbleThirdBases a`, with nucleotide indices A, C, G, U and codon
positions indexed in 5′ to 3′ order, with antiparallel pairing as in `ReadsCodon`.

Source: F. H. C. Crick, "Codon–anticodon pairing: the wobble hypothesis",
Journal of Molecular Biology 19(2) (1966), 548–555, Table 1, p. 552, and the
prediction that it is not possible to code for C alone or A alone,
https://doi.org/10.1016/S0022-2836(66)80022-0. -/
public theorem wobbleThirdBases_card :
    (wobbleThirdBases (some 1)).card = 1 ∧
    (wobbleThirdBases (some 0)).card = 1 ∧
    (wobbleThirdBases (some 2)).card = 2 ∧
    (wobbleThirdBases (some 3)).card = 2 ∧
    (wobbleThirdBases none).card = 3 ∧
    ∀ a : Option (Fin 4), wobbleThirdBases a ≠ {1} ∧ wobbleThirdBases a ≠ {0}
    := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro a
  cases a with
  | none => decide
  | some b => fin_cases b <;> decide

end WantedExt.Biology.WobblePairingWanted

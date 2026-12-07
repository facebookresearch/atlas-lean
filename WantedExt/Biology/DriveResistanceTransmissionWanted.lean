/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage

@[expose] public section

namespace WantedExt.Biology.DriveResistanceTransmissionWanted

open MathlibExt.Biology.PopulationGenetics.Linkage

/-- A diploid's two haplotypes; `true` denotes `A` at the first locus and `R` at the second.
The ordering only labels the two homologues. -/
abbrev Diploid := (Bool × Bool) × (Bool × Bool)

/-- The number of copies of an allele on two homologues. -/
def copies (a b : Bool) : Fin 3 :=
  if a then (if b then 2 else 1) else (if b then 1 else 0)

/-- The meiosis frequency `Zᵢⱼ` of diploids with `i` drive and `j` resistance copies. -/
noncomputable def genotypeFrequency (Z : Diploid → ℝ) (i j : Fin 3) : ℝ :=
  ∑ z, if copies z.1.1 z.2.1 = i ∧ copies z.1.2 z.2.2 = j then Z z else 0

/-- The frequency of cis double heterozygotes `AR/ar`. -/
def cisFrequency (Z : Diploid → ℝ) : ℝ :=
  Z ((true, true), (false, false)) + Z ((false, false), (true, true))

/-- The frequency of trans double heterozygotes `Ar/aR`. -/
def transFrequency (Z : Diploid → ℝ) : ℝ :=
  Z ((true, false), (false, true)) + Z ((false, true), (true, false))

/-- The haplotype law obtained by sampling one homologue uniformly before transmission. -/
noncomputable def parentalGametes (Z : Diploid → ℝ) (g : Bool × Bool) : ℝ :=
  ∑ z, Z z * ((if z.1 = g then 1 else 0) + (if z.2 = g then 1 else 0)) / 2

/-- Probability of selecting the first homologue at the drive locus. Distortion `δ j`
acts only in drive heterozygotes, where `j = 0, 1, 2` denotes `rr, Rr, RR`. -/
noncomputable def firstHomologueProbability (δ : Fin 3 → ℝ) (z : Diploid) : ℝ :=
  if z.1.1 = z.2.1 then 1 / 2
  else if z.1.1 then 1 / 2 + δ (copies z.1.2 z.2.2)
  else 1 / 2 - δ (copies z.1.2 z.2.2)

/-- Gamete output of a diploid: choose the drive-locus homologue with its distorted
probability, then switch homologues at the resistance locus with probability `c`. -/
noncomputable def gameteOutput (c : ℝ) (δ : Fin 3 → ℝ) (z : Diploid)
    (g : Bool × Bool) : ℝ :=
  let w := firstHomologueProbability δ z
  (1 - c) * (w * (if z.1 = g then 1 else 0) +
    (1 - w) * (if z.2 = g then 1 else 0)) +
  c * (w * (if (z.1.1, z.2.2) = g then 1 else 0) +
    (1 - w) * (if (z.2.1, z.1.2) = g then 1 else 0))

/-- The haplotype law after transmission, summed over the diploid population. -/
noncomputable def transmittedGametes (c : ℝ) (δ : Fin 3 → ℝ)
    (Z : Diploid → ℝ) (g : Bool × Bool) : ℝ :=
  ∑ z, Z z * gameteOutput c δ z g

/-- Transmission identities for a drive locus with a resistance modifier in an infinite
diploid population. `Z` gives the frequencies (nonnegative, summing to one) of ordered
diploids at meiosis, `c` is the recombination fraction, `0 ≤ c ≤ 1/2`, and `δ j`, with
`0 ≤ δ j ≤ 1/2`, is the segregation distortion of drive heterozygotes carrying `j` copies of
`R` (`j = 0, 1, 2` for `rr, Rr, RR`). Let `x` be the haplotype law before transmission, with
allele frequencies `p_a` and `p_R`, and `p_a*`, `p_R*` the frequencies after transmission.
Then `Zcis + Ztr = Z₁₁`; `p_a* = p_a - δ̄ H`, with `H = Z₁₀ + Z₁₁ + Z₁₂` and
`δ̄ = (δ₀ Z₁₀ + δ₁ Z₁₁ + δ₂ Z₁₂) / H` (total division: `δ̄ = 0` when `H = 0`); and
`p_R* = p_R + 2 δ₁ (1/2 - c) (Zcis - Ztr)`. So `p_R* ≠ p_R` forces `c < 1/2`, `Zcis ≠ Ztr`
and `δ₁ > 0`; `p_R*` is the same for every admissible distortion with the same `δ₁`; and
complete dominant resistance, `δ₁ = δ₂ = 0`, gives `p_R* = p_R`. If `Z` is the random union
of `x`, then `Zcis = 2 x_ar x_AR`, `Ztr = 2 x_aR x_Ar`, `Zcis - Ztr = 2D` for the linkage
disequilibrium `D` of `x`, `p_R* = p_R + 4 δ₁ (1/2 - c) D`, and `p_R* ≠ p_R` forces
`c < 1/2`, `D ≠ 0` and `δ₁ > 0`.

Source: R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives",
Genetics (2021), iyaa040, Appendix "Effects of transmission", equations (10)–(14), and
main-text equations (7)–(8), https://doi.org/10.1093/genetics/iyaa040. -/
public theorem_wanted transmissionIdentities
    (Z : Diploid → ℝ) (hZ_nonneg : ∀ z, 0 ≤ Z z) (hZ_sum : ∑ z, Z z = 1)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_le_half : c ≤ 1 / 2)
    (δ : Fin 3 → ℝ) (hδ_nonneg : ∀ j, 0 ≤ δ j) (hδ_le_half : ∀ j, δ j ≤ 1 / 2) :
    let Zij := genotypeFrequency Z
    let Zcis := cisFrequency Z
    let Ztr := transFrequency Z
    let x := parentalGametes Z
    let xStar := transmittedGametes c δ Z
    let pA := alleleFreqFst x true
    let pa := 1 - pA
    let pR := alleleFreqSnd x true
    let paStar := alleleFreqFst xStar false
    let pRStar := alleleFreqSnd xStar true
    let H := Zij 1 0 + Zij 1 1 + Zij 1 2
    let δbar := (δ 0 * Zij 1 0 + δ 1 * Zij 1 1 + δ 2 * Zij 1 2) / H
    Zcis + Ztr = Zij 1 1 ∧
    paStar = pa - δbar * H ∧
    pRStar = pR + 2 * δ 1 * (1 / 2 - c) * (Zcis - Ztr) ∧
    (pRStar ≠ pR → c < 1 / 2 ∧ Zcis ≠ Ztr ∧ 0 < δ 1) ∧
    (∀ ε : Fin 3 → ℝ, (∀ j, 0 ≤ ε j) → (∀ j, ε j ≤ 1 / 2) → ε 1 = δ 1 →
      alleleFreqSnd (transmittedGametes c ε Z) true = pRStar) ∧
    (δ 1 = 0 ∧ δ 2 = 0 → pRStar = pR) ∧
    ((∀ z, Z z = x z.1 * x z.2) →
      Zcis = 2 * x (false, false) * x (true, true) ∧
      Ztr = 2 * x (false, true) * x (true, false) ∧
      Zcis - Ztr = 2 * linkageDiseq x ∧
      pRStar = pR + 4 * δ 1 * (1 / 2 - c) * linkageDiseq x ∧
      (pRStar ≠ pR → c < 1 / 2 ∧ linkageDiseq x ≠ 0 ∧ 0 < δ 1))

end WantedExt.Biology.DriveResistanceTransmissionWanted

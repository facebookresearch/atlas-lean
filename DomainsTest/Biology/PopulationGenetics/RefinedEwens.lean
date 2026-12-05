/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RefinedEwens
public import Domains.Biology.PopulationGenetics.Coalescent.Ewens
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the refined Ewens sampling formula

With one class the formula is the Ewens sampling formula, and it need not vanish at a matrix that
is the allele-count matrix of no sample. For two classes and samples of two
genes, the five allelic compositions (one allele of class `0` or `1` carried by both genes, two
alleles of class `0`, two of class `1`, one of each class) have the weights
`θ_l / (θ (θ + 1))`, `θ_l² / (θ (θ + 1))` and `2 θ_0 θ_1 / (θ (θ + 1))`, with `θ = θ_0 + θ_1`,
computed from the definition, which sum to one; the three with two alleles, which merge to the
partition `{1, 1}`, have total weight `θ / (θ + 1)`, the Ewens weight of two alleles. Steps of the
urn of Hoppe with two black balls from the empty sample and from one gene of class `0`, and a
negative step when some `θ_l < 0` although `θ > 0`; steps of the removal of a gene, the allelic
composition of a labelled sample, and multinomial sampling of one gene.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace DomainsTest.Biology.PopulationGenetics.RefinedEwens

open Domains.Biology.PopulationGenetics.RefinedEwens
open MathlibExt.Biology.PopulationGenetics.Ewens MathlibExt.Biology.PopulationGenetics.Coalescent

/-! ### One class -/

/-- With one class, the refined Ewens sampling formula on matrices is the Ewens sampling formula
on allele-count configurations. -/
example (t : ℝ) (n : ℕ) (b : ℕ → ℕ) :
    refinedEwensConfigProb (fun _ : Fin 1 => t) n (fun _ => b) = ewensConfigProb t n b := by
  simp [refinedEwensConfigProb, ewensConfigProb]

/-- … and on multiple partitions it is the Ewens sampling formula on partitions: the composition
of three genes with one allele carried by two of them and one by the third. -/
example (t : ℝ) :
    refinedEwensProb (fun _ : Fin 1 => t)
        (⟨![{2, 1}], by decide, by decide⟩ : MultiPartition 1 3) =
      ewensProb t (⟨{2, 1}, by decide, by decide⟩ : Nat.Partition 3) := by
  rw [refinedEwensProb_one]
  rfl

/-- The formula need not vanish at a matrix that is the allele-count matrix of no sample: with one
class, `θ_1 = 1`, `n = 1` and the zero matrix it is `1`. -/
example : refinedEwensConfigProb (fun _ : Fin 1 => (1 : ℝ)) 1 (fun _ _ => 0) = 1 := by
  simp [refinedEwensConfigProb]

/-! ### Two classes -/

/-- The empty sample. -/
def empty : MultiPartition 2 0 := ⟨![0, 0], by decide, by decide⟩

/-- One gene, of class `0`. -/
def single0 : MultiPartition 2 1 := ⟨![{1}, 0], by decide, by decide⟩

/-- Two genes carrying one allele of class `0`. -/
def double0 : MultiPartition 2 2 := ⟨![{2}, 0], by decide, by decide⟩

/-- Two genes carrying one allele of class `1`. -/
def double1 : MultiPartition 2 2 := ⟨![0, {2}], by decide, by decide⟩

/-- Two genes carrying two alleles of class `0`. -/
def pair00 : MultiPartition 2 2 := ⟨![{1, 1}, 0], by decide, by decide⟩

/-- Two genes carrying two alleles of class `1`. -/
def pair11 : MultiPartition 2 2 := ⟨![0, {1, 1}], by decide, by decide⟩

/-- Two genes carrying one allele of each class. -/
def pair01 : MultiPartition 2 2 := ⟨![{1}, {1}], by decide, by decide⟩

/-- One allele of class `0` carried by both genes: `θ_0 / (θ (θ + 1))`. -/
theorem refinedEwensProb_double0 {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ double0 = θ 0 / ((θ 0 + θ 1) * (θ 0 + θ 1 + 1)) := by
  have := hθ 0; have := hθ 1
  simp [refinedEwensProb, refinedEwensConfigProb, double0, MultiPartition.count,
    ascPochhammer_succ_eval, prod_Icc_succ_top, Nat.factorial, Fin.sum_univ_two,
    Fin.prod_univ_two]

/-- One allele of class `1` carried by both genes: `θ_1 / (θ (θ + 1))`. -/
theorem refinedEwensProb_double1 {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ double1 = θ 1 / ((θ 0 + θ 1) * (θ 0 + θ 1 + 1)) := by
  have := hθ 0; have := hθ 1
  simp [refinedEwensProb, refinedEwensConfigProb, double1, MultiPartition.count,
    ascPochhammer_succ_eval, prod_Icc_succ_top, Nat.factorial, Fin.sum_univ_two,
    Fin.prod_univ_two]

/-- Two alleles of class `0`: `θ_0² / (θ (θ + 1))`. -/
theorem refinedEwensProb_pair00 {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ pair00 = θ 0 ^ 2 / ((θ 0 + θ 1) * (θ 0 + θ 1 + 1)) := by
  have := hθ 0; have := hθ 1
  simp [refinedEwensProb, refinedEwensConfigProb, pair00, MultiPartition.count,
    ascPochhammer_succ_eval, prod_Icc_succ_top, Nat.factorial, Fin.sum_univ_two,
    Fin.prod_univ_two]

/-- Two alleles of class `1`: `θ_1² / (θ (θ + 1))`. -/
theorem refinedEwensProb_pair11 {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ pair11 = θ 1 ^ 2 / ((θ 0 + θ 1) * (θ 0 + θ 1 + 1)) := by
  have := hθ 0; have := hθ 1
  simp [refinedEwensProb, refinedEwensConfigProb, pair11, MultiPartition.count,
    ascPochhammer_succ_eval, prod_Icc_succ_top, Nat.factorial, Fin.sum_univ_two,
    Fin.prod_univ_two]

/-- One allele of each class: `2 θ_0 θ_1 / (θ (θ + 1))`. -/
theorem refinedEwensProb_pair01 {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ pair01 = 2 * θ 0 * θ 1 / ((θ 0 + θ 1) * (θ 0 + θ 1 + 1)) := by
  have := hθ 0; have := hθ 1
  simp [refinedEwensProb, refinedEwensConfigProb, pair01, MultiPartition.count,
    ascPochhammer_succ_eval, prod_Icc_succ_top, Nat.factorial, Fin.sum_univ_two,
    Fin.prod_univ_two]
  field_simp

/-- The five weights of the compositions of two genes, each computed from the definition, sum
to one. -/
example {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ double0 + refinedEwensProb θ double1 + refinedEwensProb θ pair00 +
      refinedEwensProb θ pair11 + refinedEwensProb θ pair01 = 1 := by
  rw [refinedEwensProb_double0 hθ, refinedEwensProb_double1 hθ, refinedEwensProb_pair00 hθ,
    refinedEwensProb_pair11 hθ, refinedEwensProb_pair01 hθ]
  have := hθ 0; have := hθ 1
  field_simp
  ring

/-- Merging the classes of each composition of two genes carrying two alleles gives the partition
`{1, 1}`. -/
example : pair00.merge.parts = {1, 1} ∧ pair11.merge.parts = {1, 1} ∧
    pair01.merge.parts = {1, 1} := by decide

/-- The weights of these three compositions sum to `θ / (θ + 1)`, the Ewens weight of two alleles
in a sample of two genes. -/
example {θ : Fin 2 → ℝ} (hθ : ∀ l, 0 < θ l) :
    refinedEwensProb θ pair00 + refinedEwensProb θ pair11 + refinedEwensProb θ pair01 =
      (θ 0 + θ 1) / (θ 0 + θ 1 + 1) := by
  rw [refinedEwensProb_pair00 hθ, refinedEwensProb_pair11 hθ, refinedEwensProb_pair01 hθ]
  have := hθ 0; have := hθ 1
  field_simp
  ring

/-! ### The urn of Hoppe with two black balls -/

/-- The first gene carries a new allele of class `0` with probability `θ_0 / θ`. -/
example (θ : Fin 2 → ℝ) : coloredHoppeStep θ empty single0 = θ 0 / (θ 0 + θ 1) := by
  simp (config := { decide := true }) [coloredHoppeStep, empty, single0, Fin.sum_univ_two]

/-- With `θ = (-5, 10)`, so `θ_0 + θ_1 > 0` and the rows sum to one, the entry for a new allele
of class `0` is `-1`: the urn's steps are probabilities only when every `θ_l ≥ 0`
(`coloredHoppeStep_nonneg`). -/
example : coloredHoppeStep ![-5, 10] empty single0 = -1 := by
  simp (config := { decide := true }) [coloredHoppeStep, empty, single0, Fin.sum_univ_two]
  norm_num

/-- After one gene of class `0`, the second gene copies it with probability `1 / (θ + 1)`. -/
example (θ : Fin 2 → ℝ) : coloredHoppeStep θ single0 double0 = 1 / (θ 0 + θ 1 + 1) := by
  simp (config := { decide := true }) [coloredHoppeStep, single0, double0, Fin.sum_univ_two,
    MultiPartition.count]

/-- … carries a new allele of class `0` with probability `θ_0 / (θ + 1)` … -/
example (θ : Fin 2 → ℝ) : coloredHoppeStep θ single0 pair00 = θ 0 / (θ 0 + θ 1 + 1) := by
  simp (config := { decide := true }) [coloredHoppeStep, single0, pair00, Fin.sum_univ_two,
    MultiPartition.count]

/-- … and a new allele of class `1` with probability `θ_1 / (θ + 1)`. -/
example (θ : Fin 2 → ℝ) : coloredHoppeStep θ single0 pair01 = θ 1 / (θ 0 + θ 1 + 1) := by
  simp (config := { decide := true }) [coloredHoppeStep, single0, pair01, Fin.sum_univ_two,
    MultiPartition.count]

/-! ### Removing a gene -/

/-- Removing one of two genes of different classes leaves the gene of class `0` with
probability `1 / 2`. -/
example : deleteProb pair01 single0 = 1 / 2 := by
  simp (config := { decide := true }) [deleteProb, single0, pair01, Fin.sum_univ_two,
    MultiPartition.count]
  norm_num

/-- Removing one of two copies of an allele of class `0` leaves one copy. -/
example : deleteProb double0 single0 = 1 := by
  simp (config := { decide := true }) [deleteProb, single0, double0, Fin.sum_univ_two,
    MultiPartition.count]

/-! ### Labelled samples -/

/-- Three genes carrying the alleles `(0, 5)`, `(0, 5)` and `(1, 3)`, of classes `0`, `0` and
`1`: one allele of class `0` with two copies and one of class `1` with one copy. -/
example : MultiPartition.ofLabels Prod.fst ![((0 : Fin 2), 5), (0, 5), (1, 3)] =
    (⟨![{2}, {1}], by decide, by decide⟩ : MultiPartition 2 3) := by
  decide

/-- The allelic composition of a sample of one gene. -/
theorem ofLabels_parts_one {k : ℕ} {α : Type*} [DecidableEq α] (c : α → Fin k)
    (y : Fin 1 → α) (l : Fin k) :
    (MultiPartition.ofLabels c y).parts l = if c (y 0) = l then {1} else 0 := by
  have hu : (univ : Finset (Fin 1)) = {0} := rfl
  simp only [MultiPartition.ofLabels, hu, image_singleton, filter_singleton]
  split_ifs <;> simp

/-- One draw from the allele frequencies `x` is of class `0` with probability
`∑_j x 0 j`. -/
example (x : Fin 2 → ℕ → ℝ) : sampleProb x single0 = ∑' j, ENNReal.ofReal (x 0 j) := by
  unfold sampleProb
  rw [← (Equiv.funUnique (Fin 1) (Fin 2 × ℕ)).symm.tsum_eq]
  have hc : ∀ p : Fin 2 × ℕ, MultiPartition.ofLabels Prod.fst
      ((Equiv.funUnique (Fin 1) (Fin 2 × ℕ)).symm p) = single0 ↔ p.1 = 0 := by
    intro p
    rw [MultiPartition.ext_iff, funext_iff, Fin.forall_fin_two]
    simp only [ofLabels_parts_one, Equiv.funUnique_symm_apply]
    rcases p with ⟨l, j⟩
    fin_cases l <;> simp [single0]
  simp_rw [hc]
  simp only [Equiv.funUnique_symm_apply, Fin.prod_univ_one, uniqueElim_const]
  rw [tsum_prod (f := fun (l : Fin 2) (j : ℕ) => if l = 0 then ENNReal.ofReal (x l j) else 0),
    tsum_fintype, Fin.sum_univ_two]
  simp

end DomainsTest.Biology.PopulationGenetics.RefinedEwens

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Zuker
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Probing-weighted RNA ensembles

Chemical footprinting supplies a normalized reactivity `q i ∈ [0, 1]` for each nucleotide:
`0` favors pairing and `1` favors remaining unpaired. Following Zarringhalam et al. (2012),
the distance of a secondary structure from these data is the sum of the absolute differences
between its unpaired indicators and `q`. Every nucleotide contributes, including both
endpoints of each pair and all unpaired positions.

The probing weight is `exp (-β * distance / RT)`, equivalently the product of the
per-nucleotide weights. Here `β ≥ 0` is the source's pseudo-energy scaling parameter and
`RT > 0` is the thermal energy; a dimensionless scaling convention absorbs `RT` into `β`.
Definitions are total on real inputs. The physical interpretation assumes normalized
reactivities, nonnegative `β`, and positive `RT`.

This development reuses the secondary structures of `PartitionFunction` and the
nearest-neighbor `Zuker.LoopEnergy` model, not an additive base-pair energy. It inherits the
latter model's scope: zero exterior-loop energy and no dangling-end, terminal-mismatch or
coaxial-stacking terms. It specifies finite weighted ensembles, not a memoized inside/outside
algorithm or a runtime bound.

## References

* K. Zarringhalam, M. M. Meyer, I. Dotu, J. H. Chuang and P. Clote,
  *Integrating Chemical Footprinting Data into RNA Secondary Structure Prediction*,
  PLoS ONE 7(10) (2012), e45160, Definition 1 and equations (2), (8)–(13).
  <https://doi.org/10.1371/journal.pone.0045160>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.Probing

/-- The source's binary status: `0` at either endpoint of a pair, and `1` when unpaired. -/
def unpairedIndicator (P : Finset (ℕ × ℕ)) (i : ℕ) : ℝ :=
  if ∃ p ∈ P, p.1 = i ∨ p.2 = i then 0 else 1

/-- The total absolute discrepancy from normalized probing data, counting all `n` positions.
This is equation (9) of Zarringhalam et al.; the intended data satisfy `0 ≤ q i ≤ 1`. -/
noncomputable def probingDistance {n : ℕ} (q : Fin n → ℝ) (P : Finset (ℕ × ℕ)) : ℝ :=
  ∑ i : Fin n, |unpairedIndicator P i - q i|

/-- The product of the per-nucleotide Boltzmann weights, with the source's thermal scaling
(equations (2) and (10)). Unlike a pair-only weight, it also includes every unpaired position. -/
noncomputable def probingWeight {n : ℕ} (q : Fin n → ℝ) (β RT : ℝ)
    (P : Finset (ℕ × ℕ)) : ℝ :=
  ∏ i : Fin n, Real.exp (-β * |unpairedIndicator P i - q i| / RT)

/-- The product of the local weights is the exponential of the total discrepancy (equation (10)). -/
theorem probingWeight_eq_exp {n : ℕ} (q : Fin n → ℝ) (β RT : ℝ)
    (P : Finset (ℕ × ℕ)) :
    probingWeight q β RT P = Real.exp (-β * probingDistance q P / RT) := by
  simp only [probingWeight, ← Real.exp_sum, probingDistance, Finset.mul_sum, Finset.sum_div]

/-- Every probing weight is strictly positive; no structure is removed by a finite soft penalty. -/
theorem probingWeight_pos {n : ℕ} (q : Fin n → ℝ) (β RT : ℝ)
    (P : Finset (ℕ × ℕ)) : 0 < probingWeight q β RT P := by
  rw [probingWeight_eq_exp]
  exact Real.exp_pos _

variable {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B)

/-- The probing-weighted partition function over the secondary structures in
`PartitionFunction.structures pair m s` (Definition 1 and equation (11)).
`E` is a nearest-neighbor loop-energy model. The physical parameters satisfy
`β ≥ 0`, `RT > 0`, and `0 ≤ q i ≤ 1`; the finite-sum definition is total. -/
noncomputable def partitionFunction (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) : ℝ :=
  ∑ P ∈ PartitionFunction.structures pair m s,
    Real.exp (-Zuker.freeEnergy E P / RT) * probingWeight q β RT P

/-- The empty structure has positive mass, so every probing-weighted partition is positive.
It need not be at least one: unpaired positions also carry probing penalties. -/
theorem partitionFunction_pos (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) : 0 < partitionFunction pair m s E q β RT := by
  apply Finset.sum_pos'
  · intro P _
    exact (mul_pos (Real.exp_pos _) (probingWeight_pos q β RT P)).le
  · refine ⟨∅, (PartitionFunction.mem_structures pair m s ∅).2 ?_, ?_⟩
    · constructor <;> simp
    · exact mul_pos (Real.exp_pos _) (probingWeight_pos q β RT ∅)

/-- The probing-weighted probability of a secondary structure (equation (13)), extended by
zero outside `PartitionFunction.structures pair m s`. The denominator includes every
structure in that ensemble. -/
noncomputable def structureProb (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) (P : Finset (ℕ × ℕ)) : ℝ :=
  if P ∈ PartitionFunction.structures pair m s then
    Real.exp (-Zuker.freeEnergy E P / RT) * probingWeight q β RT P /
      partitionFunction pair m s E q β RT
  else 0

/-- The weighted ensemble is normalized over exactly the admissible structures. -/
theorem sum_structureProb (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ) (β RT : ℝ) :
    ∑ P ∈ PartitionFunction.structures pair m s, structureProb pair m s E q β RT P = 1 := by
  calc
    _ = ∑ P ∈ PartitionFunction.structures pair m s,
        (Real.exp (-Zuker.freeEnergy E P / RT) * probingWeight q β RT P) /
          partitionFunction pair m s E q β RT :=
      Finset.sum_congr rfl fun P hP => by simp only [structureProb, ite_eq_left hP]
    _ = 1 := by
      rw [← Finset.sum_div]
      exact div_self (partitionFunction_pos pair m s E q β RT).ne'

/-- Every structure has nonnegative probability, including the zero extension off the ensemble. -/
theorem structureProb_nonneg (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) (P : Finset (ℕ × ℕ)) : 0 ≤ structureProb pair m s E q β RT P := by
  unfold structureProb
  split_ifs
  · exact (div_pos (mul_pos (Real.exp_pos _) (probingWeight_pos q β RT P))
      (partitionFunction_pos pair m s E q β RT)).le
  · exact le_rfl

/-- The marginal probability of the ordered base pair `(i, j)`: sum the normalized masses
of all admissible structures containing it. Equation (8) is `pairProb_eq_quotient`. -/
noncomputable def pairProb (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) (i j : ℕ) : ℝ :=
  ∑ P ∈ PartitionFunction.structures pair m s with (i, j) ∈ P,
    structureProb pair m s E q β RT P

/-- A pair marginal divides its restricted, unnormalized mass by the full partition once
(equation (8)); it does not renormalize over structures containing the pair. -/
theorem pairProb_eq_quotient (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) (i j : ℕ) :
    pairProb pair m s E q β RT i j =
      (∑ P ∈ PartitionFunction.structures pair m s with (i, j) ∈ P,
        Real.exp (-Zuker.freeEnergy E P / RT) * probingWeight q β RT P) /
          partitionFunction pair m s E q β RT := by
  unfold pairProb
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro P hP
  simp only [structureProb, ite_eq_left (Finset.mem_filter.mp hP).1]

/-- Each base-pair marginal lies in the probability interval. -/
theorem pairProb_mem_Icc (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) (i j : ℕ) : pairProb pair m s E q β RT i j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun P _ => structureProb_nonneg pair m s E q β RT P
  · calc
      _ ≤ ∑ P ∈ PartitionFunction.structures pair m s,
          structureProb pair m s E q β RT P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => structureProb_nonneg pair m s E q β RT P
      _ = 1 := sum_structureProb pair m s E q β RT

/-- Zero probing strength removes the probing penalty, independently of reactivities. -/
@[simp] theorem probingWeight_zero {n : ℕ} (q : Fin n → ℝ) (RT : ℝ)
    (P : Finset (ℕ × ℕ)) : probingWeight q 0 RT P = 1 := by
  simp [probingWeight]

/-- At zero probing strength, the partition is the unweighted loop-energy ensemble.
The loop energy is retained; it is not replaced by an additive base-pair energy. -/
theorem partitionFunction_zero (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ) (RT : ℝ) :
    partitionFunction pair m s E q 0 RT =
      ∑ P ∈ PartitionFunction.structures pair m s, Real.exp (-Zuker.freeEnergy E P / RT) := by
  simp only [partitionFunction, probingWeight_zero, mul_one]

/-- A pair that violates the hairpin or sequence-complementarity requirement has zero mass.
This includes reversed pairs, self-pairs, and positions outside the sequence. -/
theorem pairProb_eq_zero_of_not_candidate (E : Zuker.LoopEnergy) (q : Fin s.length → ℝ)
    (β RT : ℝ) (i j : ℕ)
    (h : ¬ (i + m < j ∧ PartitionFunction.CanPair pair s i j)) :
    pairProb pair m s E q β RT i j = 0 := by
  apply Finset.sum_eq_zero
  intro P hP
  obtain ⟨hP, hij⟩ := Finset.mem_filter.mp hP
  have hs := (PartitionFunction.mem_structures pair m s P).1 hP
  exact (h ⟨hs.loop (i, j) hij, hs.compl (i, j) hij⟩).elim

/-- For nonnegative `β` and positive `RT`, the unnormalized probing weight is at most one. -/
theorem probingWeight_le_one {n : ℕ} (q : Fin n → ℝ) (β RT : ℝ)
    (hβ : 0 ≤ β) (hRT : 0 < RT) (P : Finset (ℕ × ℕ)) : probingWeight q β RT P ≤ 1 := by
  rw [probingWeight_eq_exp, Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg _ hRT.le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
    (Finset.sum_nonneg fun i _ => abs_nonneg (unpairedIndicator P i - q i))

/-- Assigning every observation the missing-data value `1/2` multiplies every structure by
the same positive factor. The factor need not be one, so the raw partition need not be preserved. -/
theorem probingWeight_half (n : ℕ) (β RT : ℝ) (P : Finset (ℕ × ℕ)) :
    probingWeight (fun _ : Fin n => (1 / 2 : ℝ)) β RT P =
      Real.exp (-β * ((n : ℝ) / 2) / RT) := by
  have hd : probingDistance (fun _ : Fin n => (1 / 2 : ℝ)) P = (n : ℝ) / 2 := by
    unfold probingDistance
    have h (i : Fin n) : |unpairedIndicator P i - (1 / 2 : ℝ)| = 1 / 2 := by
      unfold unpairedIndicator
      split_ifs <;> norm_num
    simp_rw [h]
    simp [div_eq_mul_inv]
  rw [probingWeight_eq_exp, hd]

/-- Uniformly missing observations (`q = 1/2`) leave the normalized ensemble unchanged.
The common factor multiplies the unnormalized partition and need not be one. -/
theorem structureProb_half (E : Zuker.LoopEnergy) (β RT : ℝ) (P : Finset (ℕ × ℕ)) :
    structureProb pair m s E (fun _ => 1 / 2) β RT P =
      structureProb pair m s E (fun _ => 1 / 2) 0 RT P := by
  simp only [structureProb, partitionFunction, probingWeight_half]
  simp [← Finset.sum_mul, mul_div_mul_right]

end Cslib.Bioinformatics.RNA.Probing

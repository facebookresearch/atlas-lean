/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold

/-!
# Multitype birth–death model of resistance to combination therapy

Bozic, Reiter, Allen, Antal, Chatterjee, Shah et al. model a tumour lesion treated with a
combination of `k` drugs by a continuous-time multitype birth–death process. A cell type is the
set of drugs the cell resists (`CellType k`), so for two drugs the source's types
`00, 10, 01, 11` are `∅, {0}, {1}, univ`, drug `i + 1` of the source being `i : Fin k`. A point
mutation of class `A ≠ ∅` confers resistance to exactly the drugs in `A`; there are `n A` such
mutations, and the offspring of a division acquires a given one with probability `u`
(`mutProb`). The offspring of a type-`σ` cell that acquires a class-`A` mutation has type
`σ ∪ A` (`offspringProb`).

The process starts from one type-`∅` cell in the pretreatment phase, where every cell divides at
rate `b` and dies at rate `d`. The treatment phase begins when the lesion first contains `M`
cells; from then on every type other than `univ` divides at rate `b'` and dies at rate `d'`,
while type `univ` keeps the rates `b, d` (`birthRate`, `deathRate`). A state is a count vector
with a phase flag (`State`), the events are deaths and divisions with a mutation class (`Event`,
`rate`, `afterEvent`), and the process is the jump-chain/holding-time chain of these events
(`inputLaw`, `lesion`). The source's `s = 1 - d / b` is `survivalProb b d` and its
`s' = 1 - d' / b'` is `survivalProb b' d'`.

## Main results

* `offspringProb_two_drugs`: for two drugs, the offspring of a type-`00` cell has type `10`,
  `01`, `11` with probabilities `u n₁`, `u n₂`, `u n₁₂`, the offspring of a type-`10` (`01`) cell
  has type `11` with probability `u (n₂ + n₁₂)` (`u (n₁ + n₁₂)`), and type `11` breeds true.
* `survivalProb_mem_Ioo`: `s ∈ (0, 1)` when `0 < d < b`; `survivalProb_neg`: `s' < 0` when
  `0 < b' < d'`.
* `ae_treated_iff`: almost surely, along the jump chain from the initial state, the phase flag
  is set exactly from the first step at which the lesion contains `M` cells.
* `ae_total_afterEvent`: for parameters satisfying `Params.IsValid`, almost surely every step
  of the jump chain from a nonempty lesion adds or removes one cell, and an empty lesion stays
  unchanged.
* `extinctionProb_resistant`, `survivalProb_resistant`: for parameters satisfying
  `Params.IsValid`, the lineage of `m` fully resistant cells in the treatment phase dies out
  with probability `(d / b) ^ m`, and one such cell founds a lineage that never dies out with
  probability `s`.

## References

* I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
  dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
  Materials and methods ("Model") and Results. <https://doi.org/10.7554/eLife.00747>,
  PMCID PMC3691570.
-/

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

open scoped ENNReal

namespace Domains.Biology.CancerGenomics.CombinationTherapyResistance

@[expose] public section

noncomputable section

variable {k : ℕ}

/-- **Cell type under combination therapy.** With `k` drugs, a cell type is the set of drugs the
cell resists: `∅` is fully sensitive and `univ` fully resistant. For two drugs, the source's
types `00, 10, 01, 11` are `∅, {0}, {1}, univ`, drug `i + 1` of the source being `i : Fin k`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
abbrev CellType (k : ℕ) : Type := Finset (Fin k)

/-- **Parameters of the combination-therapy model.** The fields are: the point-mutation
probability `u`; for each set of drugs `A`, the number `n A` of point mutations that confer
resistance to exactly the drugs in `A` (only `A ≠ ∅` is used; for two drugs `n {0} = n₁`,
`n {1} = n₂` and `n univ = n₁₂`); the pretreatment division and death rates `b` and `d`; the
treatment division and death rates `b'` and `d'` of the types other than `univ`; and the number
`M` of cells at which treatment starts. Rates are per cell and per unit time.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
structure Params (k : ℕ) where
  u : ℝ
  n : Finset (Fin k) → ℕ
  b : ℝ
  d : ℝ
  b' : ℝ
  d' : ℝ
  M : ℕ

/-- **Admissible parameters.** `0 < u`, `0 < d < b`, `0 < b' < d'`, `0 < M`, and the mutation
probabilities of a division sum to at most one: `u * ∑_{A ≠ ∅} n A ≤ 1`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model", and Results, text after Equation (1) (`s' < 0`). -/
structure Params.IsValid (p : Params k) : Prop where
  u_pos : 0 < p.u
  d_pos : 0 < p.d
  d_lt_b : p.d < p.b
  treat_pos : 0 < p.b'
  treat_lt : p.b' < p.d'
  M_pos : 0 < p.M
  mut_le_one : p.u * ∑ A ∈ univ.erase ∅, (p.n A : ℝ) ≤ 1

/-- **Mutation-class probability at a division.** The offspring of a division acquires a point
mutation of class `A ≠ ∅` with probability `u * n A`, and none of these mutations (class `∅`)
with probability `1 - u * ∑_{B ≠ ∅} n B`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def mutProb (p : Params k) (A : Finset (Fin k)) : ℝ :=
  if A = ∅ then 1 - p.u * ∑ B ∈ univ.erase ∅, (p.n B : ℝ) else p.u * p.n A

/-- **Offspring type probability.** The probability that the offspring of a type-`σ` cell at a
division has type `τ`: the sum of `mutProb p A` over the classes `A` with `σ ∪ A = τ`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def offspringProb (p : Params k) (σ τ : CellType k) : ℝ :=
  ∑ A ∈ univ.filter (fun A => σ ∪ A = τ), mutProb p A

/-- **Division rate by phase.** In the pretreatment phase (`treated = false`) every type divides
at rate `b`; in the treatment phase (`treated = true`) type `univ` divides at rate `b` and every
other type at rate `b'`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def birthRate (p : Params k) (treated : Bool) (σ : CellType k) : ℝ :=
  if treated = true ∧ σ ≠ univ then p.b' else p.b

/-- **Death rate by phase.** In the pretreatment phase (`treated = false`) every type dies at
rate `d`; in the treatment phase (`treated = true`) type `univ` dies at rate `d` and every other
type at rate `d'`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def deathRate (p : Params k) (treated : Bool) (σ : CellType k) : ℝ :=
  if treated = true ∧ σ ≠ univ then p.d' else p.d

/-- **State of the lesion.** A pair `(x, treated)`: `x σ` is the number of type-`σ` cells and
`treated` says whether the treatment phase has begun.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
abbrev State (k : ℕ) : Type := (CellType k → ℕ) × Bool

/-- **Number of cells in the lesion.** `total z = ∑ σ, z.1 σ`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model" (the lesion size `M` that ends the pretreatment phase). -/
def total (z : State k) : ℕ := ∑ σ, z.1 σ

/-- **Phase update.** `mark M z` keeps the counts of `z` and sets the phase flag when the lesion
contains `M` cells: its flag is `z.2 || decide (total z = M)`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def mark (M : ℕ) (z : State k) : State k := (z.1, z.2 || decide (total z = M))

/-- **Events of the lesion.** An event `(σ, none)` is the death of a type-`σ` cell; an event
`(σ, some A)` is the division of a type-`σ` cell whose offspring acquires a mutation of class `A`
(`A = ∅`: no resistance mutation).

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
abbrev Event (k : ℕ) : Type := CellType k × Option (Finset (Fin k))

/-- **Event rates.** At a state `z`, the death `(σ, none)` has rate
`max 0 (deathRate p z.2 σ) * z.1 σ` and the division `(σ, some A)` has rate
`max 0 (birthRate p z.2 σ * mutProb p A) * z.1 σ`, the factor before `z.1 σ` being clamped
at `0` by `max 0`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def rate (p : Params k) (e : Event k) (z : State k) : ℝ :=
  match e.2 with
  | none => max 0 (deathRate p z.2 e.1) * z.1 e.1
  | some A => max 0 (birthRate p z.2 e.1 * mutProb p A) * z.1 e.1

/-- **State after an event.** The death `(σ, none)` replaces `z.1 σ` by `z.1 σ - 1` (truncated
subtraction); the division `(σ, some A)` adds one cell of type `σ ∪ A`. In both cases `mark`
then sets the phase flag if the new lesion contains `M` cells.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def afterEvent (p : Params k) (e : Event k) (z : State k) : State k :=
  match e.2 with
  | none => mark p.M (Function.update z.1 e.1 (z.1 e.1 - 1), z.2)
  | some A => mark p.M (Function.update z.1 (e.1 ∪ A) (z.1 (e.1 ∪ A) + 1), z.2)

/-- **Initial state.** One type-`∅` cell, with the phase flag set by `mark M`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def initial (M : ℕ) : State k := mark M (Pi.single ∅ 1, false)

/-- **Fully resistant lineage.** The state with `m` cells of type `univ`, no other cells, and the
phase flag set.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results (the lineage of a fully resistant cell under treatment). -/
def resistantStart (m : ℕ) : State k := (Pi.single univ m, true)

/-- **Nonnegativity of the event rates.** Every event rate `rate p e z` is nonnegative.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem rate_nonneg (p : Params k) (e : Event k) (z : State k) : 0 ≤ rate p e z := by
  unfold rate
  split <;> exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

/-- **Law of the steps driving the lesion.** The law of the i.i.d. steps of the
jump-chain/holding-time construction with event rates `rate p` and successors `afterEvent p`:
each step is a random jump map with independent coordinates, the coordinate at `z` distributed
as `EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p) z`, and an independent
exponential clock of rate `1`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def inputLaw (p : Params k) : Measure (ℕ → (State k → State k) × ℝ) :=
  JumpHold.inputMeasure (EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p))

/-- **The lesion at time `t`.** The state at time `t` of the jump-chain/holding-time chain with
holding rate `EventJumpHold.holdRate (rate p)`, started from `initial p.M` and driven by the
steps `ω`; its value at or after the explosion time and at negative times is `initial p.M`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
def lesion (p : Params k) (ω : ℕ → (State k → State k) × ℝ) (t : ℝ) : State k :=
  JumpHold.path (EventJumpHold.holdRate (rate p)) (initial p.M) ω t

/-- **Survival probability parameter.** `survivalProb b d = 1 - d / b`: the source's `s` for the
rates `b, d` and its `s'` for the rates `b', d'`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results (`s = 1 − d/b`, and `s′ = 1 − d′/b′` in the text after Equation (1)). -/
def survivalProb (b d : ℝ) : ℝ := 1 - d / b

/-! ### Mutation and offspring probabilities -/

/-- **Mutation-class probabilities sum to one.** For any parameters, `∑ A, mutProb p A = 1`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem sum_mutProb (p : Params k) : ∑ A, mutProb p A = 1 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin k)))]
  have h : ∑ A ∈ univ.erase (∅ : Finset (Fin k)), mutProb p A =
      p.u * ∑ A ∈ univ.erase (∅ : Finset (Fin k)), (p.n A : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    simp [mutProb, (Finset.mem_erase.1 hA).1]
  rw [h]
  simp [mutProb]

/-- **Nonnegative mutation-class probabilities.** For parameters satisfying `Params.IsValid`,
every `mutProb p A` is nonnegative.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem mutProb_nonneg {p : Params k} (hp : p.IsValid) (A : Finset (Fin k)) :
    0 ≤ mutProb p A := by
  unfold mutProb
  split_ifs
  · linarith [hp.mut_le_one]
  · exact mul_nonneg hp.u_pos.le (Nat.cast_nonneg _)

/-- **Offspring type probabilities sum to one.** For any parameters and any type `σ`,
`∑ τ, offspringProb p σ τ = 1`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem sum_offspringProb (p : Params k) (σ : CellType k) : ∑ τ, offspringProb p σ τ = 1 := by
  unfold offspringProb
  rw [Finset.sum_fiberwise univ (fun A => σ ∪ A) (mutProb p), sum_mutProb]

/-- **Resistance is never lost.** For any parameters, if `σ` is not a subset of `τ`, the
offspring of a type-`σ` cell has type `τ` with probability `0`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem offspringProb_eq_zero_of_not_subset (p : Params k) {σ τ : CellType k}
    (h : ¬ σ ⊆ τ) : offspringProb p σ τ = 0 := by
  unfold offspringProb
  refine Finset.sum_eq_zero fun A hA => ?_
  have hA' := (Finset.mem_filter.1 hA).2
  exact absurd (hA' ▸ Finset.subset_union_left) h

/-- **Fully resistant cells breed true.** For any parameters, the offspring of a type-`univ` cell
has type `univ` with probability `1`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model" ("Type 11 cells produce only type 11"). -/
theorem offspringProb_univ (p : Params k) : offspringProb p univ univ = 1 := by
  simp [offspringProb, sum_mutProb]

private lemma erase_empty_two :
    (univ : Finset (Finset (Fin 2))).erase ∅ = {{0}, {1}, univ} := by decide

private lemma mutProb_empty_two (p : Params 2) :
    mutProb p ∅ = 1 - p.u * (p.n {0} + p.n {1} + p.n univ) := by
  rw [mutProb, ite_eq_left rfl, erase_empty_two, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma mutProb_ne_empty (p : Params k) {A : Finset (Fin k)} (hA : A ≠ ∅) :
    mutProb p A = p.u * p.n A := by
  rw [mutProb, ite_eq_right hA]

/-- **Offspring probabilities for two drugs.** For any parameters with two drugs, writing
`n₁ = n {0}`, `n₂ = n {1}` and `n₁₂ = n univ`: the offspring of a type-`00` cell has type `10`,
`01`, `11` with probabilities `u n₁`, `u n₂`, `u n₁₂` and type `00` with probability
`1 - u (n₁ + n₂ + n₁₂)`; the offspring of a type-`10` cell has type `11` with probability
`u (n₂ + n₁₂)` and type `10` with probability `1 - u (n₂ + n₁₂)`; the offspring of a type-`01`
cell has type `11` with probability `u (n₁ + n₁₂)` and type `01` with probability
`1 - u (n₁ + n₁₂)`; and the offspring of a type-`11` cell has type `11`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem offspringProb_two_drugs (p : Params 2) :
    offspringProb p ∅ {0} = p.u * p.n {0} ∧
    offspringProb p ∅ {1} = p.u * p.n {1} ∧
    offspringProb p ∅ univ = p.u * p.n univ ∧
    offspringProb p ∅ ∅ = 1 - p.u * (p.n {0} + p.n {1} + p.n univ) ∧
    offspringProb p {0} univ = p.u * (p.n {1} + p.n univ) ∧
    offspringProb p {0} {0} = 1 - p.u * (p.n {1} + p.n univ) ∧
    offspringProb p {1} univ = p.u * (p.n {0} + p.n univ) ∧
    offspringProb p {1} {1} = 1 - p.u * (p.n {0} + p.n univ) ∧
    offspringProb p univ univ = 1 := by
  have h0 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have h1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hu : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, offspringProb_univ p⟩
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => ∅ ∪ A = {0}) = {{0}} by
      decide, Finset.sum_singleton, mutProb_ne_empty p h0]
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => ∅ ∪ A = {1}) = {{1}} by
      decide, Finset.sum_singleton, mutProb_ne_empty p h1]
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => ∅ ∪ A = univ) = {univ} by
      decide, Finset.sum_singleton, mutProb_ne_empty p hu]
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => ∅ ∪ A = ∅) = {∅} by
      decide, Finset.sum_singleton, mutProb_empty_two]
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => {0} ∪ A = univ) =
      {{1}, univ} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      mutProb_ne_empty p h1, mutProb_ne_empty p hu]
    ring
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => {0} ∪ A = {0}) =
      {∅, {0}} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      mutProb_empty_two, mutProb_ne_empty p h0]
    ring
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => {1} ∪ A = univ) =
      {{0}, univ} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      mutProb_ne_empty p h0, mutProb_ne_empty p hu]
    ring
  · rw [offspringProb, show univ.filter (fun A : Finset (Fin 2) => {1} ∪ A = {1}) =
      {∅, {1}} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      mutProb_empty_two, mutProb_ne_empty p h1]
    ring

/-! ### Rates and the parameters `s`, `s'` -/

/-- **Death rates for admissible parameters.** For parameters satisfying `Params.IsValid`, the
death of a type-`σ` cell at `z` has rate `deathRate p z.2 σ * z.1 σ`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem rate_death {p : Params k} (hp : p.IsValid) (σ : CellType k) (z : State k) :
    rate p (σ, none) z = deathRate p z.2 σ * z.1 σ := by
  have h : 0 ≤ deathRate p z.2 σ := by
    unfold deathRate
    split_ifs
    · linarith [hp.treat_pos, hp.treat_lt]
    · exact hp.d_pos.le
  simp only [rate, max_eq_right h]

/-- **Division rates for admissible parameters.** For parameters satisfying `Params.IsValid`,
the division of a type-`σ` cell at `z` whose offspring acquires a class-`A` mutation has rate
`birthRate p z.2 σ * mutProb p A * z.1 σ`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model". -/
theorem rate_division {p : Params k} (hp : p.IsValid) (σ : CellType k) (A : Finset (Fin k))
    (z : State k) : rate p (σ, some A) z = birthRate p z.2 σ * mutProb p A * z.1 σ := by
  have h : 0 ≤ birthRate p z.2 σ := by
    unfold birthRate
    split_ifs
    · exact hp.treat_pos.le
    · linarith [hp.d_pos, hp.d_lt_b]
  simp only [rate, max_eq_right (mul_nonneg h (mutProb_nonneg hp A))]

/-- **Survival parameter `s` lies in `(0, 1)`.** If `0 < d` and `d < b`, then
`0 < survivalProb b d < 1`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results (`s = 1 − d/b`). -/
theorem survivalProb_mem_Ioo {b d : ℝ} (hd : 0 < d) (hdb : d < b) :
    survivalProb b d ∈ Set.Ioo 0 1 := by
  have hb : 0 < b := hd.trans hdb
  refine ⟨?_, ?_⟩
  · rw [survivalProb, sub_pos, div_lt_one hb]
    exact hdb
  · rw [survivalProb, sub_lt_self_iff]
    exact div_pos hd hb

/-- **Treatment parameter `s'` is negative.** If `0 < b'` and `b' < d'`, then
`survivalProb b' d' < 0`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results, text after Equation (1) (`s′ = 1 − d′/b′`, "note that s’<0"). -/
theorem survivalProb_neg {b' d' : ℝ} (hb : 0 < b') (hbd : b' < d') : survivalProb b' d' < 0 := by
  rw [survivalProb, sub_neg, one_lt_div hb]
  exact hbd

/-! ### Generic facts about the jump chain of a countable-state jump–hold chain -/

section JumpChain

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private lemma measurable_jumpChain (x : S) (n : ℕ) :
    Measurable fun ω : ℕ → (S → S) × ℝ => ctmcJumpChain x ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have he : Measurable fun q : S × (S → S) => q.2 q.1 :=
      measurable_from_prod_countable_right fun y => measurable_pi_apply y
    exact he.comp (ih.prodMk (measurable_pi_apply n).fst)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma stepMeasure_map_eval (P : S → PMF S) (x : S) :
    (JumpHold.stepMeasure P).map (fun s => s.1 x) = (P x).toMeasure := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hc : (fun s : (S → S) × ℝ => s.1 x) = (fun g : S → S => g x) ∘ Prod.fst := rfl
  rw [hc, ← Measure.map_map (measurable_pi_apply x) measurable_fst, JumpHold.stepMeasure,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

omit [Countable S] [MeasurableSingletonClass S] in
private lemma inputMeasure_map_step (P : S → PMF S) (n : ℕ) :
    (JumpHold.inputMeasure P).map (fun ω => ω n) = JumpHold.stepMeasure P :=
  Measure.infinitePi_map_eval _ n

omit [Countable S] [MeasurableSingletonClass S] in
private lemma inputMeasure_map_first' (P : S → PMF S) :
    (JumpHold.inputMeasure P).map (fun ω => (ω 0, ctmcShift 1 ω)) =
      (JumpHold.stepMeasure P).prod (JumpHold.inputMeasure P) :=
  ctmc_map_first_infinitePi (JumpHold.stepMeasure P)

private lemma ae_mem_support (P : S → PMF S) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, ∀ n y, (ω n).1 y ∈ (P y).support := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro y
  have h2 : ∀ᵐ z ∂(P y).toMeasure, z ∈ (P y).support := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet]
    exact Set.disjoint_left.2 fun a ha hb => hb ha
  rw [← stepMeasure_map_eval P y] at h2
  have h3 := ae_of_ae_map ((measurable_pi_apply y).comp measurable_fst).aemeasurable h2
  rw [← inputMeasure_map_step P n] at h3
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h3

private lemma tsum_pmf_eq_lintegral (q : PMF S) (g : S → ℝ≥0∞) :
    ∑' y, q y * g y = ∫⁻ y, g y ∂q.toMeasure := by
  rw [lintegral_countable']
  refine tsum_congr fun y => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), mul_comm]

private lemma measure_firstStep (P : S → PMF S) (x : S) (F : S → Set (ℕ → (S → S) × ℝ))
    (hF : ∀ y, MeasurableSet (F y)) :
    JumpHold.inputMeasure P {ω | ctmcShift 1 ω ∈ F ((ω 0).1 x)} =
      ∑' y, P x y * JumpHold.inputMeasure P (F y) := by
  set T : Set (((S → S) × ℝ) × (ℕ → (S → S) × ℝ)) := {q | q.2 ∈ F (q.1.1 x)} with hT
  have hTm : MeasurableSet T := by
    have : T = ⋃ y, ((fun q : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => q.1.1 x) ⁻¹' {y}) ∩
        (Prod.snd ⁻¹' F y) := by
      ext q
      simp [hT]
    rw [this]
    exact MeasurableSet.iUnion fun y =>
      (((measurable_pi_apply x).comp measurable_fst.fst) (measurableSet_singleton y)).inter
        (measurable_snd (hF y))
  have hg : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
  have hx : Measurable fun s : (S → S) × ℝ => s.1 x :=
    (measurable_pi_apply x).comp measurable_fst
  have hpre : {ω : ℕ → (S → S) × ℝ | ctmcShift 1 ω ∈ F ((ω 0).1 x)} =
      (fun ω => (ω 0, ctmcShift 1 ω)) ⁻¹' T := rfl
  rw [hpre, ← Measure.map_apply hg hTm, inputMeasure_map_first', Measure.prod_apply hTm,
    tsum_pmf_eq_lintegral (P x) (fun y => JumpHold.inputMeasure P (F y)),
    ← stepMeasure_map_eval P x,
    lintegral_map (measurable_of_countable _) hx]
  rfl

private lemma measurableSet_hit (A : Set S) (x : S) (n : ℕ) :
    MeasurableSet {ω : ℕ → (S → S) × ℝ | ∃ j ≤ n, ctmcJumpChain x ω j ∈ A} := by
  have : {ω : ℕ → (S → S) × ℝ | ∃ j ≤ n, ctmcJumpChain x ω j ∈ A} =
      ⋃ j, ⋃ (_ : j ≤ n), (fun ω => ctmcJumpChain x ω j) ⁻¹' A := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurable_jumpChain x j (Set.to_countable A).measurableSet

private lemma measurableSet_hitEver (A : Set S) (x : S) :
    MeasurableSet {ω : ℕ → (S → S) × ℝ | ∃ j, ctmcJumpChain x ω j ∈ A} := by
  have : {ω : ℕ → (S → S) × ℝ | ∃ j, ctmcJumpChain x ω j ∈ A} =
      ⋃ j, (fun ω => ctmcJumpChain x ω j) ⁻¹' A := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun j => measurable_jumpChain x j (Set.to_countable A).measurableSet

private lemma measure_hit_succ (P : S → PMF S) (A : Set S) (x : S) (hx : x ∉ A) (n : ℕ) :
    JumpHold.inputMeasure P {ω | ∃ j ≤ n + 1, ctmcJumpChain x ω j ∈ A} =
      ∑' y, P x y * JumpHold.inputMeasure P {ω | ∃ j ≤ n, ctmcJumpChain y ω j ∈ A} := by
  rw [← measure_firstStep P x (fun y => {ω | ∃ j ≤ n, ctmcJumpChain y ω j ∈ A})
    (fun y => measurableSet_hit A y n)]
  congr 1
  ext ω
  constructor
  · rintro ⟨j, hj, hjA⟩
    rcases j with _ | j
    · exact absurd hjA hx
    · exact ⟨j, by omega, by rwa [JumpHold.ctmcJumpChain_succ_eq] at hjA⟩
  · rintro ⟨j, hj, hjA⟩
    exact ⟨j + 1, by omega, by rwa [JumpHold.ctmcJumpChain_succ_eq]⟩

private lemma measure_hitEver_succ (P : S → PMF S) (A : Set S) (x : S) (hx : x ∉ A) :
    JumpHold.inputMeasure P {ω | ∃ j, ctmcJumpChain x ω j ∈ A} =
      ∑' y, P x y * JumpHold.inputMeasure P {ω | ∃ j, ctmcJumpChain y ω j ∈ A} := by
  rw [← measure_firstStep P x (fun y => {ω | ∃ j, ctmcJumpChain y ω j ∈ A})
    (fun y => measurableSet_hitEver A y)]
  congr 1
  ext ω
  constructor
  · rintro ⟨j, hjA⟩
    rcases j with _ | j
    · exact absurd hjA hx
    · exact ⟨j, by rwa [JumpHold.ctmcJumpChain_succ_eq] at hjA⟩
  · rintro ⟨j, hjA⟩
    exact ⟨j + 1, by rwa [JumpHold.ctmcJumpChain_succ_eq]⟩

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measure_hitEver_eq_iSup (P : S → PMF S) (A : Set S) (x : S) :
    JumpHold.inputMeasure P {ω | ∃ j, ctmcJumpChain x ω j ∈ A} =
      ⨆ n, JumpHold.inputMeasure P {ω | ∃ j ≤ n, ctmcJumpChain x ω j ∈ A} := by
  rw [← Monotone.measure_iUnion]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, h⟩ => ⟨j, j, le_rfl, h⟩, fun ⟨_, j, _, h⟩ => ⟨j, h⟩⟩
  · intro m n hmn ω ⟨j, hj, h⟩
    exact ⟨j, hj.trans hmn, h⟩

end JumpChain

private lemma tsum_map_mul {α S : Type*} (q : PMF α) (f : α → S) (G : S → ℝ≥0∞) :
    ∑' y, (q.map f) y * G y = ∑' a, q a * G (f a) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a) fun y hy => by simp [hy]]
  simp

private lemma mem_support_jumpPMF {E S : Type*} [Fintype E] (r : E → S → ℝ) (g : E → S → S)
    (h_nn : ∀ e x, 0 ≤ r e x) (x y : S)
    (hy : y ∈ (EventJumpHold.jumpPMF r g h_nn x).support) :
    (EventJumpHold.totalRate r x = 0 ∧ y = x) ∨ ∃ e, 0 < r e x ∧ y = g e x := by
  unfold EventJumpHold.jumpPMF at hy
  split_ifs at hy with h
  · exact Or.inl ⟨h, by simpa using hy⟩
  · right
    rw [PMF.support_map] at hy
    obtain ⟨e, he, rfl⟩ := hy
    refine ⟨e, ?_, rfl⟩
    rw [PMF.mem_support_iff, EventJumpHold.eventPMF, PMF.ofFintype_apply, ne_eq,
      ENNReal.ofReal_eq_zero, not_le] at he
    have hT : 0 < EventJumpHold.totalRate r x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun e _ => h_nn e x) (Ne.symm h)
    exact (div_pos_iff_of_pos_right hT).1 he

/-! ### Phase flag and size changes along the jump chain -/

private lemma total_mark (M : ℕ) (z : State k) : total (mark M z) = total z := rfl

private lemma afterEvent_snd (p : Params k) (e : Event k) (z : State k) :
    (afterEvent p e z).2 = (z.2 || decide (total (afterEvent p e z) = p.M)) := by
  rcases e with ⟨σ, _ | A⟩ <;> rfl

private lemma total_update (x : CellType k → ℕ) (σ : CellType k) (v : ℕ) (f : Bool) :
    total ((Function.update x σ v, f) : State k) + x σ = v + total ((x, f) : State k) := by
  change (∑ τ, Function.update x σ v τ) + x σ = v + ∑ τ, x τ
  rw [Finset.sum_update_of_mem (mem_univ σ), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add univ x (mem_univ σ)]
  ring

private lemma exists_le_succ_iff (P : ℕ → Prop) (n : ℕ) :
    (∃ j ≤ n + 1, P j) ↔ (∃ j ≤ n, P j) ∨ P (n + 1) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact Or.inl ⟨j, by omega, h⟩
    · exact Or.inr (by rwa [show j = n + 1 by omega] at h)
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨n + 1, le_rfl, h⟩

/-- **The phase flag records the first visit to `M` cells.** For any parameters, almost surely
(under `inputLaw p`), at every step `n` of the jump chain started from `initial p.M` the phase
flag is set if and only if the lesion contains exactly `M` cells at some step `j ≤ n`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model" ("The pretreatment phase ends, and the treatment phase begins,
when there are a total of M cells"). -/
theorem ae_treated_iff (p : Params k) :
    ∀ᵐ ω ∂inputLaw p, ∀ n, (ctmcJumpChain (initial p.M) ω n).2 = true ↔
      ∃ j ≤ n, total (ctmcJumpChain (initial p.M) ω j) = p.M := by
  filter_upwards [ae_mem_support (EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p))]
    with ω hω
  intro n
  induction n with
  | zero =>
    have h1 : ∀ f : Bool, total ((Pi.single ∅ 1, f) : State k) = 1 := fun f => by
      simp [total, Finset.sum_pi_single']
    simp [ctmcJumpChain, initial, mark, h1]
  | succ n ih =>
    set Y := ctmcJumpChain (initial p.M) ω with hY
    have hsucc : Y (n + 1) = (ω n).1 (Y n) := rfl
    rw [exists_le_succ_iff, ← ih]
    rcases mem_support_jumpPMF _ _ _ _ _ (hω n (Y n)) with ⟨_, heq⟩ | ⟨e, _, heq⟩
    · rw [hsucc, heq]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact (ih.2 ⟨n, le_rfl, h⟩)
    · rw [hsucc, heq, afterEvent_snd]
      simp

private lemma totalRate_ne_zero (p : Params k) (hp : p.IsValid) (z : State k)
    (hz : total z ≠ 0) : EventJumpHold.totalRate (rate p) z ≠ 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, z.1 σ ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Finset.sum_eq_zero fun σ _ => h σ)
  have hd : 0 < deathRate p z.2 σ := by
    unfold deathRate
    split_ifs
    · linarith [hp.treat_pos, hp.treat_lt]
    · exact hp.d_pos
  have hpos : 0 < rate p (σ, none) z := by
    rw [rate_death hp]
    exact mul_pos hd (by exact_mod_cast Nat.pos_of_ne_zero hσ)
  have hle : rate p (σ, none) z ≤ EventJumpHold.totalRate (rate p) z :=
    Finset.single_le_sum (fun e _ => rate_nonneg p e z) (mem_univ _)
  exact (hpos.trans_le hle).ne'

private lemma rate_eq_zero_of_total (p : Params k) (e : Event k) (z : State k)
    (hz : total z = 0) : rate p e z = 0 := by
  have h0 : z.1 e.1 = 0 := (Finset.sum_eq_zero_iff.1 hz) e.1 (mem_univ _)
  unfold rate
  split <;> simp [h0]

/-- **One cell at a time.** For parameters satisfying `Params.IsValid`, almost surely (under
`inputLaw p`), for every starting state `z` and every step `n` of the jump chain started from
`z`: if the lesion is empty at step `n`, the state at step `n + 1` is the same; otherwise the
number of cells at step `n + 1` is one more or one less than at step `n`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Materials and methods, "Model" (division and death events of single cells). -/
theorem ae_total_afterEvent {p : Params k} (hp : p.IsValid) :
    ∀ᵐ ω ∂inputLaw p, ∀ (z : State k) (n : ℕ),
      (total (ctmcJumpChain z ω n) = 0 → ctmcJumpChain z ω (n + 1) = ctmcJumpChain z ω n) ∧
      (total (ctmcJumpChain z ω n) ≠ 0 →
        total (ctmcJumpChain z ω (n + 1)) = total (ctmcJumpChain z ω n) + 1 ∨
        total (ctmcJumpChain z ω (n + 1)) + 1 = total (ctmcJumpChain z ω n)) := by
  filter_upwards [ae_mem_support (EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p))]
    with ω hω
  intro z n
  set w := ctmcJumpChain z ω n with hw
  have hsucc : ctmcJumpChain z ω (n + 1) = (ω n).1 w := rfl
  rw [hsucc]
  rcases mem_support_jumpPMF _ _ _ _ _ (hω n w) with ⟨hT, heq⟩ | ⟨e, he, heq⟩
  · refine ⟨fun _ => heq, fun hz => absurd hT (totalRate_ne_zero p hp w hz)⟩
  · have hz : total w ≠ 0 := fun hz => (rate_eq_zero_of_total p e w hz ▸ he).false
    refine ⟨fun h => absurd h hz, fun _ => ?_⟩
    rw [heq]
    rcases e with ⟨σ, _ | A⟩
    · right
      have hσ : w.1 σ ≠ 0 := by
        intro h0
        simp [rate, h0] at he
      have := total_update w.1 σ (w.1 σ - 1) w.2
      have hw' : total ((w.1, w.2) : State k) = total w := rfl
      change total (Function.update w.1 σ (w.1 σ - 1), w.2) + 1 = total w
      omega
    · left
      have := total_update w.1 (σ ∪ A) (w.1 (σ ∪ A) + 1) w.2
      have hw' : total ((w.1, w.2) : State k) = total w := rfl
      change total (Function.update w.1 (σ ∪ A) (w.1 (σ ∪ A) + 1), w.2) = total w + 1
      omega

/-! ### Survival of a fully resistant lineage -/

private lemma total_resistantStart (m : ℕ) : total (resistantStart m : State k) = m := by
  simp [total, resistantStart, Finset.sum_pi_single']

private lemma rate_resistant_of_ne (p : Params k) (m : ℕ) {σ : CellType k} (hσ : σ ≠ univ)
    (o : Option (Finset (Fin k))) : rate p (σ, o) (resistantStart m) = 0 := by
  have h0 : (resistantStart m : State k).1 σ = 0 := by simp [resistantStart, hσ]
  cases o <;> simp [rate, h0]

private lemma rate_resistant_none (p : Params k) (hp : p.IsValid) (m : ℕ) :
    rate p (univ, none) (resistantStart m) = p.d * m := by
  rw [rate_death hp]
  simp [resistantStart, deathRate]

private lemma rate_resistant_some (p : Params k) (hp : p.IsValid) (m : ℕ) (A : Finset (Fin k)) :
    rate p (univ, some A) (resistantStart m) = p.b * mutProb p A * m := by
  rw [rate_division hp]
  simp [resistantStart, birthRate]

private lemma afterEvent_resistant_none (p : Params k) (m : ℕ) :
    afterEvent p (univ, none) (resistantStart m) = resistantStart (m - 1) := by
  refine Prod.ext (funext fun τ => ?_) ?_
  · by_cases h : τ = univ
    · subst h
      simp [afterEvent, mark, resistantStart]
    · simp [afterEvent, mark, resistantStart, h]
  · simp [afterEvent, mark, resistantStart]

private lemma afterEvent_resistant_some (p : Params k) (m : ℕ) (A : Finset (Fin k)) :
    afterEvent p (univ, some A) (resistantStart m) = resistantStart (m + 1) := by
  refine Prod.ext (funext fun τ => ?_) ?_
  · by_cases h : τ = univ
    · subst h
      simp [afterEvent, mark, resistantStart]
    · simp [afterEvent, mark, resistantStart, h]
  · simp [afterEvent, mark, resistantStart]

private lemma totalRate_resistant (p : Params k) (hp : p.IsValid) (m : ℕ) :
    EventJumpHold.totalRate (rate p) (resistantStart m) = (p.b + p.d) * m := by
  unfold EventJumpHold.totalRate
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (univ : CellType k)]
  · rw [Fintype.sum_option, rate_resistant_none p hp,
      Finset.sum_congr rfl fun A _ => rate_resistant_some p hp m A, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_mutProb]
    ring
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun o _ => rate_resistant_of_ne p m hσ o
  · intro h
    exact absurd (mem_univ _) h

private lemma tsum_jump_resistant (p : Params k) (hp : p.IsValid) {m : ℕ} (hm : 0 < m)
    (G : State k → ℝ≥0∞) :
    ∑' y, EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p) (resistantStart m) y *
        G y =
      ENNReal.ofReal (p.d / (p.b + p.d)) * G (resistantStart (m - 1)) +
        ENNReal.ofReal (p.b / (p.b + p.d)) * G (resistantStart (m + 1)) := by
  have hb : 0 < p.b := hp.d_pos.trans hp.d_lt_b
  have hbd : p.b + p.d ≠ 0 := by linarith [hp.d_pos]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hT : EventJumpHold.totalRate (rate p) (resistantStart m) ≠ 0 := by
    rw [totalRate_resistant p hp]
    exact mul_ne_zero hbd hm'
  unfold EventJumpHold.jumpPMF
  rw [dite_eq_right hT, tsum_map_mul, tsum_fintype]
  simp only [EventJumpHold.eventPMF, PMF.ofFintype_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (univ : CellType k)]
  · rw [Fintype.sum_option, rate_resistant_none p hp, afterEvent_resistant_none,
      totalRate_resistant p hp, mul_div_mul_right _ _ hm']
    simp_rw [rate_resistant_some p hp, afterEvent_resistant_some]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun A _ => div_nonneg
      (mul_nonneg (mul_nonneg hb.le (mutProb_nonneg hp A)) (Nat.cast_nonneg _))
      (mul_nonneg (by linarith [hp.d_pos]) (Nat.cast_nonneg _))]
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, sum_mutProb, mul_one,
      mul_div_mul_right _ _ hm']
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun o _ => by rw [rate_resistant_of_ne p m hσ o]; simp
  · intro h
    exact absurd (mem_univ _) h

/-- **Extinction probability of a fully resistant lineage.** For parameters satisfying
`Params.IsValid` and every `m`, the jump chain started from `m` fully resistant cells in the
treatment phase (`resistantStart m`) reaches the empty lesion with probability `(d / b) ^ m`
under `inputLaw p`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results (`s = 1 − d/b` "is the survival probability of the branching process initiated with a
single cell"; fully resistant cells keep the rates `b, d`, Materials and methods, "Model"). -/
theorem extinctionProb_resistant {p : Params k} (hp : p.IsValid) (m : ℕ) :
    inputLaw p {ω | ∃ n, total (ctmcJumpChain (resistantStart m) ω n) = 0} =
      ENNReal.ofReal ((p.d / p.b) ^ m) := by
  set P := EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p) with hP
  set A0 : Set (State k) := {z | total z = 0} with hA0
  have hb : 0 < p.b := hp.d_pos.trans hp.d_lt_b
  have hbd : 0 < p.b + p.d := by linarith [hp.d_pos]
  set r := p.d / p.b with hr
  have hr0 : 0 ≤ r := div_nonneg hp.d_pos.le hb.le
  have hr1 : r < 1 := (div_lt_one hb).2 hp.d_lt_b
  set q := p.d / (p.b + p.d) with hq
  set pp := p.b / (p.b + p.d) with hpp
  have hq0 : 0 ≤ q := div_nonneg hp.d_pos.le hbd.le
  have hpp0 : 0 < pp := div_pos hb hbd
  have hqp : q + pp = 1 := by rw [hq, hpp, ← add_div, add_comm, div_self hbd.ne']
  have hb0 : p.b ≠ 0 := hb.ne'
  have hbd0 : p.b + p.d ≠ 0 := hbd.ne'
  have hqr : q = r * pp := by
    rw [hq, hpp, hr, div_mul_div_comm, mul_comm p.d p.b, mul_div_mul_left _ _ hb0]
  have hpp1 : pp * (1 + r) = 1 := by
    rw [hpp, hr, one_add_div hb0, div_mul_div_comm, mul_comm p.b,
      div_self (mul_ne_zero hbd0 hb0)]
  have hkey : q + pp * r ^ 2 = r := by
    rw [hqr]
    linear_combination r * hpp1
  have hrec : ∀ i : ℕ, q * r ^ i + pp * r ^ (i + 2) = r ^ (i + 1) := by
    intro i
    calc q * r ^ i + pp * r ^ (i + 2) = r ^ i * (q + pp * r ^ 2) := by ring
      _ = r ^ (i + 1) := by rw [hkey, pow_succ]
  -- bounded hitting probabilities
  let h : ℕ → ℕ → ℝ≥0∞ := fun n i =>
    JumpHold.inputMeasure P {ω | ∃ j ≤ n, ctmcJumpChain (resistantStart i) ω j ∈ A0}
  have hmem : ∀ i, resistantStart i ∈ A0 ↔ i = 0 := fun i => by
    simp [hA0, total_resistantStart]
  have hnot : ∀ i, resistantStart (i + 1) ∉ A0 := fun i hx => Nat.succ_ne_zero i ((hmem _).1 hx)
  have h_zero : ∀ n, h n 0 = 1 := by
    intro n
    have : {ω | ∃ j ≤ n, ctmcJumpChain (resistantStart 0) ω j ∈ A0} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ⟨0, Nat.zero_le _, (hmem 0).2 rfl⟩
    simp only [h, this, measure_univ]
  have h_step : ∀ n i, h (n + 1) (i + 1) =
      ENNReal.ofReal q * h n i + ENNReal.ofReal pp * h n (i + 2) := by
    intro n i
    simp only [h]
    rw [measure_hit_succ P A0 _ (hnot i) n,
      tsum_jump_resistant p hp (Nat.succ_pos i)]
    rfl
  have h_le : ∀ n i, h n i ≤ ENNReal.ofReal (r ^ i) := by
    intro n
    induction n with
    | zero =>
      intro i
      rcases i with _ | i
      · simp [h_zero]
      · have : {ω | ∃ j ≤ 0, ctmcJumpChain (resistantStart (i + 1)) ω j ∈ A0} = ∅ := by
          ext ω
          refine ⟨fun ⟨j, hj, hjA⟩ => ?_, fun hω => by simp at hω⟩
          rw [Nat.le_zero.1 hj] at hjA
          exact absurd hjA (hnot i)
        change JumpHold.inputMeasure P _ ≤ _
        rw [this, measure_empty]
        exact zero_le
    | succ n ih =>
      intro i
      rcases i with _ | i
      · simp [h_zero]
      · rw [h_step]
        calc ENNReal.ofReal q * h n i + ENNReal.ofReal pp * h n (i + 2)
            ≤ ENNReal.ofReal q * ENNReal.ofReal (r ^ i) +
                ENNReal.ofReal pp * ENNReal.ofReal (r ^ (i + 2)) := by
              gcongr
              · exact ih i
              · exact ih (i + 2)
          _ = ENNReal.ofReal (r ^ (i + 1)) := by
              rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul hpp0.le,
                ← ENNReal.ofReal_add (by positivity) (by positivity), hrec]
  -- the full hitting probabilities
  let H : ℕ → ℝ≥0∞ := fun i =>
    JumpHold.inputMeasure P {ω | ∃ j, ctmcJumpChain (resistantStart i) ω j ∈ A0}
  have H_le : ∀ i, H i ≤ ENNReal.ofReal (r ^ i) := by
    intro i
    simp only [H]
    rw [measure_hitEver_eq_iSup]
    exact iSup_le fun n => h_le n i
  have H_zero : H 0 = 1 := by
    have : {ω | ∃ j, ctmcJumpChain (resistantStart 0) ω j ∈ A0} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ⟨0, (hmem 0).2 rfl⟩
    simp only [H, this, measure_univ]
  have H_step : ∀ i, H (i + 1) = ENNReal.ofReal q * H i + ENNReal.ofReal pp * H (i + 2) := by
    intro i
    simp only [H]
    rw [measure_hitEver_succ P A0 _ (hnot i),
      tsum_jump_resistant p hp (Nat.succ_pos i)]
    rfl
  have H_ne_top : ∀ i, H i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H_le i)
  -- real recurrence
  set a : ℕ → ℝ := fun i => (H i).toReal with ha
  have a_zero : a 0 = 1 := by simp [ha, H_zero]
  have a_nonneg : ∀ i, 0 ≤ a i := fun i => ENNReal.toReal_nonneg
  have a_le : ∀ i, a i ≤ r ^ i := fun i =>
    (ENNReal.toReal_le_toReal (H_ne_top i) ENNReal.ofReal_ne_top).2 (H_le i) |>.trans
      (ENNReal.toReal_ofReal (pow_nonneg hr0 i)).le
  have a_step : ∀ i, a (i + 1) = q * a i + pp * a (i + 2) := by
    intro i
    simp only [ha]
    rw [H_step, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H_ne_top _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (H_ne_top _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hpp0.le]
  set D0 := a 0 - a 1 with hD0
  have hD : ∀ i, a i - a (i + 1) = r ^ i * D0 := by
    intro i
    induction i with
    | zero => simp [hD0]
    | succ i ih =>
      have h1 := a_step i
      have h3 : pp * (a (i + 1) - a (i + 2)) = q * (a i - a (i + 1)) := by
        linear_combination h1 + a (i + 1) * hqp
      have h2 : pp * (a (i + 1) - a (i + 2)) = pp * (r ^ (i + 1) * D0) := by
        rw [h3, ih, hqr]
        ring
      exact mul_left_cancel₀ hpp0.ne' h2
  set c := D0 / (1 - r) with hc
  have h1r : 0 < 1 - r := by linarith
  have hcD : c * (1 - r) = D0 := by
    rw [hc]
    exact div_mul_cancel₀ D0 h1r.ne'
  have ha_form : ∀ i, a i = 1 - c * (1 - r ^ i) := by
    intro i
    induction i with
    | zero => simp [a_zero]
    | succ i ih =>
      have := hD i
      rw [pow_succ]
      linear_combination ih - this + r ^ i * hcD
  have hc1 : 1 ≤ c := by
    have h1 := a_le 1
    rw [ha_form 1, pow_one] at h1
    exact le_of_mul_le_mul_right (by linarith) h1r
  have hc2 : c ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < (c - 1) / c by
      apply div_pos <;> linarith) hr1
    have h0 := a_nonneg i
    rw [ha_form i] at h0
    have hcpos : 0 < c := by linarith
    rw [lt_div_iff₀ hcpos] at hi
    linarith
  have hcc : c = 1 := le_antisymm hc2 hc1
  have : H m = ENNReal.ofReal (r ^ m) := by
    rw [← ENNReal.ofReal_toReal (H_ne_top m)]
    congr 1
    change a m = r ^ m
    rw [ha_form m, hcc]
    ring
  unfold inputLaw
  simpa [H, hA0] using this

/-- **A fully resistant cell founds a surviving lineage with probability `s`.** For parameters
satisfying `Params.IsValid`, the jump chain started from one fully resistant cell in the treatment
phase (`resistantStart 1`) never reaches the empty lesion with probability
`survivalProb b d = 1 - d / b` under `inputLaw p`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results (`s = 1 − d/b` "is the survival probability of the branching process initiated with a
single cell"). -/
theorem survivalProb_resistant {p : Params k} (hp : p.IsValid) :
    inputLaw p {ω | ∀ n, total (ctmcJumpChain (resistantStart 1) ω n) ≠ 0} =
      ENNReal.ofReal (survivalProb p.b p.d) := by
  have hb : 0 < p.b := hp.d_pos.trans hp.d_lt_b
  have hmeas : MeasurableSet {ω : ℕ → (State k → State k) × ℝ |
      ∃ n, total (ctmcJumpChain (resistantStart 1) ω n) = 0} :=
    measurableSet_hitEver {z : State k | total z = 0} _
  have hcompl : {ω : ℕ → (State k → State k) × ℝ |
      ∀ n, total (ctmcJumpChain (resistantStart 1) ω n) ≠ 0} =
      {ω | ∃ n, total (ctmcJumpChain (resistantStart 1) ω n) = 0}ᶜ := by
    ext ω
    simp
  have : IsProbabilityMeasure (inputLaw p) := by
    unfold inputLaw
    infer_instance
  rw [hcompl, prob_compl_eq_one_sub hmeas, extinctionProb_resistant hp 1, pow_one,
    survivalProb, ENNReal.ofReal_sub _ (div_nonneg hp.d_pos.le hb.le), ENNReal.ofReal_one]

end

end

end Domains.Biology.CancerGenomics.CombinationTherapyResistance

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Paintbox partitions of a finite set

Kingman's paintbox (Kingman 1978) partitions a set by painting its elements independently with
random colours and grouping the elements of each colour. Here the set is a finite type `α`, the
palette is finite, and the paintbox acts on partitions of `α` (`Finpartition`s of
`Finset.univ`): it paints the blocks of a partition and merges the blocks of each colour.

* `mergeByColour P c`: for a partition `P` and a colouring `c` of its blocks, two points lie in
  the same block of `mergeByColour P c` when their blocks of `P` have the same colour
  (`mem_part_mergeByColour`). It is coarser than `P` (`le_mergeByColour`) and equals `P` when
  `c` is injective (`mergeByColour_of_injective`).
* `paintMatrix p`: the paintbox with colour probabilities `p : Fin K → ℝ`, as a matrix on the
  partitions of `α`. Its row sums are `(∑ j, p j) ^ #P.parts` (`sum_paintMatrix`), it vanishes
  off the coarsenings of the row (`paintMatrix_eq_zero_of_not_le`), and it is row-stochastic for
  probabilities `p` (`paintMatrix_mem_rowStochastic`).
* `weightPaintMatrix w`: the paintbox with colour weights `w : Fin K → ℝ`, painted with the
  probabilities `w j / ∑ j', w j'`, and the identity matrix when the weights sum to `0`. For
  nonnegative weights it is row-stochastic (`weightPaintMatrix_mem_rowStochastic`).
* `poissonPaintMatrix A ν`: the paintbox with a Poisson number of colours, of mean `A`, whose
  weights are independent with law `ν`. For a probability measure `ν` carried by `[0, ∞)` it is
  row-stochastic (`poissonPaintMatrix_mem_rowStochastic`).

Painting with one paintbox and then with another is two Markov steps in turn, so its transition
matrix is the product of the two matrices (the composition of transition matrices, not a theorem of
this file).

## References

* J. F. C. Kingman, "The representation of partition structures", J. London Math. Soc. (2) 18
  (1978), 374–380.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Math. 1875, Springer (2006),
  Chapter 2.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.Paintbox

/-- Equality of the values of `f` is decidable when equality in `β` is: the relation of the
kernel setoid `Setoid.ker f` is `f a = f b`. -/
scoped instance decidableRelKer {α β : Type*} [DecidableEq β] (f : α → β) :
    DecidableRel (Setoid.ker f).r :=
  fun a b => inferInstanceAs (Decidable (f a = f b))

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Merging blocks by colour -/

/-- The colour of the point `a` when the blocks of the partition `P` of `α` are coloured by `c`:
the colour of the block `P.part a` of `P` that contains `a`. -/
def blockColour (P : Finpartition (univ : Finset α)) {κ : Type*} (c : P.parts → κ) (a : α) : κ :=
  c ⟨P.part a, P.part_mem.2 (mem_univ a)⟩

/-- **Merging blocks by colour.** For a partition `P` of `α` and a colouring `c` of the blocks of
`P`, the partition of `α` into the classes of the relation "`a` and `b` lie in blocks of `P` of
the same colour" (`Finpartition.ofSetoid` of the kernel of `blockColour P c`). -/
def mergeByColour (P : Finpartition (univ : Finset α)) {κ : Type*} [DecidableEq κ]
    (c : P.parts → κ) : Finpartition (univ : Finset α) :=
  Finpartition.ofSetoid (Setoid.ker (blockColour P c))

variable {κ : Type*} [DecidableEq κ]

/-- Two points lie in the same block of `mergeByColour P c` if and only if their blocks of `P`
have the same colour. -/
theorem mem_part_mergeByColour {P : Finpartition (univ : Finset α)} {c : P.parts → κ}
    {a b : α} : b ∈ (mergeByColour P c).part a ↔ blockColour P c a = blockColour P c b :=
  Finpartition.mem_part_ofSetoid_iff_rel.trans Setoid.ker_def

omit [DecidableEq κ] in
private theorem blockColour_eq_of_part_eq {P : Finpartition (univ : Finset α)} {c : P.parts → κ}
    {a b : α} (h : P.part a = P.part b) : blockColour P c a = blockColour P c b := by
  unfold blockColour
  congr 1
  exact Subtype.ext h

/-- Merging blocks by colour coarsens the partition: every block of `P` lies in a block of
`mergeByColour P c`. -/
theorem le_mergeByColour (P : Finpartition (univ : Finset α)) (c : P.parts → κ) :
    P ≤ mergeByColour P c := by
  intro b hb
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hb
  refine ⟨(mergeByColour P c).part a, (mergeByColour P c).part_mem.2 (mem_univ a),
    fun x hx => ?_⟩
  rw [mem_part_mergeByColour]
  exact blockColour_eq_of_part_eq ((P.part_eq_of_mem hb ha).trans (P.part_eq_of_mem hb hx).symm)

/-- A colouring that gives distinct blocks distinct colours merges nothing: for an injective
colouring `c` of the blocks of `P` (`hc`), `mergeByColour P c = P`. -/
theorem mergeByColour_of_injective (P : Finpartition (univ : Finset α)) {c : P.parts → κ}
    (hc : Function.Injective c) : mergeByColour P c = P := by
  refine le_antisymm (fun b hb => ?_) (le_mergeByColour P c)
  obtain ⟨a, ha⟩ := (mergeByColour P c).nonempty_of_mem_parts hb
  refine ⟨P.part a, P.part_mem.2 (mem_univ a), fun x hx => ?_⟩
  have hb' : (mergeByColour P c).part a = b := (mergeByColour P c).part_eq_of_mem hb ha
  rw [← hb', mem_part_mergeByColour] at hx
  have h := congrArg Subtype.val (hc hx)
  exact (P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ a)).2 h.symm

/-! ### The paintbox with given colour probabilities -/

/-- **The paintbox with colour probabilities `p`**, as a matrix on the partitions of `α`: the
entry at `(P, Q)` is the sum, over the colourings `c : P.parts → Fin K` of the blocks of `P` with
`mergeByColour P c = Q`, of the weight `∏ B, p (c B)` of `c`, which is the probability of `c` when
each block takes colour `j` with probability `p j`, independently of the other blocks. -/
noncomputable def paintMatrix {K : ℕ} (p : Fin K → ℝ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
  fun P Q => ∑ c : P.parts → Fin K, if mergeByColour P c = Q then ∏ B, p (c B) else 0

/-- For all colour probabilities `p` and every partition `P`, the row of `P` in the paintbox
matrix sums to `(∑ j, p j) ^ #P.parts`. -/
theorem sum_paintMatrix {K : ℕ} (p : Fin K → ℝ) (P : Finpartition (univ : Finset α)) :
    ∑ Q, paintMatrix p P Q = (∑ j, p j) ^ #P.parts := by
  simp only [paintMatrix]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Fintype.prod_sum (fun (_ : P.parts) j => p j)]
  simp [Finset.prod_const]

/-- For nonnegative colour probabilities (`hp`), every entry `paintMatrix p P Q` is
nonnegative. -/
theorem paintMatrix_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (P Q : Finpartition (univ : Finset α)) : 0 ≤ paintMatrix p P Q :=
  Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact Finset.prod_nonneg fun B _ => hp _
    · exact le_rfl

/-- The paintbox only merges blocks: for all `p` and partitions `P`, `Q` with `¬P ≤ Q` (`h`),
`paintMatrix p P Q = 0`. -/
theorem paintMatrix_eq_zero_of_not_le {K : ℕ} (p : Fin K → ℝ)
    {P Q : Finpartition (univ : Finset α)} (h : ¬P ≤ Q) : paintMatrix p P Q = 0 :=
  Finset.sum_eq_zero fun c _ => by
    rw [ite_eq_right_iff]
    intro hc
    exact (h (hc ▸ le_mergeByColour P c)).elim

/-- For nonnegative colour probabilities (`hp`) summing to `1` (`hs`), the paintbox matrix
`paintMatrix p` is row-stochastic. -/
theorem paintMatrix_mem_rowStochastic {K : ℕ} {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1) :
    paintMatrix p ∈ Matrix.rowStochastic ℝ (Finpartition (univ : Finset α)) :=
  Matrix.mem_rowStochastic_iff_sum.2
    ⟨paintMatrix_nonneg hp, fun P => by rw [sum_paintMatrix, hs, one_pow]⟩

/-! ### The paintbox with given colour weights -/

/-- **The paintbox with colour weights `w`.** When the weights do not sum to `0`, the paintbox
`paintMatrix` with the colour probabilities `w j / ∑ j', w j'`. When they sum to `0` (in
particular when `K = 0`), these probabilities are undefined, and by convention no blocks merge:
the matrix is the identity. -/
noncomputable def weightPaintMatrix {K : ℕ} (w : Fin K → ℝ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
  if ∑ j, w j = 0 then 1 else paintMatrix fun j => w j / ∑ j', w j'

/-- For nonnegative colour weights (`hw`), the weighted paintbox `weightPaintMatrix w` is
row-stochastic. -/
theorem weightPaintMatrix_mem_rowStochastic {K : ℕ} {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j) :
    weightPaintMatrix w ∈ Matrix.rowStochastic ℝ (Finpartition (univ : Finset α)) := by
  unfold weightPaintMatrix
  split_ifs with h
  · exact Submonoid.one_mem _
  · refine paintMatrix_mem_rowStochastic (fun j => div_nonneg (hw j)
      (Finset.sum_nonneg fun j _ => hw j)) ?_
    rw [← Finset.sum_div, div_self h]

/-- The weighted paintbox only merges blocks: for all weights `w` and partitions `P`, `Q` with
`¬P ≤ Q` (`h`), `weightPaintMatrix w P Q = 0`. -/
theorem weightPaintMatrix_eq_zero_of_not_le {K : ℕ} (w : Fin K → ℝ)
    {P Q : Finpartition (univ : Finset α)} (h : ¬P ≤ Q) : weightPaintMatrix w P Q = 0 := by
  unfold weightPaintMatrix
  split_ifs
  · exact Matrix.one_apply_ne fun hPQ => h hPQ.le
  · exact paintMatrix_eq_zero_of_not_le _ h

/-- For every number `K` of colours and partitions `P`, `Q`, the entry
`weightPaintMatrix w P Q` is a measurable function of the colour weights `w : Fin K → ℝ`. -/
theorem measurable_weightPaintMatrix (K : ℕ) (P Q : Finpartition (univ : Finset α)) :
    Measurable fun w : Fin K → ℝ => weightPaintMatrix w P Q := by
  have h : (fun w : Fin K → ℝ => weightPaintMatrix w P Q) = fun w =>
      if ∑ j, w j = 0 then (1 : Matrix (Finpartition (univ : Finset α))
        (Finpartition (univ : Finset α)) ℝ) P Q else
        ∑ c : P.parts → Fin K, if mergeByColour P c = Q then ∏ B, w (c B) / ∑ j, w j else 0 := by
    funext w
    unfold weightPaintMatrix
    split_ifs <;> rfl
  rw [h]
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const ?_
  refine Finset.measurable_sum _ fun c _ => ?_
  by_cases hc : mergeByColour P c = Q
  · simp only [hc, ite_true]
    exact Finset.measurable_prod _ fun B _ => by fun_prop
  · simp only [hc, ite_false]
    exact measurable_const

/-! ### The Poisson paintbox -/

/-- **The Poisson paintbox.** For `A ≥ 0` and a measure `ν` on `ℝ`: the weighted paintbox
`weightPaintMatrix (Γ₀, …, Γ_{K-1})` averaged over a random number `K` of colours with the
Poisson law of mean `A` and colour weights `Γ₀, Γ₁, …` that are independent with law `ν` and
independent of `K`. The entry at `(P, Q)` is the integral of
`weightPaintMatrix (fun j : Fin K => Γ j) P Q` against the law `Po(A) ⊗ ν^ℕ` of
`(K, (Γ_j)_{j ∈ ℕ})` (`Measure.infinitePi`, the zero measure unless `ν` is a probability
measure). -/
noncomputable def poissonPaintMatrix (A : ℝ≥0) (ν : Measure ℝ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
  fun P Q => ∫ x : ℕ × (ℕ → ℝ), weightPaintMatrix (fun j : Fin x.1 => x.2 j) P Q
    ∂(poissonMeasure A).prod (Measure.infinitePi fun _ : ℕ => ν)

private theorem measurable_weightPaintMatrix_prefix (P Q : Finpartition (univ : Finset α)) :
    Measurable fun x : ℕ × (ℕ → ℝ) => weightPaintMatrix (fun j : Fin x.1 => x.2 j) P Q :=
  measurable_from_prod_countable_right fun K =>
    (measurable_weightPaintMatrix K P Q).comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply (j : ℕ))

/-- The Poisson paintbox only merges blocks: for all `A`, `ν` and partitions `P`, `Q` with
`¬P ≤ Q` (`h`), `poissonPaintMatrix A ν P Q = 0`. -/
theorem poissonPaintMatrix_eq_zero_of_not_le (A : ℝ≥0) (ν : Measure ℝ)
    {P Q : Finpartition (univ : Finset α)} (h : ¬P ≤ Q) : poissonPaintMatrix A ν P Q = 0 := by
  simp [poissonPaintMatrix, weightPaintMatrix_eq_zero_of_not_le _ h]

/-- For every `A ≥ 0` and every probability measure `ν` on `ℝ` with `0 ≤ x` for `ν`-almost every
`x` (`hν`), the Poisson paintbox `poissonPaintMatrix A ν` is row-stochastic. -/
theorem poissonPaintMatrix_mem_rowStochastic (A : ℝ≥0) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) :
    poissonPaintMatrix A ν ∈ Matrix.rowStochastic ℝ (Finpartition (univ : Finset α)) := by
  set μ := (poissonMeasure A).prod (Measure.infinitePi fun _ : ℕ => ν)
  have hpi : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ j, 0 ≤ y j :=
    ae_all_iff.2 fun j => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j)
      |>.quasiMeasurePreserving.ae hν
  have hae : ∀ᵐ x ∂μ, ∀ j, 0 ≤ x.2 j := Measure.quasiMeasurePreserving_snd.ae hpi
  have hrow : ∀ᵐ x ∂μ, weightPaintMatrix (fun j : Fin x.1 => x.2 j) ∈
      Matrix.rowStochastic ℝ (Finpartition (univ : Finset α)) :=
    hae.mono fun x hx => weightPaintMatrix_mem_rowStochastic fun j => hx j
  have hint : ∀ P Q : Finpartition (univ : Finset α),
      Integrable (fun x : ℕ × (ℕ → ℝ) => weightPaintMatrix (fun j : Fin x.1 => x.2 j) P Q) μ :=
    fun P Q => Integrable.of_mem_Icc 0 1
      (measurable_weightPaintMatrix_prefix P Q).aemeasurable
      (hrow.mono fun x hx => ⟨Matrix.nonneg_of_mem_rowStochastic hx,
        Matrix.le_one_of_mem_rowStochastic hx⟩)
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun P Q => ?_, fun P => ?_⟩
  · exact integral_nonneg_of_ae (hrow.mono fun x hx => Matrix.nonneg_of_mem_rowStochastic hx)
  · simp only [poissonPaintMatrix]
    rw [← integral_finsetSum _ fun Q _ => hint P Q]
    rw [integral_congr_ae (hrow.mono fun x hx => Matrix.sum_row_of_mem_rowStochastic hx P)]
    simp

end ProbabilityTheory.Paintbox

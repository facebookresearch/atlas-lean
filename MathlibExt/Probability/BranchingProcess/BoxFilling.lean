/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Box filling and ordered Galton–Watson forests in varying environments

At step `n + 1`, the `i`-th box takes its contents from the next `m n i` consecutive boxes of
step `n`, starting at the sum of the previous group lengths. Both indices start at zero:
`m 0` is the first mechanism, and box `0` is the first box. At step zero each box contains one
object. To read the full ancestry of a box, keep the list of offspring counts (including zero)
of each generation in left-to-right order. These lists recover the ordered edges: the next
list is split into consecutive groups of the indicated lengths. Empty boxes and their ancestors
are not pruned.

We also define the candidate one-box size law by a random sum (`sizeLaw`) and the probability
law of an ordered forest with independent reproduction (`forestLaw`). The latter is the
varying-environment analogue for full forests of the homogeneous Galton–Watson laws: unlike
`GaltonWatson.genealogy`, it does not retain just the tree spanned by the terminal generation.

Source: N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*,
J. Appl. Probab. 53(4) (2016), 1156–1165, §2 (arXiv:1709.07633).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.BoxFilling

/-- The independent group-length array exists for every sequence of mechanisms. In particular
one can use the product of the laws `(p n).toMeasure`, with one coordinate per step and box. -/
theorem exists_independent_groups (p : ℕ → PMF ℕ) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ m : Ω → ℕ → ℕ → ℕ,
      IsProbabilityMeasure P ∧ iIndepFun (fun a : ℕ × ℕ => fun ω => m ω a.1 a.2) P ∧
      ∀ n i, HasLaw (fun ω => m ω n i) (p n).toMeasure P := by
  obtain ⟨Ω, mΩ, P, X, _, hlaw, hind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ × ℕ => ℕ) (fun a => (p a.1).toMeasure)
  exact ⟨Ω, mΩ, P, fun ω n i => X (n, i) ω, hP, hind, fun n i => hlaw (n, i)⟩

/-- Index of the first old box assigned to new box `i` by the row of group lengths `m`. -/
def boxStart (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, m j

/-- Merge the consecutive old boxes assigned to new box `i`. A zero-length group has size zero. -/
def mergeSize (x m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m i), x (boxStart m i + j)

/-- Box sizes after successive merging steps, starting from singleton boxes. -/
def boxSize (m : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => mergeSize (boxSize m n) (m n) i

/-- The offspring-count rows of the full ancestry of `width` consecutive boxes at step `n`,
starting at box `first`. Rows run backward through the steps. Along a row, each parent contributes
one entry, including parents with zero offspring. Only the row at step zero (which has no
reproduction) is omitted. -/
def ancestralRows (m : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | n + 1, first, width =>
    let row := List.ofFn fun j : Fin width => m n (first + j)
    row :: ancestralRows m n (boxStart (m n) first) row.sum

/-- Size of generation `depth` of a forest given its root count and ordered offspring rows.
A generation beyond the recorded rows is assigned size zero. -/
def generationSize : ℕ → List (List ℕ) → ℕ → ℕ
  | roots, _, 0 => roots
  | _, [], _ + 1 => 0
  | _, row :: rows, n + 1 => generationSize row.sum rows n

private theorem sum_mergeSize (x m : ℕ → ℕ) (first width : ℕ) :
    (∑ j ∈ Finset.range width, mergeSize x m (first + j)) =
      ∑ j ∈ Finset.range (∑ k ∈ Finset.range width, m (first + k)), x (boxStart m first + j) := by
  induction width with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_add]
    have hs : boxStart m (first + w) =
        boxStart m first + ∑ k ∈ Finset.range w, m (first + k) := by
      simp [boxStart, Finset.sum_range_add]
    simp [mergeSize, hs, Nat.add_assoc]

/-- The terminal generation of the full ancestry counts exactly the original singleton boxes
that contribute to the chosen consecutive block. This includes blocks of size zero. -/
theorem generationSize_ancestralRows (m : ℕ → ℕ → ℕ) (n first width : ℕ) :
    generationSize width (ancestralRows m n first width) n =
      ∑ j ∈ Finset.range width, boxSize m n (first + j) := by
  induction n generalizing first width with
  | zero => simp [generationSize, boxSize]
  | succ n ih =>
    rw [ancestralRows, generationSize, ih]
    simp only [boxSize, List.sum_ofFn]
    rw [Fin.sum_univ_eq_sum_range (fun j => m n (first + j)) width]
    exact (sum_mergeSize (boxSize m n) (m n) first width).symm

/-- The recursive random-sum law: a singleton at time zero, then a convolution power of the
previous size law mixed over the current group-length law `p n`. -/
noncomputable def sizeLaw (p : ℕ → PMF ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 1
  | n + 1 => (p n).toMeasure.bind (Measure.convPow (sizeLaw p n))

instance (p : ℕ → PMF ℕ) (n : ℕ) : IsProbabilityMeasure (sizeLaw p n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (1 : ℕ)); infer_instance
  | succ n ih =>
    change IsProbabilityMeasure ((p n).toMeasure.bind (Measure.convPow (sizeLaw p n)))
    exact isProbabilityMeasure_bind measurable_from_nat.aemeasurable
      (ae_of_all _ fun _ => Measure.isProbabilityMeasure_convPow _)

/-- With a constant mechanism, the random-sum law is the usual Galton–Watson generation law. -/
theorem sizeLaw_const (q : PMF ℕ) (n : ℕ) :
    sizeLaw (fun _ => q) n = GaltonWatson.law q.toMeasure n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sizeLaw, ih, GaltonWatson.law_succ_eq_bind_convPow]

/-- The law of a row of `width` independent offspring counts of law `q`, in order. -/
noncomputable def offspringRowLaw (q : PMF ℕ) : ℕ → PMF (List ℕ)
  | 0 => PMF.pure []
  | width + 1 => q.bind fun k => (offspringRowLaw q width).map (k :: ·)

/-- The law of the full ordered offspring rows of a Galton–Watson forest with `width` roots
and `n` generations of reproduction. At depth `n + 1` it first uses offspring law `p n`, then
`p (n - 1)`, down to `p 0`. Given a row, the next generation has one individual per offspring,
ordered by its parent and its position among that parent's children. -/
noncomputable def forestLaw (p : ℕ → PMF ℕ) : ℕ → ℕ → PMF (List (List ℕ))
  | 0, _ => PMF.pure []
  | n + 1, width => (offspringRowLaw (p n) width).bind fun row =>
    (forestLaw p n row.sum).map (row :: ·)

/-- The composition of mechanism PGFs on the window starting at `start` of length `len`, with
the highest-indexed mechanism outermost. The empty window gives the identity. -/
noncomputable def composedPgf (p : ℕ → PMF ℕ) (start : ℕ) : ℕ → ℝ → ℝ
  | 0 => id
  | len + 1 => pgf id (p (start + len)).toMeasure ∘ composedPgf p start len

/-- The geometric mean of the expected box size at step `n`, with `1` at step zero by the
zero-power convention. When these values converge, limits below, equal to, or above `1`
define the subcritical, critical, or supercritical regimes, respectively. The ambient type
allows the strongly supercritical case, where every mechanism has infinite mean. -/
noncomputable def meanGrowth (p : ℕ → PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  GaltonWatson.mean (sizeLaw p n) ^ (1 / (n : ℝ))

end MathlibExt.Probability.BoxFilling

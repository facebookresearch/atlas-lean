/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import MathlibExt.Combinatorics.Enumerative.HortonPruning
public import CSLibExt.Algorithms.Lean.DataStructures.CartesianTree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The shapes of Kingman and white-noise trees

A history is decoded by random joining, keeping the smaller index and deleting the larger at
each step, as in `blocksAfter`. Shape forgets leaf labels, merger times, and child orientation.
The level-set tree of an atomless sample depends only on its ranks, not the sample values.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of
Horton laws*, arXiv:1905.02629v2, §§7.2.1, 7.8.2, 8.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton

open MathlibExt.Combinatorics.Horton MathlibExt.Biology.PopulationGenetics.Coalescent
open Cslib.Algorithms.Lean

/-- Replace the smaller-index lineage by the joined pair and delete the larger-index one.
`succAbove` skips exactly the removed lineage, preserving the order of the others. -/
def mergePair {m : ℕ} (p : LineagePair (m + 1)) (f : Fin (m + 1) → Shape) : Fin m → Shape :=
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let a := p.val.min' ne
  let b := p.val.max' ne
  fun i => if b.succAbove i = a then fork (f a) (f b) else f (b.succAbove i)

/-- Decode a ranked history starting with an arbitrary forest of `m + 1` live lineages. -/
def joinHistory : (m : ℕ) → RankedHistory (m + 1) → (Fin (m + 1) → Shape) → Shape
  | 0, _, f => f 0
  | m + 1, h, f =>
    joinHistory m (fun i => by simpa only [Fin.val_succ, Nat.add_sub_add_right] using h i.succ)
      (mergePair (h ⟨0, by omega⟩) f)

/-- The unlabelled shape of the Kingman tree on `n + 1` leaves, from its random-joining history. -/
def kingmanShape {n : ℕ} (h : RankedHistory (n + 1)) : Shape := joinHistory n h (fun _ => leaf)

/-- Pair joining preserves the total number of leaves of the live forest. -/
theorem sum_leafCount_mergePair {m : ℕ} (p : LineagePair (m + 1)) (f : Fin (m + 1) → Shape) :
    ∑ i, leafCount (mergePair p f i) = ∑ i, leafCount (f i) := by
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let a := p.val.min' ne
  let b := p.val.max' ne
  have hab : a < b := p.val.min'_lt_max'_of_card (by simp [p.property])
  obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hab.ne
  rw [Fin.sum_univ_succAbove (fun i => leafCount (f i)) b]
  calc
    _ = ∑ i : Fin m, ((if i = u then leafCount (f b) else 0) + leafCount (f (b.succAbove i))) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = u
      · subst i
        simp [mergePair, a, b, hu, leafCount_fork, add_comm]
      · have hia : b.succAbove i ≠ a := fun h =>
          hi (Fin.succAbove_right_injective (h.trans hu.symm))
        simp [mergePair, a, b, hia, hi]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The final tree has as many leaves as the whole initial forest. -/
theorem leafCount_joinHistory (m : ℕ) (h : RankedHistory (m + 1)) (f : Fin (m + 1) → Shape) :
    leafCount (joinHistory m h f) = ∑ i, leafCount (f i) := by
  induction m with
  | zero => simp [joinHistory]
  | succ m ih => rw [joinHistory, ih, sum_leafCount_mergePair]

/-- The order-one branch count in the Kingman tree is exactly the sample size. -/
@[simp] theorem leafCount_kingmanShape {n : ℕ} (h : RankedHistory (n + 1)) :
    leafCount (kingmanShape h) = n + 1 := by simp [kingmanShape, leafCount_joinHistory]

/-- The extended noise has a peak on either side of each valley. Its valleys, in order,
are precisely the `n` noise values. Split at the deepest valley, recursively. Every external
slot represents a peak, giving `n + 1` leaves; the heights of those peaks do not matter. -/
def completeValleys {α : Type*} : BinaryTree α → Shape
  | .nil => leaf
  | .node _ l r => fork (completeValleys l) (completeValleys r)

/-- The combinatorial level-set tree of the ordinary sample, read directly from its
min-Cartesian tree. An empty interval contributes no peak; a local maximum gives a leaf,
a monotone point (including a boundary minimum) is suppressed, and an interior valley forks.
This is the superlevel-set construction of §7.2.1 with lengths and the planting edge forgotten.
For distinct values the classification follows by splitting the interval at its minimum. -/
def reduceSample {α : Type*} : BinaryTree α → Option Shape
  | .nil => none
  | .node _ l r => some (suppress (reduceSample l) (reduceSample r))

/-- Extended white-noise shape (Example 15): the input lists only the intervening minima.
The extension interleaves them with peaks above their neighbors; their heights do not affect
this tree. For an empty input use one peak. -/
def extendedShape {α : Type*} [LinearOrder α] (xs : List α) : Shape :=
  completeValleys (CartesianTree.build xs)

/-- Ordinary white-noise shape, for a finite string of sample values. A single sample gives
one leaf and the empty string gives no tree. Ties are resolved by the first minimum, a
null event for a finite i.i.d. sample from an atomless law. -/
def noiseShape {α : Type*} [LinearOrder α] (xs : List α) : Option Shape :=
  reduceSample (CartesianTree.build xs)

/-- A single pruning of the extended sample yields the ordinary level-set tree (183). -/
theorem prune_extendedShape {α : Type*} [LinearOrder α] (xs : List α) :
    prune (some (extendedShape xs)) = noiseShape xs := by
  unfold extendedShape noiseShape
  induction CartesianTree.build xs with
  | nil => rfl
  | node a l r hl hr => simp only [completeValleys, reduceSample, prune_fork, hl, hr]

/-- The extended sample has exactly one more peak than valleys. -/
theorem leafCount_extendedShape {α : Type*} [LinearOrder α] (xs : List α) :
    leafCount (extendedShape xs) = xs.length + 1 := by
  unfold extendedShape
  conv_rhs => rw [← CartesianTree.inorder_build xs]
  induction CartesianTree.build xs with
  | nil => rfl
  | node a l r hl hr =>
    simp only [completeValleys, leafCount_fork, BinarySearchTree.inorder_node, List.length_append,
      List.length_cons, hl, hr]
    omega

open MeasureTheory Filter Topology

/-- Equality in law of Kingman and extended-noise shapes on `n + 1` leaves. The noise has
`n` independent real coordinates of common law `μ`; the event can be any set of unordered
shapes. This uses probabilities of preimages, not a measure on planar embeddings. -/
def SameShapeLaw (μ : Measure ℝ) (n : ℕ) : Prop := ∀ A : Set Shape,
  randomJoining (n + 1) {h | kingmanShape h ∈ A} =
    (Measure.pi fun _ : Fin n => μ) {w | extendedShape (List.ofFn w) ∈ A}

/-- Under the extended-shape identity, the ordinary noise shape has the law of one pruning
of the Kingman shape. This includes the empty sample. -/
theorem pruned_law_of_sameShapeLaw {μ : Measure ℝ} {n : ℕ} (h : SameShapeLaw μ n)
    (A : Set (Option Shape)) :
    randomJoining (n + 1) {s | prune (some (kingmanShape s)) ∈ A} =
      (Measure.pi fun _ : Fin n => μ) {w | noiseShape (List.ofFn w) ∈ A} := by
  simpa only [Set.mem_ofPred_eq, prune_extendedShape] using h {t | prune (some t) ∈ A}

/-- The order-`j` Kingman branch count, divided by the deterministic number of leaves. -/
noncomputable def kingmanFraction {n : ℕ} (j : ℕ) (h : RankedHistory (n + 1)) : ℝ :=
  (branchCount (some (kingmanShape h)) j : ℝ) / (n + 1 : ℕ)

/-- The order-`j` fraction in the ordinary level-set tree. Its denominator is its own
(random) order-one count, not the length of the string. For the empty string it is zero. -/
noncomputable def noiseFraction {n : ℕ} (j : ℕ) (w : Fin n → ℝ) : ℝ :=
  let t := noiseShape (List.ofFn w)
  (branchCount t j : ℝ) / branchCount t 1

/-- Convergence in probability to a constant, with a possibly different sample space and law
at each index: for each positive tolerance the probability of a deviation tends to zero. -/
def Concentrates {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)

/-- Convergence of a ratio on the varying sample spaces, with nonzero limiting denominator. -/
theorem Concentrates.div {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {X Y : (n : ℕ) → Ω n → ℝ} {a b : ℝ}
    (hX : Concentrates P X a) (hY : Concentrates P Y b) (hb : b ≠ 0) :
    Concentrates P (fun n ω => X n ω / Y n ω) (a / b) := by
  intro ε hε
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (a, b) :=
    continuousAt_fst.div continuousAt_snd hb
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  have hsum : Tendsto (fun n => P n {ω | δ ≤ |X n ω - a|} + P n {ω | δ ≤ |Y n ω - b|})
      atTop (𝓝 0) := by simpa using (hX δ hδ).add (hY δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro n
  refine (measure_mono (t := {ω | δ ≤ |X n ω - a|} ∪ {ω | δ ≤ |Y n ω - b|}) ?_).trans
    (measure_union_le _ _)
  intro ω he
  change ε ≤ |X n ω / Y n ω - a / b| at he
  by_contra hn
  have hxy : max |X n ω - a| |Y n ω - b| < δ := by
    simpa [Set.mem_union, not_or, max_lt_iff] using hn
  apply not_lt_of_ge he
  simpa [Real.dist_eq] using
    (hd (x := (X n ω, Y n ω)) (by simpa [Prod.dist_eq, Real.dist_eq] using hxy))

/-- The root-Horton law for a sequence of limiting branch frequencies (Definition 21):
the inverse roots tend to a finite, strictly positive exponent. The limit is over positive
orders and does not assert convergence of successive ratios. -/
def RootLaw (c : ℕ → ℝ) (R : ℝ) : Prop :=
  0 < R ∧ Tendsto (fun j : ℕ => c j ^ (-1 / (j : ℝ))) atTop (𝓝 R)

/-- Suppose that, at every sample size, the extended noise and Kingman trees have the same
shape law. Suppose also that for each positive order `k` the Kingman branch fraction
converges in probability to `c k`, with `c 2 ≠ 0`. Then for each positive order `j`, the
ordinary noise branch fraction converges in probability to `c (j + 1) / c 2` as the sample
grows. One pruning shifts the order by one; the ordinary tree's own leaf count supplies
the denominator. -/
theorem noiseFraction_concentrates {μ : Measure ℝ} (hlaw : ∀ n, SameShapeLaw μ n)
    {c : ℕ → ℝ} (hc : ∀ j, 0 < j → Concentrates (fun n => randomJoining (n + 1))
      (fun _ h => kingmanFraction j h) (c j)) (h₂ : c 2 ≠ 0) {j : ℕ} (hj : 0 < j) :
    Concentrates (fun n => Measure.pi fun _ : Fin n => μ)
      (fun _ w => noiseFraction j w) (c (j + 1) / c 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro ε hε
  have h := (hc (k + 2) (by omega)).div (hc 2 (by omega)) h₂ ε hε
  apply h.congr
  intro n
  let A : Set Shape := {t | ε ≤ |(branchCount (some t) (k + 2) : ℝ) / branchCount (some t) 2 -
    c (k + 2) / c 2|}
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hratio (x y : ℝ) : (x / (n + 1 : ℕ)) / (y / (n + 1 : ℕ)) = x / y := by
    rw [div_div_div_cancel_right₀ hn]
  calc
    _ = randomJoining (n + 1) {s | kingmanShape s ∈ A} := by
      simp only [A, kingmanFraction, hratio, Set.mem_ofPred_eq]
    _ = _ := (hlaw n) A
    _ = _ := by
      congr 1
      ext w
      simp only [A, Set.mem_ofPred_eq, noiseFraction, ← prune_extendedShape, branchCount_prune]

/-- If `c` satisfies the root-Horton law with exponent `R` and `c j` is strictly positive
for every positive order `j`, then the shifted, normalized frequencies `c (j + 1) / c 2`
satisfy the same law with exponent `R`. The shift changes the inverse-root exponent from
`-1/(j+1)` to `-1/j`; these are not equal at finite `j`. -/
theorem RootLaw.pruned {c : ℕ → ℝ} {R : ℝ} (h : RootLaw c R)
    (hc : ∀ j, 0 < j → 0 < c j) : RootLaw (fun j => c (j + 1) / c 2) R := by
  refine ⟨h.1, ?_⟩
  have h₂ := hc 2 (by decide)
  have hshift := (tendsto_add_atTop_iff_nat 1).2 h.2
  have hi : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hscale : Tendsto (fun j : ℕ => 1 + 1 / (j : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hi
  have hnum := hshift.rpow hscale (Or.inr zero_lt_one)
  have hden := (tendsto_const_nhds (x := c 2)).rpow hi (Or.inl h₂.ne')
  have hprod := hnum.mul hden
  rw [Real.rpow_one, Real.rpow_zero, mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hs := hc (j + 1) (by omega)
  change (c (j + 1) ^ (-1 / ((j + 1 : ℕ) : ℝ))) ^ (1 + 1 / (j : ℝ)) * c 2 ^ (1 / (j : ℝ)) =
    (c (j + 1) / c 2) ^ (-1 / (j : ℝ))
  rw [← Real.rpow_mul hs.le, Real.div_rpow hs.le h₂.le]
  have he : -1 / ((j + 1 : ℕ) : ℝ) * (1 + 1 / (j : ℝ)) = -1 / (j : ℝ) := by
    push_cast
    field_simp
  rw [he, neg_div, Real.rpow_neg h₂.le, div_inv_eq_mul]

/-- Corollary 17 as a consequence of the two Kingman laws. The deterministic frequencies
of the ordinary noise are `c (j+1) / c 2`, but the limiting inverse root is still `R`. -/
theorem whiteNoise_rootHorton_of_kingman {μ : Measure ℝ} (hlaw : ∀ n, SameShapeLaw μ n)
    {c : ℕ → ℝ} {R : ℝ} (hpos : ∀ j, 0 < j → 0 < c j)
    (hc : ∀ j, 0 < j → Concentrates (fun n => randomJoining (n + 1))
      (fun _ h => kingmanFraction j h) (c j)) (hR : RootLaw c R) :
    (∀ j, 0 < j → Concentrates (fun n => Measure.pi fun _ : Fin n => μ)
      (fun _ w => noiseFraction j w) (c (j + 1) / c 2)) ∧ RootLaw (fun j => c (j + 1) / c 2) R :=
  ⟨fun _ hj => noiseFraction_concentrates hlaw hc (hpos 2 (by decide)).ne' hj, hR.pruned hpos⟩

end Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton

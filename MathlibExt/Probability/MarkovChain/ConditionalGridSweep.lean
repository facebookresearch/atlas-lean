/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/CoordinateSweeps.lean`, lines 19–228 (OpenAI, `openai/math`):
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
The source file has no separate copyright notice. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Project authors (formalization catalog preamble): OpenAI.
This version reuses the binary sweep PMF and proves normalization and event positivity.
-/

module

public import MathlibExt.Probability.MarkovChain.BinaryCoordinateSweep
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Conditional coordinate sweeps on rectangular grids

A coordinate is a bit word, not just a bit. Permutations on distinct lines and at distinct
stages are chosen independently. Conditioning keeps the *entire trajectory* of every marked
slot. A reference completion turns each compatible sweep into a permutation fixing the marks.
The conditional matrix divides by the event mass, but the trace of its adjoint-square power
is not divided by the representation dimension.

## Source

* OpenAI, [model definitions in `CoordinateSweeps.lean`, lines 19–228]
  (https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CoordinateSweeps.lean#L19-L228).
-/

@[expose] public noncomputable section

namespace ProbabilityTheory.RectangularSweep

open scoped BigOperators

/-- A positive number of coordinates, each a binary word of its own width. -/
structure Grid where
  /-- Number of coordinates. -/
  dims : ℕ
  /-- A grid has at least one coordinate. -/
  positive : 0 < dims
  /-- Bit width along each axis; a zero width is a one-slot axis. -/
  width : Fin dims → ℕ

abbrev Word (w : ℕ) := Fin w → Bool
abbrev Slot (G : Grid) := (j : Fin G.dims) → Word (G.width j)
abbrev Line (G : Grid) (j : Fin G.dims) := (k : {k : Fin G.dims // k ≠ j}) → Word (G.width k)
abbrev Choices (G : Grid) := (j : Fin G.dims) → Line G j → Equiv.Perm (Word (G.width j))

/-- **Grid size.** Product of the side cardinalities. -/
def size (G : Grid) : ℕ := ∏ j, 2 ^ G.width j

/-- The widths are allowed at scale $r$ when every side width satisfies
$r \le \mathrm{width}_j \le 2r$ (`Grid.width`). The common scale constrains every bit width, not
their sum. -/
def Allowed (G : Grid) (r : ℕ) : Prop := ∀ j, r ≤ G.width j ∧ G.width j ≤ 2 * r

/-- **One coordinate stage.** Split off the selected word; the other words pick the line
permutation that is applied to it. -/
def stage (G : Grid) (ω : Choices G) (j : Fin G.dims) : Equiv.Perm (Slot G) :=
  let split := Equiv.piSplitAt j (fun k => Word (G.width k))
  let perm : Equiv.Perm (Word (G.width j) × Line G j) :=
    { toFun := fun x => (ω j x.2 x.1, x.2)
      invFun := fun x => ((ω j x.2).symm x.1, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  split.trans (perm.trans split.symm)

/-- Apply the first `t` stages in increasing order, starting at coordinate zero. -/
def boundary (G : Grid) (ω : Choices G) (t : ℕ) : Equiv.Perm (Slot G) :=
  ((List.ofFn (stage G ω)).take t).foldl Equiv.trans (Equiv.refl _)

@[simp] theorem boundary_zero (G : Grid) (ω : Choices G) : boundary G ω 0 = 1 := rfl

/-- **Mass of one line choice.** For $w$-bit words and $z \in \mathbb R$, a permutation $p$ gets
mass $(1 - z)/N + z\,\mu(p)$, where $N$ is the number of permutations of $w$-bit words and $\mu$ is
the full binary coordinate sweep law on the bits of the word (`BinaryCoordinateSweep.sweepLaw`), its
mass read as a real number: a mixture of a uniform permutation and that sweep. -/
def lineMass (w : ℕ) (z : ℝ) (p : Equiv.Perm (Word w)) : ℝ :=
  (1 - z) / Fintype.card (Equiv.Perm (Word w)) +
    z * ((BinaryCoordinateSweep.sweepLaw (List.finRange w)) p).toReal

/-- At perturbations below one, the uniform term gives all permutations positive mass. -/
theorem lineMass_pos {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) (w : ℕ) (p : Equiv.Perm (Word w)) :
    0 < lineMass w z p := by
  apply add_pos_of_pos_of_nonneg
  · exact div_pos (sub_pos.mpr hz₁) (Nat.cast_pos.mpr Fintype.card_pos)
  · exact mul_nonneg hz ENNReal.toReal_nonneg

/-- The mass on a line sums to one. For `0 ≤ z ≤ 1` this is a convex combination of laws. -/
theorem sum_lineMass (w : ℕ) (z : ℝ) : ∑ p, lineMass w z p = 1 := by
  let μ := BinaryCoordinateSweep.sweepLaw (List.finRange w)
  have hμ : ∑ p, (μ p).toReal = 1 := by
    have hs := congrArg ENNReal.toReal μ.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun p _ => μ.apply_ne_top p), ENNReal.toReal_one] at hs
    exact hs
  have hc : (Fintype.card (Equiv.Perm (Word w)) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [lineMass, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + z * (∑ p, (μ p).toReal) = 1
  rw [hμ, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **Weight of a choice array.** The product
$\prod_j \prod_l \mathrm{lineMass}(\mathrm{width}_j, z, \omega_{j,l})$ over every coordinate $j$ and
every line $l$ at that coordinate. For $0 \le z \le 1$ each factor is the probability of an
independent line choice. -/
def weight (G : Grid) (z : ℝ) (ω : Choices G) : ℝ := ∏ j, ∏ l, lineMass (G.width j) z (ω j l)

theorem weight_pos (G : Grid) {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) (ω : Choices G) :
    0 < weight G z ω :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => lineMass_pos hz hz₁ _ _

/-- Independent choices on all lines and axes give total mass one. -/
theorem sum_weight (G : Grid) (z : ℝ) : ∑ ω, weight G z ω = 1 := by
  classical
  unfold weight
  rw [← Fintype.prod_sum (fun (j : Fin G.dims) (v : Line G j → Equiv.Perm (Word (G.width j))) =>
    ∏ l, lineMass (G.width j) z (v l))]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← Fintype.prod_sum (fun (_ : Line G j) (p : Equiv.Perm (Word (G.width j))) =>
    lineMass (G.width j) z p)]
  simp [sum_lineMass]

/-- **Marked trajectories.** At every stage boundary the marked slots must remain pairwise
distinct; only the current coordinate may change. -/
structure Paths (G : Grid) (h : ℕ) where
  path : Fin h → Fin (G.dims + 1) → Slot G
  injectiveAt : ∀ t, Function.Injective (fun i => path i t)
  offAxis : ∀ i (j k : Fin G.dims), k ≠ j → path i j.succ k = path i j.castSucc k

namespace Paths

variable {G : Grid} {h : ℕ} (H : Paths G h)

/-- The chosen permutations must produce all the intermediate marked configurations. -/
def Compatible (ω : Choices G) : Prop :=
  ∀ i (t : Fin (G.dims + 1)), boundary G ω t (H.path i 0) = H.path i t

/-- A completion is checked at only finitely many marked paths and boundaries. -/
instance (ω : Choices G) : Decidable (H.Compatible ω) := by
  unfold Compatible
  infer_instance

/-- A trajectory event is feasible if it has at least one compatible completion. -/
def Feasible : Prop := ∃ ω, H.Compatible ω

/-- The total mass of compatible arrays. -/
def probability (z : ℝ) : ℝ := ∑ ω : {ω : Choices G // H.Compatible ω}, weight G z ω.val

/-- Feasible events have strictly positive mass for `0 ≤ z < 1`. -/
theorem probability_pos (hf : H.Feasible) {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) :
    0 < H.probability z := by
  obtain ⟨ω, hω⟩ := hf
  let : Nonempty {ω : Choices G // H.Compatible ω} := ⟨⟨ω, hω⟩⟩
  exact Finset.sum_pos (fun a _ => weight_pos G hz hz₁ a.val) Finset.univ_nonempty

/-- Number of marked paths visiting the specified line just before its coordinate stage. -/
def visits (j : Fin G.dims) (l : Line G j) : ℕ :=
  (Finset.univ.filter fun i =>
    (fun k : {k : Fin G.dims // k ≠ j} => H.path i j.castSucc k) = l).card

/-- **Visit cost.** Each line contributes the logarithm of the ratio between sampling its
marked positions with and without replacement. -/
def cost : ℝ := ∑ j, ∑ l : Line G j,
  Real.log (((2 ^ G.width j : ℕ) : ℝ) ^ H.visits j l / (2 ^ G.width j).descFactorial (H.visits j l))

/-- Permutations fixing each marked initial slot pointwise. -/
def stabilizer : Subgroup (Equiv.Perm (Slot G)) where
  carrier := {p | ∀ i, p (H.path i 0) = H.path i 0}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq i := by change p (q _) = _; rw [hq, hp]
  inv_mem' {p} hp i := (Equiv.symm_apply_eq _).mpr (hp i).symm

/-- The compatible reference completion is chosen once, independently of the random array. -/
def reference (hf : H.Feasible) : Choices G := hf.choose

/-- Cancel the reference on the left; the result fixes all the marked inputs. -/
def residual (hf : H.Feasible) (ω : {ω : Choices G // H.Compatible ω}) : H.stabilizer :=
  ⟨(boundary G (H.reference hf) G.dims)⁻¹ * boundary G ω.val G.dims, by
    intro i
    change (boundary G (H.reference hf) G.dims).symm (boundary G ω.val G.dims (H.path i 0)) = _
    apply (Equiv.symm_apply_eq _).mpr
    exact (ω.property i (Fin.last _)).trans ((hf.choose_spec i (Fin.last _)).symm)⟩

end Paths

/-- **Conditional event distance.**
$\sum_{\omega \in E} \left|\mathrm{weight}_z(\omega)/W_z - \mathrm{weight}_0(\omega)/W_0\right|$
with $W_x = \sum_{a \in E} \mathrm{weight}_x(a)$: the $L^1$ distance between the two weight vectors
normalized on the same finite event $E$, with no factor of $1/2$. -/
def eventDistance (G : Grid) (E : Finset (Choices G)) (z : ℝ) : ℝ :=
  ∑ ω ∈ E, |weight G z ω / (∑ a ∈ E, weight G z a) - weight G 0 ω / (∑ a ∈ E, weight G 0 a)|

/-- A finite positive-dimensional unitary irreducible matrix representation of a group. -/
structure UnitaryIrrep (Γ : Type*) [Group Γ] where
  dimension : ℕ
  positive : 0 < dimension
  matrix : Γ →* Matrix (Fin dimension) (Fin dimension) ℂ
  unitary : ∀ g, (matrix g).conjTranspose * matrix g = 1
  irreducible : ∀ S : Submodule ℂ (Fin dimension → ℂ),
    (∀ g v, v ∈ S → (matrix g).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤

/-- **Conditional average for the perturbed rectangular sweep.** Normalize the weighted sum
of the residual representation matrices by the probability of the full path event. -/
def Paths.conditionalAverage {G : Grid} {h : ℕ} (H : Paths G h) (hf : H.Feasible) (z : ℝ)
    (ρ : UnitaryIrrep H.stabilizer) : Matrix (Fin ρ.dimension) (Fin ρ.dimension) ℂ :=
  (H.probability z : ℂ)⁻¹ • ∑ ω : {ω : Choices G // H.Compatible ω},
    (weight G z ω.val : ℂ) • ρ.matrix (H.residual hf ω)

/-- The undivided Schatten moment: the real part of the trace of `(Q* Q)^q`. -/
def schattenMoment {d : ℕ} (q : ℕ) (Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace ((Q.conjTranspose * Q) ^ q)).re

/-- The extended log moment: $\log x$ as an element of `EReal` when $x \ne 0$, and $\bot$
($-\infty$) when $x = 0$. -/
def logMoment (x : ℝ) : EReal := if x = 0 then ⊥ else (Real.log x : EReal)

/-- The model's reference exponent $a = 1/100$. -/
def a : ℝ := 1 / 100

/-- The positive limiting scale coefficient $c_0 = a/100$. -/
def c₀ : ℝ := a / 100

/-- The limiting error coefficient $e_0 = a/100$. -/
def e₀ : ℝ := a / 100

/-- The upper coefficient at size $s$, $c(s) = c_0 + 1/\sqrt{\log s}$, using totalized real
division: for $s \le 1$, $\log s = 0$ and so $c(s) = c_0$. -/
def c (s : ℕ) : ℝ := c₀ + 1 / Real.sqrt (Real.log s)

/-- The lower coefficient at size $s$, $e(s) = e_0 - 1/\sqrt{\log s}$, using totalized real
division: for $s \le 1$, $\log s = 0$ and so $e(s) = e_0$. -/
def e (s : ℕ) : ℝ := e₀ - 1 / Real.sqrt (Real.log s)

end ProbabilityTheory.RectangularSweep

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplexThreshold
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # The nearest stochastic quartet for a signed K81 interior edge

We label the four nucleotides by the Klein group, and the three trees by the leaf paired with
leaf zero. Pattern coordinates are the state of leaf zero and the three differences from it:
this merely permutes the 256 coordinates, without changing Euclidean distance. Independent
edge increments give the usual uniform-root K81 hidden Markov parametrization. When projected
mass is supported on the cherry pairs of a different tree, varying one increment at a time
forces every edge distribution to be deterministic. This replaces the flattening-rank argument.
-/

@[expose] public section

namespace Phylogenetics.KimuraQuartet

open Finset Set Metric

/-- The four nucleotide states, in the order `(0,0), (0,1), (1,0), (1,1)` for A, C, G, T.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §2.3. -/
abbrev Base := Fin 2 × Fin 2

/-- Euclidean coordinates indexed by a leaf state `r` and the three differences from that state:
`(r,d)` stands for the observed pattern `(r,r+d₀,r+d₁,r+d₂)`.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3
(natural coordinates reindexed here). -/
abbrev Tensor := EuclideanSpace ℝ (Base × (Fin 3 → Base))

private abbrev Contrast := Fin 3 → Base
private abbrev Config := Fin 5 → Base
private abbrev Row := Convexity.StdSimplex ℝ Base

private def line (t : Fin 3) (x : Base) : Contrast := fun i => if i = t then 0 else x

private def direction (t : Fin 3) (e : Fin 5) (x : Base) : Contrast :=
  Fin.cases (line t x) (fun j i => if j = 0 then -x else if i.succ = j then x else 0) e

private def position (t : Fin 3) (c : Config) : Contrast := ∑ e, direction t e (c e)

private def weight (w : Fin 5 → Base → ℝ) (c : Config) : ℝ := ∏ e, w e (c e)

/-- The K81 quartet tensor on the tree pairing leaf zero with leaf `t+1`. Row `w e` specifies
transition entries `w e (j-i)`; edge zero is interior, followed by the four pendant edges.
With a uniform root, every edge-increment configuration contributes a quarter of the product of
its five weights to each compatible leaf pattern. Signed weights define the same polynomial;
its probability interpretation requires all five rows to be nonnegative and sum to one.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.3. -/
noncomputable def quartet (t : Fin 3) (w : Fin 5 → Base → ℝ) : Tensor :=
  WithLp.toLp 2 fun z => (∑ c, if position t c = z.2 then weight w c else 0) / 4

/-- The stochastic region of topology `t` is the image of all five independently varying
nonnegative, mass-one K81 rows under the uniform-root quartet parametrization.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, §§2.1–2.2. -/
def region (t : Fin 3) : Set Tensor := range fun w : Fin 5 → Convexity.StdSimplex ℝ Base =>
  quartet t (fun e => (w e).weights)

private def atom (a : Base) : Base → ℝ := fun b => if a = b then 1 else 0

private lemma atom_weights (a : Base) :
    ((Convexity.StdSimplex.single a : Row).weights : Base → ℝ) = atom a := by
  funext b
  simp [atom, Finsupp.single_apply]

/-- With four identity pendant transitions, `interior t m` is the quartet tensor whose interior
transition from state `i` to `j` has weight `m (j-i)`. The K81 row condition is `∑ k, m k = 1`;
the definition also accepts arbitrary signed weights.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, arXiv:1912.02138, Proposition 4.1. -/
noncomputable def interior (t : Fin 3) (m : Base → ℝ) : Tensor :=
  quartet t (Fin.cons m fun _ => atom 0)

private lemma coord_ne (t : Fin 3) : t + 1 ≠ t := by fin_cases t <;> decide

private lemma read_line (t : Fin 3) (x : Base) : line t x (t+1) = x := by
  simp [line, coord_ne]

private lemma line_inj (t : Fin 3) : Function.Injective (line t) := fun _ _ h => by
  simpa only [read_line] using congrFun h (t+1)

private lemma position_cons (t : Fin 3) (s : Base) (d : Fin 4 → Base) :
    position t (Fin.cons s d) = line t s + ∑ j : Fin 4, direction t j.succ (d j) := by
  simp [position, Fin.sum_univ_succ, direction]

private lemma fixed_pendants (t : Fin 3) (m : Base → ℝ) (d : Fin 4 → Base)
    (z : Base × Contrast) :
    quartet t (Fin.cons m (fun i => atom (d i))) z =
      (∑ s, if position t (Fin.cons s d) = z.2 then m s else 0) / 4 := by
  classical
  change (∑ c : Config, _) / 4 = _
  congr 1
  rw [← (Fin.consEquiv (fun _ : Fin 5 => Base)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single d]
  · simp [weight, Fin.consEquiv_apply, Fin.prod_univ_succ, atom]
  · intro p _ hpd
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hpd
    have hzero : (∏ j, atom (d j) (p j)) = 0 := prod_eq_zero (mem_univ i) (by simp [atom, hi.symm])
    simp only [Fin.consEquiv_apply, weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hzero, mul_zero, ite_self]
  · simp

private lemma position_zero_pendants (t : Fin 3) (s : Base) :
    position t (Fin.cons s (fun _ => 0)) = line t s := by
  rw [position_cons]
  simp [direction, line]

private lemma interior_apply (t : Fin 3) (m : Base → ℝ) (z : Base × Contrast) :
    interior t m z = if line t (z.2 (t+1)) = z.2 then m (z.2 (t+1)) / 4 else 0 := by
  rw [interior, fixed_pendants]
  simp only [position_zero_pendants]
  by_cases h : line t (z.2 (t+1)) = z.2
  · rw [if_pos h, sum_eq_single (z.2 (t+1))]
    · simp [h]
    · intro a _ ha
      exact if_neg fun he => ha ((line_inj t) (he.trans h.symm))
    · simp
  · rw [if_neg h, sum_eq_zero, zero_div]
    intro a _
    apply if_neg
    intro he
    exact h (by rw [← he, read_line])

private lemma interior_line (t : Fin 3) (m : Base → ℝ) (r k : Base) :
    interior t m (r, line t k) = m k / 4 := by simp [interior_apply, read_line]

private lemma interior_mem (t : Fin 3) (m : Row) : interior t m.weights ∈ region t := by
  refine ⟨Fin.cons m (fun _ => Convexity.StdSimplex.single 0), ?_⟩
  apply congrArg (quartet t)
  funext e
  exact Fin.cases rfl (fun _ => atom_weights 0) e

private lemma tensor_simplex {t : Fin 3} {q : Tensor} (hq : q ∈ region t) :
    (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 := by
  obtain ⟨w, rfl⟩ := hq
  have hmass : ∑ c : Config, weight (fun e => (w e).weights) c = 1 := by
    simp only [weight, ← Fintype.prod_sum, fun e => (w e).total_of_fintype, prod_const_one]
  have htotal : (∑ d : Contrast, ∑ c : Config, if position t c = d then
      weight (fun e => (w e).weights) c else 0) = 1 := by
    rw [sum_comm]; simpa using hmass
  constructor
  · intro z
    change 0 ≤ (∑ c, _) / 4
    exact div_nonneg (sum_nonneg fun c _ => ite_nonneg (prod_nonneg fun e _ => (w e).weights_nonneg _)
      le_rfl) (by norm_num)
  · change ∑ z : Base × Contrast, ((∑ c : Config, if position t c = z.2 then
      weight (fun e => (w e).weights) c else 0) / 4) = 1
    rw [Fintype.sum_prod_type]
    simp [← sum_div, htotal, Fintype.card_prod, Fintype.card_fin]
    <;> norm_num

private lemma compact_region (t : Fin 3) : IsCompact (region t) := by
  apply isCompact_range
  apply (PiLp.continuous_toLp 2).comp
  apply continuous_pi
  intro z
  apply Continuous.div_const
  apply continuous_finset_sum
  intro c _
  split_ifs
  · unfold weight
    apply continuous_finset_prod
    intro e _
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ (c e)).comp (continuous_apply e)
  · exact continuous_const

end Phylogenetics.KimuraQuartet

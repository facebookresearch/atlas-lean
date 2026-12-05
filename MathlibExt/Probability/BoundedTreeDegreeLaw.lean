/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BoundedTreeDegree
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The Gibbs law for degree-weighted labeled trees

Fix `N ≥ 2` labels and degree cap `D ≥ 2`. The normalizing sum is over graphs, not degree
profiles: distinct trees with the same counts contribute separately. Both marginals below are
images of one and the same sampled tree. The factorial in the variational functional is
`(degree - 1)!`, as in the
multiplicity of a degree sequence under the Prüfer correspondence.

For `N = 1`, the positive-degree histogram of the singleton has mass zero. This is a statement
about the histogram, not the Gibbs weight: the singleton has empty positive-degree contribution
to its energy and hence weight one. The normalized laws below are defined for `N,D ≥ 2`.

Reference: Y. Bakhtin and C. Heitsch, *Large Deviations for Random Trees*, Journal of
Statistical Physics 132 (2008), 551–560, doi:10.1007/s10955-008-9540-0 (labeled trees).
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal

namespace MathlibExt.Probability.BoundedTreeDegree

variable {N D : ℕ}

/-- Degree-additive energy of a labeled tree: each vertex of degree `i.val + 1` costs `c i`. -/
def energy (c : Fin D → ℝ) (T : Tree N D) : ℝ := ∑ i, c i * degreeCount T i

open Classical in
/-- Sum of the exponential weights over all admissible labeled trees. -/
def partition (N : ℕ) (β : ℝ) (c : Fin D → ℝ) : ℝ :=
  ∑ T : Tree N D, Real.exp (-β * energy c T)

/-- For `N,D ≥ 2` the partition sum is positive, since it includes a path of positive weight. -/
theorem partition_pos (hN : 2 ≤ N) (hD : 2 ≤ D) (β : ℝ) (c : Fin D → ℝ) :
    0 < partition N β c := by
  classical
  obtain ⟨T⟩ := tree_nonempty hN hD
  exact sum_pos (fun _ _ => Real.exp_pos _) ⟨T, mem_univ _⟩

open Classical in
/-- For `N,D ≥ 2`, probability mass proportional to `exp (-β H(T))`, with counting measure on
labeled trees. -/
def gibbs (hN : 2 ≤ N) (hD : 2 ≤ D) (β : ℝ) (c : Fin D → ℝ) : PMF (Tree N D) :=
  PMF.ofFintype (fun T => ENNReal.ofReal (Real.exp (-β * energy c T) / partition N β c)) (by
    have hZ := partition_pos hN hD β c
    have hnn (T : Tree N D) (_ : T ∈ (univ : Finset (Tree N D))) :
        0 ≤ Real.exp (-β * energy c T) / partition N β c :=
      div_nonneg (Real.exp_pos _).le hZ.le
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div]
    change ENNReal.ofReal (partition N β c / partition N β c) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one])

/-- The cube of degree profiles with coordinates in `[0,1]`. -/
abbrev Cube (D : ℕ) := {x : Fin D → ℝ // ∀ i, x i ∈ Set.Icc 0 1}

/-- For `N ≥ 2`, the normalized empirical frequency vector as a point of the cube. -/
def observation (T : Tree N D) (hN : 2 ≤ N) : Cube D :=
  ⟨frequency T, fun i => ⟨frequency_nonneg T i, (single_le_sum
    (fun j _ => frequency_nonneg T j) (mem_univ i)).trans_eq (sum_frequency T hN)⟩⟩

/-- For `N,D ≥ 2`, send one vertex's mass from degree one to degree three if available;
otherwise send two vertices' mass to degree two. Both corrections give mean two. -/
def corrected (T : Tree N D) (hN : 2 ≤ N) (hD : 2 ≤ D) : meanTwo D :=
  if h : 3 ≤ D then ⟨_, (move_to_three T hN h).1⟩ else ⟨_, (move_to_two T hN hD).1⟩

/-- For `N,D ≥ 2`, the chosen correction costs exactly `4/N` at cap two and `2/N` at higher
caps in unhalved ℓ¹. -/
theorem l1_corrected (T : Tree N D) (hN : 2 ≤ N) (hD : 2 ≤ D) :
    l1 (frequency T) (corrected T hN hD).val = (if 3 ≤ D then 2 else 4) / (N : ℝ) := by
  by_cases h : 3 ≤ D
  · simpa [corrected, h] using (move_to_three T hN h).2
  · simpa [corrected, h] using (move_to_two T hN hD).2

/-- For `N,D ≥ 2`, the law of the unmodified empirical frequencies on the cube. -/
def empiricalLaw (hN : 2 ≤ N) (hD : 2 ≤ D) (β : ℝ) (c : Fin D → ℝ) : PMF (Cube D) :=
  (gibbs hN hD β c).map fun T => observation T hN

/-- For `N,D ≥ 2`, sample a tree once and return its empirical profile and its correction
together. -/
def jointLaw (hN : 2 ≤ N) (hD : 2 ≤ D) (β : ℝ) (c : Fin D → ℝ) : PMF (Cube D × meanTwo D) :=
  (gibbs hN hD β c).map fun T => (observation T hN, corrected T hN hD)

/-- For `N,D ≥ 2`, the first marginal is the empirical law and every joint atom has the stated
ℓ¹ cost: `4/N` at cap two and `2/N` when `D ≥ 3`. -/
theorem jointLaw_spec (hN : 2 ≤ N) (hD : 2 ≤ D) (β : ℝ) (c : Fin D → ℝ) :
    (jointLaw hN hD β c).map Prod.fst = empiricalLaw hN hD β c ∧
      ∀ z ∈ (jointLaw hN hD β c).support,
        l1 z.1.val z.2.val = (if 3 ≤ D then 2 else 4) / (N : ℝ) := by
  constructor
  · unfold jointLaw empiricalLaw
    have hfst : Prod.fst ∘ (fun T : Tree N D => (observation T hN, corrected T hN hD)) =
        (fun T => observation T hN) := by
      funext T
      rfl
    rw [PMF.map_comp, hfst]
  · intro z hz
    rw [jointLaw, PMF.support_map] at hz
    obtain ⟨T, _, rfl⟩ := hz
    exact l1_corrected T hN hD

/-- Variational functional: negative entropy, energy, and the logarithmic factorial correction.
Here `0 * log 0 = 0`, including on the boundary of the simplex. -/
def functional (β : ℝ) (c : Fin D → ℝ) (p : Fin D → ℝ) : ℝ :=
  ∑ i, (p i * Real.log (p i) + β * (p i * c i) + p i * Real.log (i.val.factorial : ℝ))

/-- The degree functional is continuous, also at profiles with zero coordinates. -/
theorem continuous_functional (β : ℝ) (c : Fin D → ℝ) : Continuous (functional β c) := by
  unfold functional
  apply continuous_finsetSum
  intro i _
  exact (((Real.continuous_mul_log.comp (continuous_apply i)).add
    (continuous_const.mul ((continuous_apply i).mul continuous_const))).add
    ((continuous_apply i).mul continuous_const))

/-- The rate on the mean-two simplex is the functional minus its infimum there. -/
def rate (β : ℝ) (c : Fin D → ℝ) (p : meanTwo D) : ℝ≥0∞ :=
  ENNReal.ofReal (functional β c p.val - sInf (functional β c '' meanTwo D))

/-- At a minimizer `p`, the rate evaluated at `q` is exactly the real excess over the minimum;
conversion to a nonnegative extended real has not truncated a negative value. -/
theorem toReal_rate (β : ℝ) (c : Fin D → ℝ) (p q : meanTwo D)
    (hp : ∀ r : meanTwo D, functional β c p.val ≤ functional β c r.val) :
    (rate β c q).toReal = functional β c q.val - functional β c p.val := by
  have h : IsLeast (functional β c '' meanTwo D) (functional β c p.val) := by
    refine ⟨⟨p.val, p.property, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hp ⟨r, hr⟩
  rw [rate, h.csInf_eq, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp q))]

end MathlibExt.Probability.BoundedTreeDegree

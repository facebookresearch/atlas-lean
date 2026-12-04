/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Normed.Group.Constructions
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Analysis.Calculus.DotProductGradient
import MathlibExt.Analysis.Convex.FirstOrderCondition
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Perturbed best response choice functions on the probability simplex

A population chooses among the strategies `ι` (a nonempty finite type) according to a payoff
vector `p : ι → ℝ`. A **perturbed best response** rule chooses the population state

  `C(p) = argmax_{z ∈ int 𝕏} (z ⬝ᵥ p - Q z)`,

where `int 𝕏 = {z | ∀ i, 0 < z i, ∑ i, z i = 1}` is the relative interior of the simplex
(`simplexInterior`) and `Q` is an **admissible perturbation** (`IsAdmissiblePerturbation`): `C²`
near `int 𝕏`, strictly convex on `int 𝕏`, and steep, i.e. the gradient of `Q` along the simplex
(`simplexGradient`) blows up at the boundary of the simplex. The choice is `choice Q p`.

The steepness condition is stated for the gradient along the simplex, the projection of the
vector of partial derivatives onto the tangent space `{v | ∑ i, v i = 0}`, so it depends only on
the values of `Q` on `int 𝕏`.

## Main results

For an admissible perturbation `Q` with choice function `C = choice Q`:

* `choice_spec`, `eq_choice`: the maximizer exists, lies in `int 𝕏`, and is unique.
* `exists_forall_le_perturbation`: `Q` is bounded below on `int 𝕏`.
* `exists_le_choice`: payoffs in a bounded set have choices in a compact subset of `int 𝕏`.
* `continuous_choice`: the choice function is continuous.
* `choice_add_const`: adding a constant to every payoff does not change the choice.
* `fderiv_choice_apply`: the first-order condition `DQ(C(p)) v = v ⬝ᵥ p` for `∑ i, v i = 0`.
* `strictMono_dotProduct_choice`: for a nonconstant vector `β`, `q ↦ β ⬝ᵥ C(q β + p₀)` is strictly
  increasing; `dotProduct_choice_bounds` bounds `β ⬝ᵥ C(q β + p₀)` against `β ⬝ᵥ z` for
  `z ∈ int 𝕏`, up to `K / |q|`.
* `storage_nonneg`, `storage_eq_zero_iff`, `storage_le`, `hasDerivWithinAt_storage`: the
  `δ`-storage function `S(x, p) = (C(p) ⬝ᵥ p - Q(C(p))) - (x ⬝ᵥ p - Q x)` of the perturbed best
  response dynamics `ẋ = C(p) - x`; `exists_le_storage`: for bounded payoffs, `S(x, p)` is
  bounded below by a positive constant at states away from the boundary and from `C(p)`.

Moreover:

* `isAdmissiblePerturbation_entropy`, `choice_entropy`: for `μ > 0` the entropy perturbation
  `Q z = μ ∑ zᵢ log zᵢ` is admissible, and its choice, the logit rule, is the softmax of `p / μ`;
  `hasDerivAt_dotProduct_softmax` (for `μ ≠ 0`) and `exists_lipschitz_softmax` give the
  derivative and a local Lipschitz bound of the softmax choice along a ramp `q ↦ q β + p₀`.
* `exists_mem_simplexInterior_lt_dotProduct`: `b < v ⬝ᵥ z` for some `z ∈ int 𝕏` when `b < v j`
  for some `j`.

## References

* S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best
  response dynamics*, IEEE Transactions on Automatic Control 70 (2025), 6036–6049;
  arXiv:2401.15475 (version 3), Section 1.2 (equations (3)–(7) and footnote 1), Section 3
  (equations (8)–(10)) and Appendix B (Lemma 1 and equations (24)–(26)).
* J. Hofbauer and W. H. Sandholm, *On the global convergence of stochastic fictitious play*,
  Econometrica 70 (2002), 2265–2294 (cited by the first reference for the existence and
  uniqueness of the maximizer).
-/

@[expose] public section

open Set Filter Finset
open scoped Topology

namespace MathlibExt.GameTheory.PerturbedBestResponse

variable {ι : Type*} [Fintype ι]

/-- **Relative interior of the probability simplex.** The points `z : ι → ℝ` with every
coordinate positive and coordinates summing to `1`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.1
(the simplex `𝕏`) and Section 1.2 (its interior `int(𝕏)`, the domain of the perturbation). -/
def simplexInterior (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ ∑ i, z i = 1}

/-- **Gradient of a payoff perturbation along the probability simplex.** For
`Q : (ι → ℝ) → ℝ` and a point `z`, the vector of partial derivatives
`∂Q/∂zᵢ (z) = fderiv ℝ Q z (Pi.single i 1)` minus the mean of its entries: its orthogonal
projection onto the tangent space `{v | ∑ i, v i = 0}` of the simplex. Where `Q` is not
differentiable, Lean's `fderiv` is `0`, and so is this vector.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
condition (7b), which uses the gradient `∇Q` of the perturbation `Q : int(𝕏) → ℝ`; reading it
as the gradient along the simplex (the projection onto the tangent space) is not stated in the
cited source. -/
noncomputable def simplexGradient [DecidableEq ι] (Q : (ι → ℝ) → ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i => fderiv ℝ Q z (Pi.single i 1) - (∑ j, fderiv ℝ Q z (Pi.single j 1)) / Fintype.card ι

/-- **Admissible payoff perturbation.** A function `Q : (ι → ℝ) → ℝ` that is `C²` on a
neighbourhood of every point of the relative interior `int 𝕏` of the simplex
(`simplexInterior`), strictly convex on `int 𝕏`, and steep: the gradient of `Q` along the simplex
(`simplexGradient`) has norm tending to `∞` as the smallest coordinate of `z ∈ int 𝕏` tends to
`0`, i.e. for every `M` there is `ε > 0` with `M ≤ ‖simplexGradient Q z‖` whenever some
coordinate of `z ∈ int 𝕏` is below `ε`. Vectors carry the sup norm; any norm gives the same
condition. Only the values of `Q` near `int 𝕏` matter.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
the admissible payoff perturbation `Q : int(𝕏) → ℝ`, twice continuously differentiable, with
conditions (7a) (a positive definite Hessian on the tangent space of `𝕏`) and (7b) (steepness).
Asking for strict convexity on `int 𝕏` in place of (7a), and reading the gradient in (7b) along
the simplex, is not stated in the cited source. -/
structure IsAdmissiblePerturbation [DecidableEq ι] (Q : (ι → ℝ) → ℝ) : Prop where
  /-- `Q` is twice continuously differentiable near each point of `int 𝕏`. -/
  contDiffAt : ∀ z ∈ simplexInterior ι, ContDiffAt ℝ 2 Q z
  /-- `Q` is strictly convex on `int 𝕏`. -/
  strictConvexOn : StrictConvexOn ℝ (simplexInterior ι) Q
  /-- The gradient of `Q` along the simplex blows up at the boundary of the simplex. -/
  steep : ∀ M : ℝ, ∃ ε > 0, ∀ z ∈ simplexInterior ι, (∃ i, z i < ε) →
    M ≤ ‖simplexGradient Q z‖

open Classical in
/-- **Perturbed best response choice function.** For a perturbation `Q` and a payoff vector `p`,
`choice Q p` is a point `y` of the relative interior `int 𝕏` of the simplex maximizing the
perturbed payoff `z ↦ z ⬝ᵥ p - Q z` over `int 𝕏`, chosen with `Classical.choose`, when such a
point exists, and `0` otherwise.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
equation (5). The value `0` when no maximizer exists is a convention not stated in the cited
source. -/
noncomputable def choice (Q : (ι → ℝ) → ℝ) (p : ι → ℝ) : ι → ℝ :=
  if h : ∃ y ∈ simplexInterior ι, ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ y ⬝ᵥ p - Q y then
    h.choose else 0

/-- **`δ`-storage function of the perturbed best response dynamics.** For a perturbation `Q`, a
population state `x` and a payoff vector `p`,
`S(x, p) = (C(p) ⬝ᵥ p - Q(C(p))) - (x ⬝ᵥ p - Q x)`, where `C = choice Q` is the perturbed best
response choice function.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 3,
equation (9), which writes the first term as `max_{z ∈ int(𝕏)} (z' p - Q(z))`. -/
noncomputable def storage (Q : (ι → ℝ) → ℝ) (x p : ι → ℝ) : ℝ :=
  (choice Q p ⬝ᵥ p - Q (choice Q p)) - (x ⬝ᵥ p - Q x)

/-! ### The simplex -/

theorem convex_simplexInterior : Convex ℝ (simplexInterior ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy.1 i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    linarith

/-- **A point of the open simplex with a large mean.** If `b < v j` for some vector `v : ι → ℝ`
and some `j`, then `b < v ⬝ᵥ z` for some `z` in the relative interior of the simplex.

Source: derived here; not stated in the cited source. -/
theorem exists_mem_simplexInterior_lt_dotProduct [Nonempty ι] (v : ι → ℝ)
    {b : ℝ} {j : ι} (hb : b < v j) : ∃ z ∈ simplexInterior ι, b < v ⬝ᵥ z := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (∑ i, v i) / Fintype.card ι
  set s : ℝ := min (1 / 2) ((v j - b) / (2 * (|v j| + |m| + 1))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ≤ (v j - b) / (2 * (|v j| + |m| + 1)) := min_le_right _ _
  set z : ι → ℝ := fun i => (1 - s) * (if i = j then 1 else 0) + s / Fintype.card ι with hz
  refine ⟨z, ⟨fun i => ?_, ?_⟩, ?_⟩
  · simp only [hz]
    have : 0 ≤ (1 - s) * (if i = j then (1 : ℝ) else 0) := by
      apply mul_nonneg (by linarith); split_ifs <;> norm_num
    have : 0 < s / Fintype.card ι := div_pos hs0 hn
    linarith
  · simp only [hz, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · have hdot : v ⬝ᵥ z = (1 - s) * v j + s * m := by
      simp only [hz, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, m]
      rw [← Finset.sum_mul]
      ring_nf
    rw [hdot]
    have h1 : s * (|v j| + |m| + 1) ≤ (v j - b) / 2 := by
      calc s * (|v j| + |m| + 1) ≤ (v j - b) / (2 * (|v j| + |m| + 1)) * (|v j| + |m| + 1) := by
            gcongr
        _ = (v j - b) / 2 := by field_simp
    have h2 : -(s * (|v j| + |m|)) ≤ s * (m - v j) := by
      have h3 : |m - v j| ≤ |v j| + |m| := by
        rw [abs_sub_comm]; exact (abs_sub _ _)
      have := neg_abs_le (m - v j)
      nlinarith
    nlinarith

-- The compact pieces `{z | ∀ i, ε ≤ z i, ∑ z = 1}` of the simplex (any real `ε`).
private def core (ε : ℝ) : Set (ι → ℝ) := {z | (∀ i, ε ≤ z i) ∧ ∑ i, z i = 1}

private theorem core_subset {ε : ℝ} (hε : 0 < ε) : core (ι := ι) ε ⊆ simplexInterior ι :=
  fun _ hz => ⟨fun i => hε.trans_le (hz.1 i), hz.2⟩

-- A coordinate of a nonnegative vector summing to one is at most one.
private theorem le_one_of_sum {z : ι → ℝ} (h0 : ∀ i, 0 ≤ z i) (h1 : ∑ i, z i = 1) (i : ι) :
    z i ≤ 1 := by
  rw [← h1]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

private theorem isCompact_core {ε : ℝ} (hε : 0 ≤ ε) : IsCompact (core (ι := ι) ε) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {z : ι → ℝ | ∀ i, ε ≤ z i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {z : ι → ℝ | ∑ i, z i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h0 : 0 ≤ z i := hε.trans (hz.1 i)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact le_one_of_sum (fun j => hε.trans (hz.1 j)) hz.2 i

-- The barycentre of the simplex.
private noncomputable def bary : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

private theorem card_pos' [Nonempty ι] : (0 : ℝ) < Fintype.card ι := by
  exact_mod_cast Fintype.card_pos

private theorem sum_bary [Nonempty ι] : ∑ i, bary (ι := ι) i = 1 := by
  simp [bary, card_pos'.ne']

private theorem bary_mem_core [Nonempty ι] {ε : ℝ} (hε : ε ≤ (Fintype.card ι : ℝ)⁻¹) :
    bary (ι := ι) ∈ core ε :=
  ⟨fun _ => hε, sum_bary⟩

-- `|v ⬝ᵥ w| ≤ card ι * ‖v‖ * ‖w‖` for the sup norm.
private theorem abs_dotProduct_le (v w : ι → ℝ) :
    |v ⬝ᵥ w| ≤ Fintype.card ι * ‖v‖ * ‖w‖ := by
  calc |v ⬝ᵥ w| = |∑ i, v i * w i| := rfl
    _ ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖v‖ * ‖w‖ := by
        gcongr with i
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (abs_nonneg _)
          (norm_nonneg _)
    _ = Fintype.card ι * ‖v‖ * ‖w‖ := by simp [mul_assoc]

-- Two points with coordinates in `[0, 1]` are at sup distance at most `1`.
private theorem norm_sub_le_one {z w : ι → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) : ‖z - w‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hz0 i, hz1 i, hw0 i, hw1 i]

private theorem mem_bounds {z : ι → ℝ} (hz : z ∈ simplexInterior ι) :
    (∀ i, 0 ≤ z i) ∧ ∀ i, z i ≤ 1 :=
  ⟨fun i => (hz.1 i).le, le_one_of_sum (fun i => (hz.1 i).le) hz.2⟩

private theorem bary_bounds [Nonempty ι] : (∀ i, 0 ≤ bary (ι := ι) i) ∧ ∀ i, bary (ι := ι) i ≤ 1 :=
  ⟨fun _ => inv_nonneg.mpr card_pos'.le, fun _ => inv_le_one_of_one_le₀ (by
    exact_mod_cast Fintype.card_pos)⟩

-- A continuous linear functional on `ι → ℝ` in coordinates.
private theorem clm_apply_eq_sum [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-! ### Existence and uniqueness of the maximizer -/

section Admissible

variable [DecidableEq ι] [Nonempty ι] {Q : (ι → ℝ) → ℝ}

omit [Nonempty ι] in
private theorem hasFDerivAt_of (hQ : IsAdmissiblePerturbation Q) {z : ι → ℝ}
    (hz : z ∈ simplexInterior ι) : HasFDerivAt Q (fderiv ℝ Q z) z :=
  ((hQ.contDiffAt z hz).differentiableAt (by norm_num)).hasFDerivAt

omit [Nonempty ι] in
private theorem continuousOn_of (hQ : IsAdmissiblePerturbation Q) :
    ContinuousOn Q (simplexInterior ι) :=
  fun z hz => (hQ.contDiffAt z hz).continuousAt.continuousWithinAt

omit [Nonempty ι] in
-- The gradient inequality of the convex function `Q` at a point of `int 𝕏`.
private theorem grad_ineq (hQ : IsAdmissiblePerturbation Q) {z w : ι → ℝ}
    (hz : z ∈ simplexInterior ι) (hw : w ∈ simplexInterior ι) :
    Q z + fderiv ℝ Q z (w - z) ≤ Q w :=
  MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn
    hQ.strictConvexOn.convexOn hz hw (hasFDerivAt_of hQ hz)

-- A tangent direction of sup norm at most one along which `L` reaches the sup norm of its
-- projected coordinate vector.
private theorem exists_dir (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ v : ι → ℝ, ∑ i, v i = 0 ∧ ‖v‖ ≤ 1 ∧
      ‖(fun i => L (Pi.single i 1) - (∑ j, L (Pi.single j 1)) / Fintype.card ι)‖ ≤ L v := by
  set g : ι → ℝ := fun i => L (Pi.single i 1) - (∑ j, L (Pi.single j 1)) / Fintype.card ι
    with hg
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ (fun i => |g i|) univ_nonempty
  have hgk : ‖g‖ ≤ |g k| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact hk i (Finset.mem_univ i)
  have hn := card_pos' (ι := ι)
  set s : ℝ := if 0 ≤ g k then 1 else -1 with hs
  have hs1 : |s| = 1 := by rw [hs]; split_ifs <;> simp
  refine ⟨s • (Pi.single k 1 - bary), ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_bary]
    simp
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, hs1, one_mul, Pi.sub_apply]
    have hb0 : 0 < bary (ι := ι) i := inv_pos.mpr hn
    have hb1 : bary (ι := ι) i ≤ 1 := bary_bounds.2 i
    rw [abs_le]
    by_cases hik : i = k
    · subst hik; simp only [Pi.single_eq_same]; constructor <;> linarith
    · rw [Pi.single_eq_of_ne hik]; constructor <;> linarith
  · have hLb : L bary = (∑ j, L (Pi.single j 1)) / Fintype.card ι := by
      rw [clm_apply_eq_sum L bary]
      simp only [bary, ← Finset.mul_sum]
      field_simp
    have hval : L (s • (Pi.single k 1 - bary)) = |g k| := by
      rw [map_smul, map_sub, hLb, smul_eq_mul]
      have : L (Pi.single k 1) - (∑ j, L (Pi.single j 1)) / Fintype.card ι = g k := rfl
      rw [this, hs]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]; ring
    rw [hval]
    exact hgk

-- The basic estimate: moving towards the barycentre decreases `Q` at a rate that grows with the
-- gradient along the simplex.
private theorem exists_fderiv_bary_sub_le (hQ : IsAdmissiblePerturbation Q) :
    ∃ C : ℝ, ∀ z ∈ simplexInterior ι,
      fderiv ℝ Q z (bary - z) ≤ C - (2 * Fintype.card ι : ℝ)⁻¹ * ‖simplexGradient Q z‖ := by
  have hn := card_pos' (ι := ι)
  set δ₀ : ℝ := (2 * Fintype.card ι : ℝ)⁻¹ with hδ₀
  have hδ₀pos : 0 < δ₀ := by positivity
  have hδ₀le : δ₀ ≤ (Fintype.card ι : ℝ)⁻¹ := by
    rw [hδ₀]; apply inv_anti₀ hn; linarith
  -- an upper bound of `Q` on the compact piece `core δ₀`
  have hcore : core (ι := ι) δ₀ ⊆ simplexInterior ι := core_subset hδ₀pos
  obtain ⟨w₀, -, hw₀⟩ := (isCompact_core hδ₀pos.le).exists_isMaxOn
    ⟨bary, bary_mem_core hδ₀le⟩ ((continuousOn_of hQ).mono hcore)
  -- a lower bound of `Q` on `int 𝕏`
  have hbary : bary (ι := ι) ∈ simplexInterior ι :=
    core_subset (inv_pos.mpr hn) (bary_mem_core le_rfl)
  set m : ℝ := Q bary - ‖fderiv ℝ Q bary‖ with hm
  have hlow : ∀ z ∈ simplexInterior ι, m ≤ Q z := by
    intro z hz
    have h1 := grad_ineq hQ hbary hz
    have h2 : |fderiv ℝ Q bary (z - bary)| ≤ ‖fderiv ℝ Q bary‖ := by
      have := (fderiv ℝ Q bary).le_opNorm (z - bary)
      have h3 : ‖z - bary‖ ≤ 1 := norm_sub_le_one (mem_bounds hz).1 (mem_bounds hz).2
        bary_bounds.1 bary_bounds.2
      rw [← Real.norm_eq_abs]
      calc _ ≤ _ := this
        _ ≤ ‖fderiv ℝ Q bary‖ * 1 := by gcongr
        _ = _ := mul_one _
    rw [hm]
    linarith [neg_abs_le (fderiv ℝ Q bary (z - bary))]
  refine ⟨Q w₀ - m, fun z hz => ?_⟩
  obtain ⟨v, hv0, hv1, hvL⟩ := exists_dir (fderiv ℝ Q z)
  set w : ι → ℝ := bary + δ₀ • v with hw
  have hwcore : w ∈ core δ₀ := by
    refine ⟨fun i => ?_, ?_⟩
    · have hvi : |v i| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm v i).trans hv1
      have : -1 ≤ v i := (abs_le.mp hvi).1
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bary]
      have : (Fintype.card ι : ℝ)⁻¹ = 2 * δ₀ := by rw [hδ₀]; field_simp
      nlinarith
    · simp [hw, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bary, hv0]
  have hwint := hcore hwcore
  have h1 := grad_ineq hQ hz hwint
  have hsplit : fderiv ℝ Q z (w - z) = fderiv ℝ Q z (bary - z) + δ₀ * fderiv ℝ Q z v := by
    rw [show w - z = (bary - z) + δ₀ • v by rw [hw]; abel, map_add, map_smul, smul_eq_mul]
  have hQw : Q w ≤ Q w₀ := hw₀ hwcore
  have hlz := hlow z hz
  have hg : simplexGradient Q z =
      fun i => fderiv ℝ Q z (Pi.single i 1) -
        (∑ j, fderiv ℝ Q z (Pi.single j 1)) / Fintype.card ι := rfl
  rw [hg]
  nlinarith

-- Pulling inward: for payoffs in a bounded set, every point of `int 𝕏` is beaten by a point of a
-- fixed compact piece of `int 𝕏`.
private theorem exists_core_ge (hQ : IsAdmissiblePerturbation Q) (P : ℝ) :
    ∃ ε > 0, ε ≤ (Fintype.card ι : ℝ)⁻¹ ∧ ∀ p : ι → ℝ, ‖p‖ ≤ P → ∀ z ∈ simplexInterior ι,
      ∃ w ∈ core ε, z ⬝ᵥ p - Q z ≤ w ⬝ᵥ p - Q w := by
  have hn := card_pos' (ι := ι)
  obtain ⟨C, hC⟩ := exists_fderiv_bary_sub_le hQ
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  obtain ⟨ε₁, hε₁, hsteep⟩ := hQ.steep ((C + n * |P| + 1) * (2 * n))
  set ε : ℝ := min (ε₁ / 2) (4 * n)⁻¹ with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεle₁ : ε ≤ ε₁ / 2 := min_le_left _ _
  have hεle₂ : ε ≤ (4 * n)⁻¹ := min_le_right _ _
  have h4n : (4 * n)⁻¹ ≤ n⁻¹ := inv_anti₀ hn (by linarith)
  refine ⟨ε, hεpos, hεle₂.trans h4n, fun p hp z hz => ?_⟩
  by_cases hzc : z ∈ core ε
  · exact ⟨z, hzc, le_rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, z k < ε := by
    by_contra h
    push Not at h
    exact hzc ⟨h, hz.2⟩
  set τ : ℝ := n * ε with hτ
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ 1 / 4 := by
    rw [hτ]
    calc n * ε ≤ n * (4 * n)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp
  have h1τ : 0 < 1 - τ := by linarith
  set w : ι → ℝ := z + τ • (bary - z) with hw
  have hwi : ∀ i, w i = (1 - τ) * z i + τ * n⁻¹ := by
    intro i; simp only [hw, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bary]; ring
  have hτn : τ * n⁻¹ = ε := by rw [hτ]; field_simp
  have hwcore : w ∈ core ε := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hwi, hτn]
      have := hz.1 i
      have : 0 ≤ (1 - τ) * z i := mul_nonneg (by linarith) this.le
      linarith
    · simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Pi.sub_apply, Finset.sum_sub_distrib, sum_bary, hz.2]
      ring
  have hwint : w ∈ simplexInterior ι := core_subset hεpos hwcore
  have hwk : w k < ε₁ := by
    rw [hwi, hτn]
    have : (1 - τ) * z k ≤ z k := by
      have := (hz.1 k).le
      nlinarith
    linarith
  have hgw := hsteep w hwint ⟨k, hwk⟩
  have hCw := hC w hwint
  -- `D Q(w) (b - w) ≤ -(n |P| + 1)`
  have hdir : fderiv ℝ Q w (bary - w) ≤ -(n * |P| + 1) := by
    have : (2 * n)⁻¹ * ((C + n * |P| + 1) * (2 * n)) = C + n * |P| + 1 := by field_simp
    have h2 : (2 * n)⁻¹ * ((C + n * |P| + 1) * (2 * n)) ≤ (2 * n)⁻¹ * ‖simplexGradient Q w‖ :=
      mul_le_mul_of_nonneg_left hgw (by positivity)
    linarith
  -- `b - w = (1 - τ) (b - z)` and `z - w = -τ (b - z)`
  set d : ι → ℝ := bary - z with hd
  have hbw : bary - w = (1 - τ) • d := by rw [hw, hd]; module
  have hzw : z - w = (-τ) • d := by rw [hw, hd]; module
  rw [hbw, map_smul, smul_eq_mul] at hdir
  have hgi := grad_ineq hQ hwint hz
  rw [hzw, map_smul, smul_eq_mul] at hgi
  -- `|d ⬝ᵥ p| ≤ n |P|`
  have hdp : |d ⬝ᵥ p| ≤ n * |P| := by
    have h1 := abs_dotProduct_le d p
    have h2 : ‖d‖ ≤ 1 := norm_sub_le_one bary_bounds.1 bary_bounds.2 (mem_bounds hz).1
      (mem_bounds hz).2
    have h3 : ‖p‖ ≤ |P| := hp.trans (le_abs_self P)
    calc |d ⬝ᵥ p| ≤ n * ‖d‖ * ‖p‖ := h1
      _ ≤ n * 1 * |P| := by gcongr
      _ = n * |P| := by ring
  have hzp : z ⬝ᵥ p = w ⬝ᵥ p + (-τ) * (d ⬝ᵥ p) := by
    rw [show z = w + (-τ) • d by rw [← hzw]; abel, add_dotProduct, smul_dotProduct, smul_eq_mul]
  refine ⟨w, hwcore, ?_⟩
  rw [hzp]
  have hFd : fderiv ℝ Q w d ≤ -(n * |P| + 1) := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos h1τ (show 0 < fderiv ℝ Q w d + (n * |P| + 1) by linarith),
      mul_nonneg hτpos.le (show 0 ≤ n * |P| + 1 by positivity)]
  have hdp' : 0 < d ⬝ᵥ p - fderiv ℝ Q w d := by linarith [neg_abs_le (d ⬝ᵥ p)]
  nlinarith [mul_pos hτpos hdp']

-- A maximizer exists, in a compact piece depending only on a bound on the payoff.
private theorem exists_max_mem_core (hQ : IsAdmissiblePerturbation Q) (P : ℝ) :
    ∃ ε > 0, ∀ p : ι → ℝ, ‖p‖ ≤ P → ∃ y ∈ core ε,
      ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ y ⬝ᵥ p - Q y := by
  obtain ⟨ε, hε, hεle, hpull⟩ := exists_core_ge hQ P
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hcont : ContinuousOn (fun z : ι → ℝ => z ⬝ᵥ p - Q z) (core ε) := by
    refine ContinuousOn.sub ?_ ((continuousOn_of hQ).mono (core_subset hε))
    exact (continuous_id.dotProduct continuous_const).continuousOn
  obtain ⟨y, hy, hymax⟩ := (isCompact_core hε.le).exists_isMaxOn ⟨bary, bary_mem_core hεle⟩ hcont
  refine ⟨y, hy, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hpull p hp z hz
  exact hzw.trans (hymax hw)

-- Uniqueness of the maximizer, from strict convexity.
omit [Nonempty ι] in
private theorem eq_of_isMax (hQ : IsAdmissiblePerturbation Q) {p y y' : ι → ℝ}
    (hy : y ∈ simplexInterior ι) (hy' : y' ∈ simplexInterior ι)
    (hmax : ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ y ⬝ᵥ p - Q y)
    (hmax' : ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ y' ⬝ᵥ p - Q y') : y = y' := by
  by_contra hne
  have hs := hQ.strictConvexOn.2 hy hy' hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' ∈ simplexInterior ι :=
    convex_simplexInterior hy hy' (by norm_num) (by norm_num) (by norm_num)
  have h1 := hmax _ hm
  have h2 := hmax y' hy'
  have h3 := hmax' y hy
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  simp only [smul_eq_mul] at hs
  linarith

/-- **Admissible perturbations are bounded below on the simplex.** For an admissible
perturbation `Q` there is `m` with `m ≤ Q z` for every `z` in the relative interior of the
simplex.

Source: not stated in the cited source (S. Park, J. Certório, N. C. Martins and R. J. La,
*Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control
70 (2025); arXiv:2401.15475); derived here from the convexity of `Q`. -/
theorem exists_forall_le_perturbation (hQ : IsAdmissiblePerturbation Q) :
    ∃ m : ℝ, ∀ z ∈ simplexInterior ι, m ≤ Q z := by
  have hn := card_pos' (ι := ι)
  have hbary : bary (ι := ι) ∈ simplexInterior ι :=
    core_subset (inv_pos.mpr hn) (bary_mem_core le_rfl)
  refine ⟨Q bary - ‖fderiv ℝ Q bary‖, fun w hw => ?_⟩
  have h1 := grad_ineq hQ hbary hw
  have h3 : ‖w - bary‖ ≤ 1 := norm_sub_le_one (mem_bounds hw).1 (mem_bounds hw).2
    bary_bounds.1 bary_bounds.2
  have h2 := (fderiv ℝ Q bary).le_opNorm (w - bary)
  have h4 : ‖fderiv ℝ Q bary‖ * ‖w - bary‖ ≤ ‖fderiv ℝ Q bary‖ :=
    mul_le_of_le_one_right (norm_nonneg _) h3
  rw [Real.norm_eq_abs] at h2
  linarith [neg_abs_le (fderiv ℝ Q bary (w - bary))]

/-- **Perturbed best responses are well defined.** For an admissible perturbation `Q` and every
payoff vector `p`, the choice `choice Q p` lies in the relative interior of the simplex and
maximizes the perturbed payoff `z ↦ z ⬝ᵥ p - Q z` over it.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
footnote 1 (the maximization (5) admits a unique solution, citing Hofbauer and Sandholm (2002)),
stated there for perturbations satisfying (7a) in place of strict convexity. -/
theorem choice_spec (hQ : IsAdmissiblePerturbation Q) (p : ι → ℝ) :
    choice Q p ∈ simplexInterior ι ∧
      ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ choice Q p ⬝ᵥ p - Q (choice Q p) := by
  obtain ⟨ε, hε, hex⟩ := exists_max_mem_core hQ ‖p‖
  obtain ⟨y, hy, hymax⟩ := hex p le_rfl
  have h : ∃ y ∈ simplexInterior ι, ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ y ⬝ᵥ p - Q y :=
    ⟨y, core_subset hε hy, hymax⟩
  rw [choice, dite_eq_left h]
  exact h.choose_spec

/-- **Perturbed best responses are unique.** For an admissible perturbation `Q`, every point of
the relative interior of the simplex that maximizes `z ↦ z ⬝ᵥ p - Q z` over it is `choice Q p`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
footnote 1 (the maximization (5) admits a unique solution, citing Hofbauer and Sandholm (2002)),
stated there for perturbations satisfying (7a) in place of strict convexity. -/
theorem eq_choice (hQ : IsAdmissiblePerturbation Q) {p y : ι → ℝ} (hy : y ∈ simplexInterior ι)
    (hmax : ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ y ⬝ᵥ p - Q y) : y = choice Q p :=
  eq_of_isMax hQ hy (choice_spec hQ p).1 hmax (choice_spec hQ p).2

/-- **Bounded payoffs have choices away from the boundary.** For an admissible perturbation `Q`
and a bound `P`, there is `ε > 0` such that every coordinate of `choice Q p` is at least `ε`
whenever `‖p‖ ≤ P` (sup norm).

Source: not stated in the cited source (S. Park, J. Certório, N. C. Martins and R. J. La,
*Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control
70 (2025); arXiv:2401.15475); derived here from the steepness condition (7b). -/
theorem exists_le_choice (hQ : IsAdmissiblePerturbation Q) (P : ℝ) :
    ∃ ε > 0, ∀ p : ι → ℝ, ‖p‖ ≤ P → ∀ i, ε ≤ choice Q p i := by
  obtain ⟨ε, hε, hex⟩ := exists_max_mem_core hQ P
  refine ⟨ε, hε, fun p hp i => ?_⟩
  obtain ⟨y, hy, hymax⟩ := hex p hp
  rw [← eq_choice hQ (core_subset hε hy) hymax]
  exact hy.1 i

/-- **The perturbed best response choice function is continuous.** For an admissible
perturbation `Q`, `p ↦ choice Q p` is continuous.

Source: not stated in the cited source (S. Park, J. Certório, N. C. Martins and R. J. La,
*Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control
70 (2025); arXiv:2401.15475), which uses it in Appendix B; derived here. -/
theorem continuous_choice (hQ : IsAdmissiblePerturbation Q) : Continuous (choice Q) := by
  refine continuous_iff_seqContinuous.2 fun u p hu => ?_
  obtain ⟨ε, hε, hbd⟩ := exists_max_mem_core hQ (‖p‖ + 1)
  have hev : ∀ᶠ k in atTop, ‖u k‖ ≤ ‖p‖ + 1 := by
    have := (continuous_norm.tendsto p).comp hu
    exact this.eventually (eventually_le_nhds (by linarith))
  have hmem : ∀ᶠ k in atTop, choice Q (u k) ∈ core ε := by
    filter_upwards [hev] with k hk
    obtain ⟨y, hy, hymax⟩ := hbd (u k) hk
    rw [← eq_choice hQ (core_subset hε hy) hymax]
    exact hy
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hfreq : ∃ᶠ k in atTop, (choice Q ∘ u) (ns k) ∈ core ε :=
    (hns.eventually hmem).frequently
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_core hε.le).tendsto_subseq' hfreq
  refine ⟨φ, ?_⟩
  have hu' : Tendsto (fun k => u (ns (φ k))) atTop (𝓝 p) :=
    hu.comp (hns.comp hφ.tendsto_atTop)
  have haint : a ∈ simplexInterior ι := core_subset hε ha
  have hQa : Tendsto (fun k => Q ((choice Q ∘ u) (ns (φ k)))) atTop (𝓝 (Q a)) :=
    (hQ.contDiffAt a haint).continuousAt.tendsto.comp hlim
  have hdot : ∀ {v : ℕ → ι → ℝ} {v₀ : ι → ℝ}, Tendsto v atTop (𝓝 v₀) →
      ∀ {w : ℕ → ι → ℝ} {w₀ : ι → ℝ}, Tendsto w atTop (𝓝 w₀) →
        Tendsto (fun k => v k ⬝ᵥ w k) atTop (𝓝 (v₀ ⬝ᵥ w₀)) := by
    intro v v₀ hv w w₀ hw
    have hc : Continuous fun x : (ι → ℝ) × (ι → ℝ) => x.1 ⬝ᵥ x.2 :=
      continuous_fst.dotProduct continuous_snd
    exact (hc.tendsto (v₀, w₀)).comp (hv.prodMk_nhds hw)
  have hamax : ∀ z ∈ simplexInterior ι, z ⬝ᵥ p - Q z ≤ a ⬝ᵥ p - Q a := by
    intro z hz
    have hle : ∀ k, z ⬝ᵥ u (ns (φ k)) - Q z ≤
        (choice Q ∘ u) (ns (φ k)) ⬝ᵥ u (ns (φ k)) - Q ((choice Q ∘ u) (ns (φ k))) :=
      fun k => (choice_spec hQ _).2 z hz
    exact le_of_tendsto_of_tendsto' ((hdot tendsto_const_nhds hu').sub_const _)
      ((hdot hlim hu').sub hQa) hle
  rw [eq_choice hQ haint hamax] at hlim
  exact hlim

/-- **Choices ignore a common shift of payoffs.** For an admissible perturbation `Q`, adding the
same constant `c` to every payoff does not change the choice.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Remark 1
(adding an equal value to each entry of the payoff vector does not affect the results). -/
theorem choice_add_const (hQ : IsAdmissiblePerturbation Q) (p : ι → ℝ) (c : ℝ) :
    choice Q (fun i => p i + c) = choice Q p := by
  have hshift : ∀ z ∈ simplexInterior ι, z ⬝ᵥ (fun i => p i + c) = z ⬝ᵥ p + c := by
    intro z hz
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz.2, one_mul]
  refine (eq_choice hQ (choice_spec hQ p).1 fun z hz => ?_).symm
  rw [hshift z hz, hshift _ (choice_spec hQ p).1]
  linarith [(choice_spec hQ p).2 z hz]

/-- **First-order condition for perturbed best responses.** For an admissible perturbation `Q`,
a payoff vector `p` and a tangent vector `v` of the simplex (`∑ i, v i = 0`),
`DQ(C(p)) v = v ⬝ᵥ p`, where `C(p) = choice Q p`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B,
equation (23) (`z̃' ∇Q(y) = z̃' r` for the maximizer `y` and tangent `z̃`, citing Hofbauer and
Sandholm (2002)). -/
theorem fderiv_choice_apply (hQ : IsAdmissiblePerturbation Q) (p : ι → ℝ) {v : ι → ℝ}
    (hv : ∑ i, v i = 0) : fderiv ℝ Q (choice Q p) v = v ⬝ᵥ p := by
  obtain ⟨hy, hmax⟩ := choice_spec hQ p
  set y := choice Q p
  -- along `s ↦ y + s v` the perturbed payoff has a local maximum at `s = 0`
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, y + s • v ∈ simplexInterior ι := by
    have hpos : ∀ i, ∀ᶠ s : ℝ in 𝓝 0, 0 < y i + s * v i := by
      intro i
      have hc : Continuous fun s : ℝ => y i + s * v i := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.eventually (lt_mem_nhds (hy.1 i))
    filter_upwards [Filter.eventually_all.2 hpos] with s hs
    refine ⟨fun i => by simpa using hs i, ?_⟩
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy.2, hv]
  have hloc : IsLocalMax (fun s : ℝ => (y + s • v) ⬝ᵥ p - Q (y + s • v)) 0 := by
    filter_upwards [hnear] with s hs
    simpa using hmax _ hs
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hQd : HasDerivAt (fun s : ℝ => Q (y + s • v)) (fderiv ℝ Q y v) 0 := by
    have hF : HasFDerivAt Q (fderiv ℝ Q y) (y + (0 : ℝ) • v) := by
      simpa using hasFDerivAt_of hQ hy
    exact hF.comp_hasDerivAt 0 hline
  have hdot : HasDerivAt (fun s : ℝ => (y + s • v) ⬝ᵥ p) (v ⬝ᵥ p) 0 := by
    have : (fun s : ℝ => (y + s • v) ⬝ᵥ p) = fun s => y ⬝ᵥ p + s * (v ⬝ᵥ p) := by
      ext s; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v ⬝ᵥ p)).const_add (y ⬝ᵥ p)
  have := hloc.hasDerivAt_eq_zero (hdot.sub hQd)
  linarith

/-- **Monotonicity of perturbed best responses along a direction.** For an admissible
perturbation `Q`, a vector `β` with two different entries and any `p₀`, the map
`q ↦ β ⬝ᵥ choice Q (q • β + p₀)` is strictly increasing.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B,
Lemma 1, stated there for the strictly increasing transmission vector `β⃗` and for
`p₀ = r̄ - c̃(Ī)`. -/
theorem strictMono_dotProduct_choice (hQ : IsAdmissiblePerturbation Q) {β : ι → ℝ}
    (hβ : ∃ i j, β i ≠ β j) (p₀ : ι → ℝ) :
    StrictMono fun q : ℝ => β ⬝ᵥ choice Q (q • β + p₀) := by
  intro q q' hqq'
  set y := choice Q (q • β + p₀)
  set y' := choice Q (q' • β + p₀)
  obtain ⟨hy, hymax⟩ := choice_spec hQ (q • β + p₀)
  obtain ⟨hy', hymax'⟩ := choice_spec hQ (q' • β + p₀)
  have h1 := hymax y' hy'
  have h2 := hymax' y hy
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2
  have hle : β ⬝ᵥ y ≤ β ⬝ᵥ y' := by
    have : (q' - q) * (y ⬝ᵥ β - y' ⬝ᵥ β) ≤ 0 := by nlinarith
    rw [dotProduct_comm β y, dotProduct_comm β y']
    nlinarith
  change β ⬝ᵥ y < β ⬝ᵥ y'
  refine lt_of_le_of_ne hle fun heq => ?_
  -- equality forces `y' = y`, and then the first-order conditions force `β` to be constant
  have hyy' : y' = y := by
    refine eq_of_isMax hQ hy' hy (fun z hz => ?_) hymax
    have := hymax z hz
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this ⊢
    rw [dotProduct_comm β y, dotProduct_comm β y'] at heq
    nlinarith
  obtain ⟨i, j, hij⟩ := hβ
  set v : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hv : ∑ k, v k = 0 := by simp [v, Finset.sum_sub_distrib]
  have e1 := fderiv_choice_apply hQ (q • β + p₀) hv
  have e2 := fderiv_choice_apply hQ (q' • β + p₀) hv
  change fderiv ℝ Q y v = _ at e1
  change fderiv ℝ Q y' v = _ at e2
  rw [hyy', e1] at e2
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at e2
  have hvβ : v ⬝ᵥ β = β i - β j := by
    simp [v, sub_dotProduct, single_dotProduct]
  rw [hvβ] at e2
  have : (q' - q) * (β i - β j) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hij (by linarith)

/-- **Perturbed best responses track the direction of a payoff ramp.** For an admissible
perturbation `Q`, vectors `β`, `p₀` and a point `z` of the relative interior of the simplex,
there is `K` with `β ⬝ᵥ z - K / q ≤ β ⬝ᵥ choice Q (q • β + p₀)` for every `q > 0` and
`β ⬝ᵥ choice Q (q • β + p₀) ≤ β ⬝ᵥ z + K / |q|` for every `q < 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B,
the limits (22a)–(22b) in the proof of Lemma 1 (`β⃗' C(q β⃗ + r̄ - c̃(Ī))` tends to `β⃗ₙ` and `β⃗₁`
as `q → ±∞`); the explicit bounds are derived here. -/
theorem dotProduct_choice_bounds (hQ : IsAdmissiblePerturbation Q) (β p₀ : ι → ℝ) {z : ι → ℝ}
    (hz : z ∈ simplexInterior ι) :
    ∃ K : ℝ, (∀ q : ℝ, 0 < q → β ⬝ᵥ z - K / q ≤ β ⬝ᵥ choice Q (q • β + p₀)) ∧
      ∀ q : ℝ, q < 0 → β ⬝ᵥ choice Q (q • β + p₀) ≤ β ⬝ᵥ z + K / |q| := by
  have hn := card_pos' (ι := ι)
  -- a lower bound of `Q` on `int 𝕏`
  have hbary : bary (ι := ι) ∈ simplexInterior ι :=
    core_subset (inv_pos.mpr hn) (bary_mem_core le_rfl)
  set m : ℝ := Q bary - ‖fderiv ℝ Q bary‖
  have hlow : ∀ w ∈ simplexInterior ι, m ≤ Q w := by
    intro w hw
    have h1 := grad_ineq hQ hbary hw
    have h3 : ‖w - bary‖ ≤ 1 := norm_sub_le_one (mem_bounds hw).1 (mem_bounds hw).2
      bary_bounds.1 bary_bounds.2
    have h2 := (fderiv ℝ Q bary).le_opNorm (w - bary)
    have h4 : ‖fderiv ℝ Q bary‖ * ‖w - bary‖ ≤ ‖fderiv ℝ Q bary‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h3
    rw [Real.norm_eq_abs] at h2
    linarith [neg_abs_le (fderiv ℝ Q bary (w - bary))]
  set K : ℝ := Fintype.card ι * 1 * ‖p₀‖ + Q z - m
  have key : ∀ q : ℝ, q * (β ⬝ᵥ z - β ⬝ᵥ choice Q (q • β + p₀)) ≤ K := by
    intro q
    obtain ⟨hy, hymax⟩ := choice_spec hQ (q • β + p₀)
    set y := choice Q (q • β + p₀)
    have h1 := hymax z hz
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
    have h2 := abs_dotProduct_le (z - y) p₀
    have h3 : ‖z - y‖ ≤ 1 := norm_sub_le_one (mem_bounds hz).1 (mem_bounds hz).2
      (mem_bounds hy).1 (mem_bounds hy).2
    have h4 : (Fintype.card ι : ℝ) * ‖z - y‖ * ‖p₀‖ ≤ Fintype.card ι * 1 * ‖p₀‖ := by gcongr
    have h5 := hlow y hy
    rw [sub_dotProduct] at h2
    rw [dotProduct_comm β z, dotProduct_comm β y]
    have := neg_abs_le (z ⬝ᵥ p₀ - y ⬝ᵥ p₀)
    nlinarith
  refine ⟨K, fun q hq => ?_, fun q hq => ?_⟩
  · have h := key q
    have : β ⬝ᵥ z - β ⬝ᵥ choice Q (q • β + p₀) ≤ K / q := by
      rw [le_div_iff₀ hq]; linarith
    linarith
  · have := key q
    rw [abs_of_neg hq]
    have hq' : 0 < -q := by linarith
    have : (β ⬝ᵥ choice Q (q • β + p₀) - β ⬝ᵥ z) ≤ K / -q := by
      rw [le_div_iff₀ hq']; nlinarith
    linarith

/-! ### The `δ`-storage function -/

/-- **The `δ`-storage function is nonnegative.** For an admissible perturbation `Q`, a population
state `x` in the relative interior of the simplex and any payoff vector `p`, `0 ≤ S(x, p)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 3,
equation (9) (`𝒮 : 𝕏 × ℝⁿ → ℝ≥0`). -/
theorem storage_nonneg (hQ : IsAdmissiblePerturbation Q) {x : ι → ℝ}
    (hx : x ∈ simplexInterior ι) (p : ι → ℝ) : 0 ≤ storage Q x p := by
  have := (choice_spec hQ p).2 x hx
  rw [storage]
  linarith

/-- **The `δ`-storage function vanishes exactly at rest points.** For an admissible perturbation
`Q` and a population state `x` in the relative interior of the simplex, `S(x, p) = 0` if and only
if `x = choice Q p`, i.e. if and only if `x` is a rest point of `ẋ = C(p) - x`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 3
(`𝒮(x, p) = 0` if and only if `𝒱(x, p) = 0`). -/
theorem storage_eq_zero_iff (hQ : IsAdmissiblePerturbation Q) {x : ι → ℝ}
    (hx : x ∈ simplexInterior ι) (p : ι → ℝ) : storage Q x p = 0 ↔ x = choice Q p := by
  constructor
  · intro h
    refine eq_choice hQ hx fun z hz => ?_
    have := (choice_spec hQ p).2 z hz
    rw [storage] at h
    linarith
  · intro h
    rw [storage, ← h]
    ring

/-- **The `δ`-storage function ignores a common shift of payoffs.** For an admissible
perturbation `Q`, a vector `x` with coordinates summing to `1` and a constant `c`,
`S(x, p + c) = S(x, p)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Remark 1
(adding an equal value to each entry of the payoff vector does not affect the results). -/
theorem storage_add_const (hQ : IsAdmissiblePerturbation Q) {x : ι → ℝ} (hx : ∑ i, x i = 1)
    (p : ι → ℝ) (c : ℝ) : storage Q x (fun i => p i + c) = storage Q x p := by
  have hshift : ∀ z : ι → ℝ, ∑ i, z i = 1 → z ⬝ᵥ (fun i => p i + c) = z ⬝ᵥ p + c := by
    intro z hz
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz, one_mul]
  rw [storage, storage, choice_add_const hQ, hshift _ (choice_spec hQ p).1.2, hshift x hx]
  ring

/-- **Dissipation inequality of the `δ`-storage function.** For an admissible perturbation `Q`, a
population state `x` in the relative interior of the simplex and a payoff vector `p`, with
`C(p) = choice Q p`, `S(x, p) ≤ (C(p) - x) ⬝ᵥ p - DQ(x) (C(p) - x)`; the right-hand side is
`-∇ₓ𝒮(x, p) ⬝ᵥ 𝒱(x, p)` for the perturbed best response field `𝒱(x, p) = C(p) - x`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B,
equation (26). -/
theorem storage_le (hQ : IsAdmissiblePerturbation Q) {x : ι → ℝ} (hx : x ∈ simplexInterior ι)
    (p : ι → ℝ) :
    storage Q x p ≤ (choice Q p - x) ⬝ᵥ p - fderiv ℝ Q x (choice Q p - x) := by
  have := grad_ineq hQ hx (choice_spec hQ p).1
  rw [storage, sub_dotProduct]
  linarith

/-- **Derivative of the `δ`-storage function along curves.** Let `Q` be an admissible
perturbation, and let `x, p : ℝ → (ι → ℝ)` have derivatives `x'` and `p'` within a set `s` at `t`,
with `x t` in the relative interior of the simplex. Then `t ↦ S(x t, p t)` has derivative
`(C(p t) - x t) ⬝ᵥ p' + DQ(x t) x' - x' ⬝ᵥ p t` within `s` at `t`, where `C = choice Q`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 3,
which states that `𝒮` is continuously differentiable and uses its derivative in (10) and (19);
the formula (`∇ₚ𝒮(x, p) = C(p) - x` and `∇ₓ𝒮(x, p) = ∇Q(x) - p`) is derived here. -/
theorem hasDerivWithinAt_storage (hQ : IsAdmissiblePerturbation Q) {x p : ℝ → ι → ℝ}
    {x' p' : ι → ℝ} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t)
    (hp : HasDerivWithinAt p p' s t) (hxt : x t ∈ simplexInterior ι) :
    HasDerivWithinAt (fun τ => storage Q (x τ) (p τ))
      ((choice Q (p t) - x t) ⬝ᵥ p' + fderiv ℝ Q (x t) x' - x' ⬝ᵥ p t) s t := by
  -- the maximal value has derivative `C(p)` (envelope theorem)
  have henv : HasFDerivAt (fun q : ι → ℝ => choice Q q ⬝ᵥ q - Q (choice Q q))
      (Real.dotL (choice Q (p t))) (p t) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    have hcont := (continuous_choice hQ).tendsto (p t)
    have hn := card_pos' (ι := ι)
    have hball : ∀ᶠ h : ι → ℝ in 𝓝 0, ‖choice Q (p t + h) - choice Q (p t)‖ ≤ c / Fintype.card ι
        := by
      have h1 : Tendsto (fun h : ι → ℝ => p t + h) (𝓝 0) (𝓝 (p t)) :=
        (show Continuous fun h : ι → ℝ => p t + h by fun_prop).tendsto' 0 (p t) (by simp)
      have h2 := (hcont.comp h1)
      have h3 : Tendsto (fun h : ι → ℝ => choice Q (p t + h) - choice Q (p t)) (𝓝 0) (𝓝 0) := by
        simpa using h2.sub_const (choice Q (p t))
      have hcn : (0 : ℝ) < c / Fintype.card ι := div_pos hc hn
      exact (h3.norm.eventually (eventually_le_nhds (by rw [norm_zero]; exact hcn))).mono
        fun h hh => hh
    filter_upwards [hball] with h hh
    set y := choice Q (p t)
    set y' := choice Q (p t + h)
    have hl := (choice_spec hQ (p t + h)).2 y (choice_spec hQ (p t)).1
    have hu := (choice_spec hQ (p t)).2 y' (choice_spec hQ (p t + h)).1
    have hb := abs_dotProduct_le (y' - y) h
    have hb2 : (Fintype.card ι : ℝ) * ‖y' - y‖ * ‖h‖ ≤ c * ‖h‖ := by
      calc (Fintype.card ι : ℝ) * ‖y' - y‖ * ‖h‖ ≤ Fintype.card ι * (c / Fintype.card ι) * ‖h‖ := by
            gcongr
        _ = c * ‖h‖ := by field_simp
    have e1 : y' ⬝ᵥ (p t + h) = y' ⬝ᵥ p t + y' ⬝ᵥ h := dotProduct_add _ _ _
    have e2 : y ⬝ᵥ (p t + h) = y ⬝ᵥ p t + y ⬝ᵥ h := dotProduct_add _ _ _
    have e3 : (y' - y) ⬝ᵥ h = y' ⬝ᵥ h - y ⬝ᵥ h := sub_dotProduct _ _ _
    have e4 : h ⬝ᵥ y = y ⬝ᵥ h := dotProduct_comm _ _
    rw [e1, e2] at hl
    rw [e3] at hb
    have hch : 0 ≤ c * ‖h‖ := by positivity
    rw [Real.dotL_apply, Real.norm_eq_abs, e1, e4, abs_le]
    constructor <;> linarith [abs_le.mp hb]
  have hpt := henv.comp_hasDerivWithinAt t hp
  have hQx : HasDerivWithinAt (fun τ => Q (x τ)) (fderiv ℝ Q (x t) x') s t :=
    (hasFDerivAt_of hQ hxt).comp_hasDerivWithinAt t hx
  have hxp : HasDerivWithinAt (fun τ => x τ ⬝ᵥ p τ) (x' ⬝ᵥ p t + x t ⬝ᵥ p') s t := by
    have hxi := hasDerivWithinAt_pi.1 hx
    have hpi := hasDerivWithinAt_pi.1 hp
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hxi i).mul (hpi i)
    convert this using 1 <;> simp [dotProduct, Pi.mul_apply, Finset.sum_add_distrib]
  convert (hpt.sub hxp).add hQx using 1
  · ext τ; simp only [storage, Function.comp_apply, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [Real.dotL_apply, sub_dotProduct]
    rw [dotProduct_comm p' (choice Q (p t))]
    ring

/-- **The `δ`-storage function controls the distance to the rest point.** For an admissible
perturbation `Q`, `ε > 0`, a bound `P` and `η > 0`, there is `δ > 0` with `δ ≤ S(x, p)` whenever
`x` lies in the relative interior of the simplex with every coordinate at least `ε`, `‖p‖ ≤ P`
(sup norm) and `η ≤ ‖x - choice Q p‖`.

Source: not stated in the cited source (S. Park, J. Certório, N. C. Martins and R. J. La,
*Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control
70 (2025); arXiv:2401.15475), whose Appendix B infers `ẋ → 0` from `𝒮 → 0` by the strict
convexity of `Q` (equation (24)); derived here by compactness. -/
theorem exists_le_storage (hQ : IsAdmissiblePerturbation Q) {ε : ℝ} (hε : 0 < ε) (P : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ simplexInterior ι, (∀ i, ε ≤ x i) → ∀ p : ι → ℝ, ‖p‖ ≤ P →
      η ≤ ‖x - choice Q p‖ → δ ≤ storage Q x p := by
  have hK : IsCompact (core (ι := ι) ε) := isCompact_core hε.le
  have hKint : core (ι := ι) ε ⊆ simplexInterior ι := core_subset hε
  have hcc : Continuous fun w : (ι → ℝ) × (ι → ℝ) => ‖w.1 - choice Q w.2‖ :=
    (continuous_fst.sub ((continuous_choice hQ).comp continuous_snd)).norm
  have hAc : IsCompact ((core ε ×ˢ Metric.closedBall (0 : ι → ℝ) P) ∩
      {w : (ι → ℝ) × (ι → ℝ) | η ≤ ‖w.1 - choice Q w.2‖}) :=
    (hK.prod (isCompact_closedBall 0 P)).inter_right (isClosed_le continuous_const hcc)
  have hdot : Continuous fun w : (ι → ℝ) × (ι → ℝ) => w.1 ⬝ᵥ w.2 :=
    continuous_fst.dotProduct continuous_snd
  have hch : Continuous fun w : (ι → ℝ) × (ι → ℝ) => choice Q w.2 :=
    (continuous_choice hQ).comp continuous_snd
  have hQch : Continuous fun w : (ι → ℝ) × (ι → ℝ) => Q (choice Q w.2) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    exact ContinuousAt.comp (g := Q) (f := fun w : (ι → ℝ) × (ι → ℝ) => choice Q w.2)
      (hQ.contDiffAt _ (choice_spec hQ w.2).1).continuousAt hch.continuousAt
  have hSc : ContinuousOn (fun w : (ι → ℝ) × (ι → ℝ) => storage Q w.1 w.2)
      ((core ε ×ˢ Metric.closedBall (0 : ι → ℝ) P) ∩
        {w : (ι → ℝ) × (ι → ℝ) | η ≤ ‖w.1 - choice Q w.2‖}) := by
    have hQx : ContinuousOn (fun w : (ι → ℝ) × (ι → ℝ) => Q w.1)
        ((core ε ×ˢ Metric.closedBall (0 : ι → ℝ) P) ∩
          {w : (ι → ℝ) × (ι → ℝ) | η ≤ ‖w.1 - choice Q w.2‖}) :=
      (continuousOn_of hQ).comp continuous_fst.continuousOn fun w hw => hKint hw.1.1
    refine ContinuousOn.sub ?_ ?_
    · exact ((hdot.comp (hch.prodMk continuous_snd)).sub hQch).continuousOn
    · exact hdot.continuousOn.sub hQx
  by_cases hAne : ((core ε ×ˢ Metric.closedBall (0 : ι → ℝ) P) ∩
      {w : (ι → ℝ) × (ι → ℝ) | η ≤ ‖w.1 - choice Q w.2‖}).Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hAc.exists_isMinOn hAne hSc
    have hpos : 0 < storage Q w₀.1 w₀.2 := by
      rcases (storage_nonneg hQ (hKint hw₀.1.1) w₀.2).lt_or_eq with h | h
      · exact h
      · have h1 := (storage_eq_zero_iff hQ (hKint hw₀.1.1) w₀.2).1 h.symm
        have h2 : η ≤ ‖w₀.1 - choice Q w₀.2‖ := hw₀.2
        rw [h1, sub_self, norm_zero] at h2
        linarith
    refine ⟨_, hpos, fun x hx hxε p hp hxp => ?_⟩
    exact isMinOn_iff.1 hmin (x, p) ⟨⟨⟨hxε, hx.2⟩, mem_closedBall_zero_iff.2 hp⟩, hxp⟩
  · refine ⟨1, one_pos, fun x hx hxε p hp hxp => ?_⟩
    exact absurd ⟨(x, p), ⟨⟨hxε, hx.2⟩, mem_closedBall_zero_iff.2 hp⟩, hxp⟩ hAne

end Admissible

/-! ### The logit rule -/

/-- **Entropy perturbation.** For `μ : ℝ`, `Q(z) = μ ∑ i, zᵢ log zᵢ`, with Lean's conventions
`log 0 = 0` and `log x = log |x|`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
after (7) (`Q(x) = μ ∑ᵢ xᵢ ln xᵢ`, `μ > 0`, gives the logit learning rule). -/
noncomputable def entropyPerturbation (μ : ℝ) (z : ι → ℝ) : ℝ :=
  μ * ∑ i, z i * Real.log (z i)

section Entropy

variable [DecidableEq ι] [Nonempty ι] {μ : ℝ}

omit [DecidableEq ι] [Nonempty ι] in
private theorem hasFDerivAt_entropy {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    HasFDerivAt (entropyPerturbation (ι := ι) μ)
      (∑ i, (μ * (Real.log (z i) + 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι => ℝ) i) z := by
  have h : ∀ i, HasFDerivAt (fun w : ι → ℝ => w i * Real.log (w i))
      ((Real.log (z i) + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) z := by
    intro i
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) i z
    have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log (z i) + 1) (z i) := by
      have := (hasDerivAt_id' (z i)).mul (Real.hasDerivAt_log (hz i).ne')
      convert this using 1
      rw [one_mul, mul_inv_cancel₀ (hz i).ne']
    exact h2.comp_hasFDerivAt z h1
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i
  have := hs.const_mul μ
  rw [show entropyPerturbation (ι := ι) μ = fun y => μ * ∑ c, y c * Real.log (y c) from rfl]
  convert this using 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

omit [Nonempty ι] in
private theorem fderiv_entropy_single {z : ι → ℝ} (hz : ∀ i, 0 < z i) (i : ι) :
    fderiv ℝ (entropyPerturbation (ι := ι) μ) z (Pi.single i 1) = μ * (Real.log (z i) + 1) := by
  rw [(hasFDerivAt_entropy hz).fderiv]
  simp [Pi.single_apply]

/-- **The entropy perturbation is admissible.** For `μ > 0`, `Q(z) = μ ∑ i, zᵢ log zᵢ` is an
admissible perturbation.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
after (7) (the logit rule is obtained from this perturbation); that it satisfies the conditions
of `IsAdmissiblePerturbation` is derived here. -/
theorem isAdmissiblePerturbation_entropy (hμ : 0 < μ) :
    IsAdmissiblePerturbation (entropyPerturbation (ι := ι) μ) := by
  have hn := card_pos' (ι := ι)
  refine ⟨fun z hz => ?_, ?_, fun M => ?_⟩
  · -- smoothness at points with positive coordinates
    have : ∀ i, ContDiffAt ℝ 2 (fun w : ι → ℝ => w i * Real.log (w i)) z := by
      intro i
      have h1 : ContDiffAt ℝ 2 (fun w : ι → ℝ => w i) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.contDiffAt
      exact h1.mul (h1.log (hz.1 i).ne')
    exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => this i)
  · -- strict convexity
    refine ⟨convex_simplexInterior, fun x hx y hy hxy a b ha hb hab => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra h; push Not at h; exact hxy (funext h)
    have hs := Real.strictConvexOn_mul_log
    have hle : ∀ i, (a * x i + b * y i) * Real.log (a * x i + b * y i) ≤
        a * (x i * Real.log (x i)) + b * (y i * Real.log (y i)) := by
      intro i
      have := hs.convexOn.2 (Set.mem_Ici.2 (hx.1 i).le) (Set.mem_Ici.2 (hy.1 i).le) ha.le hb.le hab
      simpa [smul_eq_mul] using this
    have hlt : (a * x j + b * y j) * Real.log (a * x j + b * y j) <
        a * (x j * Real.log (x j)) + b * (y j * Real.log (y j)) := by
      have := hs.2 (Set.mem_Ici.2 (hx.1 j).le) (Set.mem_Ici.2 (hy.1 j).le) hj ha hb hab
      simpa [smul_eq_mul] using this
    have hsum : ∑ i, (a * x i + b * y i) * Real.log (a * x i + b * y i) <
        ∑ i, (a * (x i * Real.log (x i)) + b * (y i * Real.log (y i))) :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
    simp only [entropyPerturbation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    nlinarith
  · -- steepness
    set n : ℝ := (Fintype.card ι : ℝ)
    refine ⟨n⁻¹ * Real.exp (-(2 * |M| / μ)), by positivity, fun z hz ⟨k, hk⟩ => ?_⟩
    -- some coordinate is at least `1 / n`
    obtain ⟨j, hj⟩ : ∃ j, n⁻¹ ≤ z j := by
      by_contra h
      push Not at h
      have : ∑ i, z i < ∑ _i : ι, n⁻¹ := Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rw [hz.2, mul_inv_cancel₀ hn.ne'] at this
      linarith
    set g := simplexGradient (entropyPerturbation (ι := ι) μ) z
    have hg : ∀ i, g i = μ * (Real.log (z i) + 1) -
        (∑ l, μ * (Real.log (z l) + 1)) / n := by
      intro i
      simp only [g, simplexGradient, fderiv_entropy_single hz.1]
      rfl
    have hdiff : g j - g k = μ * (Real.log (z j) - Real.log (z k)) := by
      rw [hg, hg]; ring
    have hlog : 2 * |M| / μ ≤ Real.log (z j) - Real.log (z k) := by
      have h1 : Real.log (z k) < Real.log (n⁻¹ * Real.exp (-(2 * |M| / μ))) :=
        Real.log_lt_log (hz.1 k) hk
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log n⁻¹ ≤ Real.log (z j) := Real.log_le_log (by positivity) hj
      linarith
    have hgj : |g j| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm g j
    have hgk : |g k| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm g k
    have h2M : 2 * |M| ≤ g j - g k := by
      rw [hdiff]
      have := mul_le_mul_of_nonneg_left hlog hμ.le
      rwa [mul_div_cancel₀ _ hμ.ne'] at this
    have := le_abs_self (g j)
    have := neg_abs_le (g k)
    have := le_abs_self M
    linarith

omit [DecidableEq ι] in
/-- **The logit rule.** For `μ > 0` and every payoff vector `p`, the perturbed best response of
the entropy perturbation `Q(z) = μ ∑ i, zᵢ log zᵢ` is the softmax of `p / μ`:
`choice Q p i = exp (p i / μ) / ∑ j, exp (p j / μ)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section 1.2,
the logit learning rule (4) and the perturbation `Q(x) = μ ∑ᵢ xᵢ ln xᵢ` after (7). -/
theorem choice_entropy (hμ : 0 < μ) (p : ι → ℝ) :
    choice (entropyPerturbation (ι := ι) μ) p = Real.softmax fun i => p i / μ := by
  classical
  have hsm : Real.softmax (fun i => p i / μ) = Real.softmax (fun i => -(-p i) / μ) := by
    simp
  symm
  refine eq_choice (isAdmissiblePerturbation_entropy hμ)
    ⟨Real.softmax_pos _, Real.sum_softmax _⟩ fun z hz => ?_
  have h := (Real.softmax_minimizes_entropyRegularizedCost hμ (fun i => -p i) z
    (fun i => (hz.1 i).le) hz.2).1
  rw [← hsm] at h
  simp only [Real.entropyRegularizedCost, entropyPerturbation, dotProduct] at h ⊢
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_neg, Finset.sum_neg_distrib] at h
  linarith

end Entropy

/-! ### The logit choice along a ramp -/

section Ramp

variable [Nonempty ι]

/-- **Derivative of the mean of a vector under the logit choice along a ramp.** For vectors
`β p₀ : ι → ℝ` and `μ ≠ 0`, the function `q ↦ β ⬝ᵥ softmax ((q β + p₀) / μ)` has derivative
`(∑ i, βᵢ² sᵢ - (∑ i, βᵢ sᵢ)²) / μ` at every `q`, where `s = softmax ((q β + p₀) / μ)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix C,
which uses this derivative at the equilibrium planner state `q̄`, as `β⃗' d` with
`dᵢ = x̄ᵢ (β⃗ᵢ - β̄) / μ`, in the linearization of the closed loop; the formula at every `q` is not
stated in the cited source. -/
theorem hasDerivAt_dotProduct_softmax (β p₀ : ι → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (q : ℝ) :
    HasDerivAt (fun q' : ℝ => β ⬝ᵥ Real.softmax (fun i => (q' * β i + p₀ i) / μ))
      ((∑ i, β i ^ 2 * Real.softmax (fun i => (q * β i + p₀ i) / μ) i -
        (∑ i, β i * Real.softmax (fun i => (q * β i + p₀ i) / μ) i) ^ 2) / μ) q := by
  set e : ℝ → ι → ℝ := fun q' i => Real.exp ((q' * β i + p₀ i) / μ) with he
  have hD : ∀ q', 0 < ∑ j, e q' j := fun q' =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hei : ∀ i, HasDerivAt (fun q' => e q' i) (β i / μ * e q i) q := by
    intro i
    have h1 : HasDerivAt (fun q' : ℝ => (q' * β i + p₀ i) / μ) (β i / μ) q := by
      have := (((hasDerivAt_id q).mul_const (β i)).add_const (p₀ i)).div_const μ
      simpa using this
    have := h1.exp
    convert this using 1
    simp only [e]; ring
  have hN : HasDerivAt (fun q' => ∑ i, β i * e q' i) (∑ i, β i * (β i / μ * e q i)) q :=
    HasDerivAt.fun_sum fun i _ => (hei i).const_mul (β i)
  have hDd : HasDerivAt (fun q' => ∑ j, e q' j) (∑ j, β j / μ * e q j) q :=
    HasDerivAt.fun_sum fun j _ => hei j
  have hquot := hN.div hDd (hD q).ne'
  have hfun : (fun q' : ℝ => β ⬝ᵥ Real.softmax (fun i => (q' * β i + p₀ i) / μ)) =
      fun q' => (∑ i, β i * e q' i) / ∑ j, e q' j := by
    ext q'
    simp only [dotProduct, Real.softmax, e, Finset.sum_div, mul_div_assoc]
  rw [hfun]
  convert hquot using 1
  have hD0 := (hD q).ne'
  simp only [Real.softmax]
  set D := ∑ j, e q j with hDdef
  have s1 : ∑ x, β x ^ 2 * (e q x / D) = (∑ x, β x ^ 2 * e q x) / D := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  have s2 : ∑ x, β x * (e q x / D) = (∑ x, β x * e q x) / D := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  have s3 : ∑ x, β x * (β x / μ * e q x) = (∑ x, β x ^ 2 * e q x) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  have s4 : ∑ x, β x / μ * e q x = (∑ x, β x * e q x) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  change (∑ x, β x ^ 2 * (e q x / D) - (∑ x, β x * (e q x / D)) ^ 2) / μ =
    ((∑ x, β x * (β x / μ * e q x)) * D - (∑ x, β x * e q x) * ∑ x, β x / μ * e q x) / D ^ 2
  rw [s1, s2, s3, s4]
  field_simp

/-- **The logit choice along a ramp is locally Lipschitz.** For vectors `β p₀ : ι → ℝ` and reals
`μ, q₀`, there are `K ≥ 0` and `ρ > 0` such that the softmax choices
`s(q) = softmax ((q β + p₀) / μ)` satisfy `‖s(q) - s(q₀)‖ ≤ K |q - q₀|` whenever `|q - q₀| < ρ`.

Source: derived here; not stated in the cited source. -/
theorem exists_lipschitz_softmax (β p₀ : ι → ℝ) (μ q₀ : ℝ) :
    ∃ K ρ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ∀ q, |q - q₀| < ρ →
      ‖Real.softmax (fun i => (q * β i + p₀ i) / μ) -
        Real.softmax (fun i => (q₀ * β i + p₀ i) / μ)‖ ≤ K * |q - q₀| := by
  have hc : ContDiff ℝ 1 fun q : ℝ => Real.softmax (fun i => (q * β i + p₀ i) / μ) := by
    refine contDiff_pi.2 fun i => ?_
    simp only [Real.softmax]
    refine (Real.contDiff_exp.comp (by fun_prop)).div
      (ContDiff.sum fun j _ => Real.contDiff_exp.comp (by fun_prop)) fun q => ?_
    exact (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  obtain ⟨K, U, hU, hK⟩ := hc.contDiffAt.exists_lipschitzOnWith (x := q₀)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨K, ρ, K.2, hρ, fun q hq => ?_⟩
  have h1 : q ∈ U := hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have h2 : q₀ ∈ U := hball (Metric.mem_ball_self hρ)
  have := hK.dist_le_mul q h1 q₀ h2
  rwa [dist_eq_norm, Real.dist_eq] at this

end Ramp

end MathlibExt.GameTheory.PerturbedBestResponse

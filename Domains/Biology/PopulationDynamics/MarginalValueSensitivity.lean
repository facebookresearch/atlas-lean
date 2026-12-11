/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MarginalValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sensitivity of optimal patch residence times

The scalar `x` follows a change of habitat. To vary one patch attribute, keep the other
patches fixed. Partial derivatives hold the residence allocation fixed; derivatives of
`fitness` and `stay` follow the optimizing allocation. No derivative formula is assumed.
-/

@[expose] public section

noncomputable section

namespace OptimalForaging

open Filter Topology
open Domains.Biology.Ecology.MarginalValue (intakeRate)

/-- **Parameterized patch habitat.** A finite type of patches has positive encounter weights
summing to one, gain curves in (habitat attribute, residence time), travel times depending on
that attribute, and a candidate residence allocation for each attribute value.

Sources: Calcagno, Mailleret, Wajnberg and Grognard (2014), Eqs. (2)–(5),
https://doi.org/10.1007/s00285-013-0734-y. -/
structure Habitat (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  weight_pos : ∀ j, 0 < weight j
  normalized : ∑ j, weight j = 1
  gain : ι → ℝ × ℝ → ℝ
  travel : ι → ℝ → ℝ
  stay : ℝ → ι → ℝ

namespace Habitat

variable {ι : Type*} [Fintype ι] (H : Habitat ι)

/-- **Mean patch gain.** At attribute `x` and fixed allocation `t`, this is the sum of
`weight j * gain j (x, t j)` over all patch types, including skipped types.

Sources: Calcagno et al. (2014), Eqs. (2), (5), doi:10.1007/s00285-013-0734-y. -/
def meanGain (x : ℝ) (t : ι → ℝ) : ℝ := ∑ j, H.weight j * H.gain j (x, t j)

/-- **Mean travel time.** At attribute `x` this is the sum of `weight j * travel j x`
over all patch types, whether or not the forager stays in them.

Sources: Calcagno et al. (2014), Eqs. (2), (5), doi:10.1007/s00285-013-0734-y. -/
def meanTravel (x : ℝ) : ℝ := ∑ j, H.weight j * H.travel j x

/-- **Mean cycle duration.** Mean travel time plus mean residence time at allocation `t`.

Sources: Calcagno et al. (2014), Eq. (5), doi:10.1007/s00285-013-0734-y. -/
def cycle (x : ℝ) (t : ι → ℝ) : ℝ := H.meanTravel x + ∑ j, H.weight j * t j

/-- **Foraging rate.** At attribute `x` and allocation `t`, the intake rate is mean gain
divided by mean cycle duration, with real division totalized to zero at zero duration.

Sources: Calcagno et al. (2014), Eq. (5), doi:10.1007/s00285-013-0734-y. -/
def rate (x : ℝ) : (ι → ℝ) → ℝ :=
  intakeRate H.weight (fun j t => H.gain j (x, t)) (H.meanTravel x)

/-- **Realized fitness.** Evaluate the foraging rate at the habitat's candidate allocation
`stay x`; this is the maximal rate when that allocation is optimal.

Sources: Calcagno et al. (2014), Eq. (5) and Definition 1, doi:10.1007/s00285-013-0734-y. -/
def fitness (x : ℝ) : ℝ := H.rate x (H.stay x)

/-- **Optimal allocation.** At `x`, all residence times in `t` are nonnegative, and no other
nonnegative allocation has greater intake rate.

Sources: Charnov (1976), doi:10.1016/0040-5809(76)90040-X; Calcagno et al. (2014), Eq. (3),
doi:10.1007/s00285-013-0734-y. -/
def IsOptimal (x : ℝ) (t : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ ∀ u, (∀ j, 0 ≤ u j) → H.rate x u ≤ H.rate x t

/-- **Marginal gain.** At patch `k`, `slope k (x,t)` is the derivative of its gain with
respect to residence time alone (Lean's derivative is zero where no derivative exists).

Sources: Calcagno et al. (2014), Eq. (5), doi:10.1007/s00285-013-0734-y. -/
def slope (k : ι) (z : ℝ × ℝ) : ℝ := deriv (fun t => H.gain k (z.1, t)) z.2

private theorem cycle_pos {x : ℝ} {t : ι → ℝ} (hT : 0 < H.meanTravel x)
    (ht : ∀ j, 0 ≤ t j) : 0 < H.cycle x t :=
  add_pos_of_pos_of_nonneg hT (Finset.sum_nonneg fun j _ => mul_nonneg (H.weight_pos j).le (ht j))

private theorem updateSum {f : ι → ℝ → ℝ} {t : ι → ℝ} (k : ι) [DecidableEq ι] {d : ℝ}
    (hf : HasDerivAt (f k) d (t k)) :
    HasDerivAt (fun u => ∑ j, f j (Function.update t k u j)) d (t k) := by
  have h (j : ι) : HasDerivAt (fun u => f j (Function.update t k u j))
      (if j = k then d else 0) (t k) := by
    by_cases hj : j = k
    · subst j; simpa using hf
    · simpa [Function.update_of_ne hj, hj] using (hasDerivAt_const (t k) (f j (t j)))
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)

/-- **Charnov's rule on the exploited set.** At an optimal nonnegative allocation `t` with
positive mean travel time, any patch `k` with `t k > 0` and differentiable time gain at `t k`
has marginal gain equal to the habitat rate. Other patches may have zero residence time.

Sources: Charnov (1976), doi:10.1016/0040-5809(76)90040-X; Calcagno et al. (2014), Eqs. (3),
(5), doi:10.1007/s00285-013-0734-y. -/
theorem slope_eq_rate {x : ℝ} {t : ι → ℝ} (ho : H.IsOptimal x t) (hT : 0 < H.meanTravel x)
    (k : ι) (hk : 0 < t k) (hg : DifferentiableAt ℝ (fun u => H.gain k (x, u)) (t k)) :
    H.slope k (x, t k) = H.rate x t := by
  classical
  let v := fun u => Function.update t k u
  have hv : v (t k) = t := Function.update_eq_self ..
  have hn : HasDerivAt (fun u => H.meanGain x (v u)) (H.weight k * H.slope k (x, t k)) (t k) :=
    updateSum (f := fun j u => H.weight j * H.gain j (x, u)) k (hg.hasDerivAt.const_mul _)
  have hd : HasDerivAt (fun u => H.cycle x (v u)) (H.weight k) (t k) := by
    simpa only [mul_one] using (updateSum (f := fun j u => H.weight j * u) (t := t) k
      ((hasDerivAt_id' (t k)).const_mul _)).const_add (H.meanTravel x)
  have hD := H.cycle_pos hT ho.1
  have hm : IsLocalMax (fun u => H.rate x (v u)) (t k) := by
    refine eventually_of_mem (Ioi_mem_nhds hk) fun u hu => ?_
    rw [hv]; apply ho.2
    intro j
    by_cases hj : j = k
    · subst j; simpa [v] using hu.le
    · simpa [v, Function.update_of_ne hj] using ho.1 j
  have hz := hm.hasDerivAt_eq_zero (hn.div hd (by simpa only [hv] using hD.ne'))
  change (_ * H.cycle x (v (t k)) - H.meanGain x (v (t k)) * _) / _ = 0 at hz
  rw [hv] at hz
  have h := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hD.ne')
  change _ = H.meanGain x t / H.cycle x t
  apply (eq_div_iff hD.ne').2
  apply mul_left_cancel₀ (H.weight_pos k).ne'
  linarith

/-- **Regular optimizing branch.** Near `x` the candidate is optimal, each travel time is
positive, and every gain is jointly differentiable at the candidate point. At `x` mean gain
is positive, and each residence and travel time is differentiable in the scalar attribute.
These are local assumptions; no active-set stability or differentiated optimality equation
is assumed.

Sources: Calcagno et al. (2014), derivations of Eqs. (7), (10), (13),
doi:10.1007/s00285-013-0734-y. -/
structure RegularAt (x : ℝ) : Prop where
  nearby : ∀ᶠ y in 𝓝 x, H.IsOptimal y (H.stay y) ∧ (∀ j, 0 < H.travel j y) ∧
    ∀ j, DifferentiableAt ℝ (H.gain j) (y, H.stay y j)
  gain_pos : 0 < H.meanGain x (H.stay x)
  stay_diff : ∀ j, DifferentiableAt ℝ (fun y => H.stay y j) x
  travel_diff : ∀ j, DifferentiableAt ℝ (H.travel j) x

private theorem meanTravel_pos {y : ℝ} (h : ∀ j, 0 < H.travel j y) : 0 < H.meanTravel y := by
  haveI : Nonempty ι := by
    by_contra! he
    have hz := H.normalized
    simp at hz
  exact Finset.sum_pos (fun j _ => mul_pos (H.weight_pos j) (h j)) Finset.univ_nonempty

variable {H} {x : ℝ}

private theorem RegularAt.duration_pos (h : H.RegularAt x) : 0 < H.cycle x (H.stay x) :=
  H.cycle_pos (H.meanTravel_pos h.nearby.self_of_nhds.2.1) h.nearby.self_of_nhds.1.1

private theorem RegularAt.fitness_pos (h : H.RegularAt x) : 0 < H.fitness x :=
  div_pos h.gain_pos h.duration_pos

private theorem horizontal {f : ℝ × ℝ → ℝ} {a b : ℝ} (h : DifferentiableAt ℝ f (a, b)) :
    HasDerivAt (fun u => f (u, b)) (fderiv ℝ f (a, b) (1, 0)) a :=
  h.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))

private theorem vertical {f : ℝ × ℝ → ℝ} {a b : ℝ} (h : DifferentiableAt ℝ f (a, b)) :
    HasDerivAt (fun u => f (a, u)) (fderiv ℝ f (a, b) (0, 1)) b :=
  h.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))

private theorem along {f : ℝ × ℝ → ℝ} {s : ℝ → ℝ} {a : ℝ}
    (h : DifferentiableAt ℝ f (a, s a)) (hs : DifferentiableAt ℝ s a) :
    HasDerivAt (fun y => f (y, s y))
      (deriv (fun y => f (y, s a)) a + deriv (fun u => f (a, u)) (s a) * deriv s a) a := by
  have hd := h.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk hs.hasDerivAt)
  rw [(horizontal h).deriv, (vertical h).deriv]
  convert hd using 1
  have split : ((1, deriv s a) : ℝ × ℝ) = (1, 0) + deriv s a • (0, 1) := by ext <;> simp
  rw [split, map_add, map_smul, smul_eq_mul, mul_comm]

private theorem RegularAt.travel_hasDeriv (h : H.RegularAt x) :
    HasDerivAt H.meanTravel (∑ j, H.weight j * deriv (H.travel j) x) x :=
  HasDerivAt.fun_sum fun j _ => (h.travel_diff j).hasDerivAt.const_mul _

private theorem RegularAt.fixed_hasDeriv (h : H.RegularAt x) :
    HasDerivAt (fun y => H.meanGain y (H.stay x))
      (∑ j, H.weight j * deriv (fun y => H.gain j (y, H.stay x j)) x) x :=
  HasDerivAt.fun_sum fun j _ =>
    (horizontal (h.nearby.self_of_nhds.2.2 j)).differentiableAt.hasDerivAt.const_mul _

private theorem RegularAt.fitness_diff (h : H.RegularAt x) : DifferentiableAt ℝ H.fitness x := by
  have hG := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (along (h.nearby.self_of_nhds.2.2 j) (h.stay_diff j)).const_mul (H.weight j)
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (h.stay_diff j).hasDerivAt.const_mul (H.weight j)
  exact (hG.div (h.travel_hasDeriv.add ht) h.duration_pos.ne').differentiableAt

/-- **Fitness envelope.** On a regular optimizing branch, differentiate the mean gain with
residence times frozen and subtract fitness times the derivative of mean travel time. Dividing
by mean cycle duration gives the total derivative of realized fitness, even at skipped types.

Sources: Calcagno et al. (2014), Proposition 1, Eq. (7) and its proof,
doi:10.1007/s00285-013-0734-y. -/
theorem fitness_deriv (h : H.RegularAt x) : deriv H.fitness x =
    (deriv (fun y => H.meanGain y (H.stay x)) x - H.fitness x * deriv H.meanTravel x) /
      H.cycle x (H.stay x) := by
  have hg := h.fixed_hasDeriv.differentiableAt.hasDerivAt
  have hd := h.travel_hasDeriv.differentiableAt.hasDerivAt.add_const (∑ j, H.weight j * H.stay x j)
  have hf : HasDerivAt (fun y => H.rate y (H.stay x)) _ x := hg.div hd h.duration_pos.ne'
  have hm : IsLocalMin (fun y => H.fitness y - H.rate y (H.stay x)) x := by
    filter_upwards [h.nearby] with y hy
    change H.fitness x - H.fitness x ≤ H.fitness y - H.rate y (H.stay x)
    linarith [hy.1.2 (H.stay x) h.nearby.self_of_nhds.1.1]
  have hz := hm.hasDerivAt_eq_zero (h.fitness_diff.hasDerivAt.sub hf)
  change deriv H.fitness x - (_ * H.cycle x (H.stay x) - H.meanGain x (H.stay x) * _) /
    H.cycle x (H.stay x) ^ 2 = 0 at hz
  change _ = (_ - H.meanGain x (H.stay x) / H.cycle x (H.stay x) * _) / _
  rw [sub_eq_zero.mp hz]
  field_simp [h.duration_pos.ne'] <;> ring

/-- **Relative change of fitness.** On a regular optimizing branch, the log derivative of
fitness is the fixed-residence log derivative of mean gain minus the log derivative of mean
travel time weighted by the travel fraction of the cycle.

Sources: Calcagno et al. (2014), Proposition 1, Eq. (8), doi:10.1007/s00285-013-0734-y. -/
theorem log_fitness_deriv (h : H.RegularAt x) :
    deriv (fun y => Real.log (H.fitness y)) x =
      deriv (fun y => Real.log (H.meanGain y (H.stay x))) x -
        deriv (fun y => Real.log (H.meanTravel y)) x * (H.meanTravel x / H.cycle x (H.stay x)) := by
  rw [(h.fitness_diff.hasDerivAt.log h.fitness_pos.ne').deriv,
    (h.fixed_hasDeriv.differentiableAt.hasDerivAt.log h.gain_pos.ne').deriv,
    (h.travel_hasDeriv.differentiableAt.hasDerivAt.log (H.meanTravel_pos h.nearby.self_of_nhds.2.1).ne').deriv,
    fitness_deriv h]
  change ((_ - H.meanGain x (H.stay x) / H.cycle x (H.stay x) * _) / _) /
    (H.meanGain x (H.stay x) / H.cycle x (H.stay x)) = _
  field_simp [h.duration_pos.ne', h.gain_pos.ne', (H.meanTravel_pos h.nearby.self_of_nhds.2.1).ne'] <;> ring

/-- **Metric of quality.** On a regular optimizing branch the derivative of realized fitness
is positive iff the fixed-residence log gain response exceeds the travel-fraction-weighted
log travel response.

Sources: Calcagno et al. (2014), Definition 1 and Proposition 1, Eq. (6),
doi:10.1007/s00285-013-0734-y. -/
theorem quality_iff (h : H.RegularAt x) : 0 < deriv H.fitness x ↔
    0 < deriv (fun y => Real.log (H.meanGain y (H.stay x))) x -
      deriv (fun y => Real.log (H.meanTravel y)) x * (H.meanTravel x / H.cycle x (H.stay x)) := by
  rw [← log_fitness_deriv h, (h.fitness_diff.hasDerivAt.log h.fitness_pos.ne').deriv]
  exact (div_pos_iff_of_pos_right h.fitness_pos).symm

private theorem slope_along (h : H.RegularAt x) {k : ι} (hk : 0 < H.stay x k) :
    (fun y => H.slope k (y, H.stay y k)) =ᶠ[𝓝 x] H.fitness := by
  filter_upwards [h.nearby, (h.stay_diff k).continuousAt.eventually_gt hk] with y hy hyk
  exact H.slope_eq_rate hy.1 (H.meanTravel_pos hy.2.1) k hyk (vertical (hy.2.2 k)).differentiableAt

/-- **Residence-time response in absolute units.** On a regular optimizing branch, let `k`
be exploited at `x`, its marginal gain jointly differentiable there and its time derivative
(curvature) nonzero. The time response is the fitness derivative minus the fixed-time marginal
gain response, divided by the curvature of the patch's gain.

Sources: Calcagno et al. (2014), Eqs. (10), (13) and proof of Theorem 2,
doi:10.1007/s00285-013-0734-y. -/
theorem residence_deriv (h : H.RegularAt x) {k : ι} (hk : 0 < H.stay x k)
    (hs : DifferentiableAt ℝ (H.slope k) (x, H.stay x k))
    (hc : deriv (fun t => H.slope k (x, t)) (H.stay x k) ≠ 0) :
    deriv (fun y => H.stay y k) x =
      (deriv H.fitness x - deriv (fun y => H.slope k (y, H.stay x k)) x) /
        deriv (fun t => H.slope k (x, t)) (H.stay x k) := by
  have he := ((along hs (h.stay_diff k)).congr_of_eventuallyEq (slope_along h hk).symm).deriv
  apply (eq_div_iff hc).2
  linarith

/-- **Exact residence-time sensitivity.** At an exploited patch on a regular optimizing
branch, assume its marginal gain is jointly differentiable and its time curvature is nonzero.
Multiply the difference of the fixed-time log marginal gain response and the total log fitness
response by minus fitness divided by curvature to obtain the residence-time derivative.

Sources: Calcagno et al. (2014), Theorems 1 and 2, Eqs. (11), (13),
doi:10.1007/s00285-013-0734-y. -/
theorem residence_log_formula (h : H.RegularAt x) {k : ι} (hk : 0 < H.stay x k)
    (hs : DifferentiableAt ℝ (H.slope k) (x, H.stay x k))
    (hc : deriv (fun t => H.slope k (x, t)) (H.stay x k) ≠ 0) :
    deriv (fun y => H.stay y k) x =
      -H.fitness x / deriv (fun t => H.slope k (x, t)) (H.stay x k) *
        (deriv (fun y => Real.log (H.slope k (y, H.stay x k))) x -
          deriv (fun y => Real.log (H.fitness y)) x) := by
  have he := (slope_along h hk).self_of_nhds
  change H.slope k (x, H.stay x k) = H.fitness x at he
  rw [residence_deriv h hk hs hc,
    ((horizontal hs).differentiableAt.hasDerivAt.log (he.trans_ne h.fitness_pos.ne')).deriv,
    (h.fitness_diff.hasDerivAt.log h.fitness_pos.ne').deriv]
  dsimp only
  rw [he]
  field_simp [hc, h.fitness_pos.ne'] <;> ring

/-- **Sign of the residence response.** On a regular optimizing branch, at an exploited patch
with jointly differentiable marginal gain and strictly negative time curvature, residence
increases to first order exactly when the log marginal gain increases faster at fixed time
than log fitness along the optimum.

Sources: Calcagno et al. (2014), Theorems 1 and 2, Eqs. (9), (12),
doi:10.1007/s00285-013-0734-y. -/
theorem residence_increases_iff (h : H.RegularAt x) {k : ι} (hk : 0 < H.stay x k)
    (hs : DifferentiableAt ℝ (H.slope k) (x, H.stay x k))
    (hc : deriv (fun t => H.slope k (x, t)) (H.stay x k) < 0) :
    0 < deriv (fun y => H.stay y k) x ↔
      0 < deriv (fun y => Real.log (H.slope k (y, H.stay x k))) x -
        deriv (fun y => Real.log (H.fitness y)) x := by
  rw [residence_log_formula h hk hs hc.ne]
  exact mul_pos_iff_of_pos_left (div_pos_of_neg_of_neg (neg_neg_of_pos h.fitness_pos) hc)

/-- **Other exploited patches.** On a regular optimizing branch, suppose fitness increases,
patch `k` is exploited, its marginal gain is jointly differentiable, its fixed-time response
to the change is zero and its time curvature is negative. Residence on `k` decreases.

Sources: Calcagno et al. (2014), Corollary 1, doi:10.1007/s00285-013-0734-y. -/
theorem other_residence_decreases (h : H.RegularAt x) {k : ι} (hk : 0 < H.stay x k)
    (hs : DifferentiableAt ℝ (H.slope k) (x, H.stay x k))
    (hc : deriv (fun t => H.slope k (x, t)) (H.stay x k) < 0)
    (hfixed : deriv (fun y => H.slope k (y, H.stay x k)) x = 0) (hq : 0 < deriv H.fitness x) :
    deriv (fun y => H.stay y k) x < 0 := by
  rw [residence_deriv h hk hs hc.ne, hfixed, sub_zero]
  exact div_neg_of_pos_of_neg hq hc

/-- **Longer travel.** On a regular optimizing branch suppose mean travel increases and mean
gain has zero fixed-residence response. Fitness decreases; if `k` is exploited with jointly
differentiable marginal gain, zero fixed-time slope response and negative time curvature,
its residence time increases.

Sources: Calcagno et al. (2014), application following Eq. (19), doi:10.1007/s00285-013-0734-y. -/
theorem travel_increases_residence (h : H.RegularAt x) {k : ι} (hk : 0 < H.stay x k)
    (hs : DifferentiableAt ℝ (H.slope k) (x, H.stay x k))
    (hc : deriv (fun t => H.slope k (x, t)) (H.stay x k) < 0)
    (hfixed : deriv (fun y => H.slope k (y, H.stay x k)) x = 0)
    (hg : deriv (fun y => H.meanGain y (H.stay x)) x = 0) (ht : 0 < deriv H.meanTravel x) :
    deriv H.fitness x < 0 ∧ 0 < deriv (fun y => H.stay y k) x := by
  have hneg : deriv H.fitness x < 0 := by
    rw [fitness_deriv h, hg, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h.fitness_pos ht)) h.duration_pos
  refine ⟨hneg, ?_⟩
  rw [residence_deriv h hk hs hc.ne, hfixed, sub_zero]
  exact div_pos_of_neg_of_neg hneg hc

end Habitat
end OptimalForaging

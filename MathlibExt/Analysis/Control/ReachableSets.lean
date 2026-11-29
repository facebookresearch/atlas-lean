/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Transform
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Orbits, stable sets and reachable sets of families of vector fields

For an autonomous vector field `g : E → E` on a real normed space `E`:

* `forwardOrbit g x` is the set of points `γ t`, `t ≥ 0`, of the solutions `γ` of `γ' = g ∘ γ` on
  `[0, t]` that start at `x`;
* `stableSet g p` is the set of initial points of the solutions on `[0, ∞)` that converge to `p`,
  and `unstableSet g p` the set of final points of the solutions on `(-∞, 0]` that converge to `p`
  as `t → -∞`. For a hyperbolic equilibrium `p` these are its stable and unstable manifolds.

For a family of fields `F a` indexed by control values `a ∈ A`, as for a control-affine system
under piecewise-constant inputs or a switched system:

* `reachableSet F A x` is the set of points reached from `x` by following finitely many fields of
  the family in turn, each for some time `t ≥ 0` (Colonius and Kliemann; Thomsen and
  Dubbeldam, Definition 1);
* `IsControllableSet F A K` says that every point of `K` reaches every point of `K` (Thomsen and
  Dubbeldam, Definition 4);
* `IsSwitchingSequence α τ` says that the input `α` is constant on each interval `[τ j, τ (j + 1))`
  of switching times that start at `0` and tend to infinity (a piecewise-constant input is
  represented by its right-continuous step function), and `IsPiecewiseConstantTrajectory F α x`
  that `x` is a continuous trajectory following the field of the current input value on each
  switching interval. When the fields are continuous, such a trajectory is `C¹` on each switching
  interval, so it is a solution in the sense of Carathéodory.

Solutions are not assumed to be unique: each set is taken over all solutions. When the fields are
locally Lipschitz and generate flows `φᵃ`, these are the usual objects, such as the forward orbit
`{φ t x | t ≥ 0}` and the reachable set `{φᵃᵐ tₘ (⋯ (φᵃ¹ t₁ x)) | tⱼ ≥ 0, aⱼ ∈ A}`.

## Main results

* `self_mem_forwardOrbit`, `self_mem_reachableSet`, `forwardOrbit_subset_reachableSet`,
  `reachableSet_subset_of_mem`: a point reaches itself, each field of the family reaches its
  forward orbit, and reachability is transitive;
* `self_mem_stableSet`, `self_mem_unstableSet`: an equilibrium lies in its stable and unstable
  sets;
* `IsPiecewiseConstantTrajectory.mem_reachableSet`: every point of a trajectory under a
  piecewise-constant input with values in `A` lies in the reachable set of its initial point.

## References

* F. Colonius and W. Kliemann, *The dynamics of control*, Birkhäuser, 2000.
* F. J. Thomsen and J. L. A. Dubbeldam, "Controllability in a class of cancer therapy models with
  co-evolving resistance", *Discrete Contin. Dyn. Syst. Ser. B* 32 (2026), 40–64,
  <https://doi.org/10.3934/dcdsb.2025121>, Sections 3 and 4, with Definitions 1 and 4 as numbered
  in the preprint, arXiv:2503.07533v1.
-/

open Set Filter Topology

@[expose] public section

namespace MathlibExt.Analysis.Control

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forward orbit under an autonomous vector field.** The points `γ t`, `t ≥ 0`, of the solutions
`γ` of `γ' = g ∘ γ` on `[0, t]` with `γ 0 = x`. When `g` generates a flow `φ`, this is
`{φ t x | t ≥ 0}`. -/
def forwardOrbit (g : E → E) (x : E) : Set E :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ ∃ γ : ℝ → E, IsIntegralCurveOn γ (fun _ => g) (Icc 0 t) ∧ γ 0 = x ∧
    γ t = y}

/-- **Stable set of a point.** The initial points `γ 0` of the solutions `γ` of `γ' = g ∘ γ` on
`[0, ∞)` that converge to `p`. For a hyperbolic equilibrium `p` it is the stable manifold
`Wˢ(p)`. -/
def stableSet (g : E → E) (p : E) : Set E :=
  {x | ∃ γ : ℝ → E, IsIntegralCurveOn γ (fun _ => g) (Ici 0) ∧ γ 0 = x ∧ Tendsto γ atTop (𝓝 p)}

/-- **Unstable set of a point.** The final points `γ 0` of the solutions `γ` of `γ' = g ∘ γ` on
`(-∞, 0]` that converge to `p` as `t → -∞`. For a hyperbolic equilibrium `p` it is the unstable
manifold `Wᵘ(p)`. -/
def unstableSet (g : E → E) (p : E) : Set E :=
  {x | ∃ γ : ℝ → E, IsIntegralCurveOn γ (fun _ => g) (Iic 0) ∧ γ 0 = x ∧ Tendsto γ atBot (𝓝 p)}

/-- **Reachable set of a family of vector fields.** The points reached from `x` by following
finitely many fields `F a`, `a ∈ A`, in turn, each along a solution for some time `t ≥ 0`: the
reflexive-transitive closure of the steps `y ↦ forwardOrbit (F a) y`. When each `F a` generates a
flow `φᵃ`, it is `{φᵃᵐ tₘ (⋯ (φᵃ¹ t₁ x)) | m ∈ ℕ, tⱼ ≥ 0, aⱼ ∈ A}`, the set of endpoints of the
trajectories under piecewise-constant inputs with values in `A`. -/
def reachableSet (F : ι → E → E) (A : Set ι) (x : E) : Set E :=
  {y | Relation.ReflTransGen (fun y z => ∃ a ∈ A, z ∈ forwardOrbit (F a) y) x y}

/-- **Controllable set.** A set `K` such that every point of `K` reaches every point of `K`:
`K ⊆ reachableSet F A x` for all `x ∈ K`. -/
def IsControllableSet (F : ι → E → E) (A : Set ι) (K : Set E) : Prop :=
  ∀ x ∈ K, K ⊆ reachableSet F A x

/-- **Switching times of a piecewise-constant input.** `τ` is strictly increasing, starts at
`τ 0 = 0` and tends to infinity, and the input `α` is constant on each switching interval
`[τ j, τ (j + 1))`: a piecewise-constant input is represented by its right-continuous step
function, which takes the new value at each switching time. An input with finitely many switches
has such a sequence: its later switching times may be any times after the last switch. -/
def IsSwitchingSequence (α : ℝ → ι) (τ : ℕ → ℝ) : Prop :=
  τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧ ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), α t = α (τ j)

/-- **Trajectory under a piecewise-constant input.** For some switching sequence `τ` of `α`, on
each switching interval `[τ j, τ (j + 1)]` the curve `x` solves `x' = F (α (τ j)) (x)`, the field
of the input value on that interval (one-sided derivatives at the switching times). Such an `x` is
continuous on `[0, ∞)` and follows the fields in turn. When the fields `F a` are continuous, `x` is
`C¹` on each switching interval, hence a solution in the sense of Carathéodory; without continuity
it need not be absolutely continuous. -/
def IsPiecewiseConstantTrajectory (F : ι → E → E) (α : ℝ → ι) (x : ℝ → E) : Prop :=
  ∃ τ : ℕ → ℝ, IsSwitchingSequence α τ ∧
    ∀ j, IsIntegralCurveOn x (fun _ => F (α (τ j))) (Icc (τ j) (τ (j + 1)))

variable {g : E → E} {F : ι → E → E} {A : Set ι} {a : ι} {x y p : E}

theorem self_mem_forwardOrbit (g : E → E) (x : E) : x ∈ forwardOrbit g x := by
  refine ⟨0, le_rfl, fun t => x + t • g x, fun t ht => ?_, by simp, by simp⟩
  obtain rfl : t = 0 := by simpa using ht
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g x)).const_add x |>.hasDerivWithinAt

theorem self_mem_reachableSet (F : ι → E → E) (A : Set ι) (x : E) : x ∈ reachableSet F A x :=
  Relation.ReflTransGen.refl

theorem forwardOrbit_subset_reachableSet (ha : a ∈ A) (x : E) :
    forwardOrbit (F a) x ⊆ reachableSet F A x :=
  fun _ hy => Relation.ReflTransGen.single ⟨a, ha, hy⟩

theorem reachableSet_subset_of_mem (hy : y ∈ reachableSet F A x) :
    reachableSet F A y ⊆ reachableSet F A x :=
  fun _ hz => Relation.ReflTransGen.trans hy hz

theorem self_mem_stableSet (hp : g p = 0) : p ∈ stableSet g p :=
  ⟨fun _ => p, fun _ _ => by simpa [hp] using hasDerivWithinAt_const _ _ p, rfl,
    tendsto_const_nhds⟩

theorem self_mem_unstableSet (hp : g p = 0) : p ∈ unstableSet g p :=
  ⟨fun _ => p, fun _ _ => by simpa [hp] using hasDerivWithinAt_const _ _ p, rfl,
    tendsto_const_nhds⟩

/-- A solution on `[s, b]` reaches, from its value at `s`, its value at every `t ∈ [s, b]`. -/
private theorem mem_forwardOrbit_of_isIntegralCurveOn {x : ℝ → E} {s b t : ℝ}
    (hx : IsIntegralCurveOn x (fun _ => g) (Icc s b)) (hst : s ≤ t) (htb : t ≤ b) :
    x t ∈ forwardOrbit g (x s) := by
  refine ⟨t - s, sub_nonneg.2 hst, x ∘ (· + s), (hx.comp_add s).mono fun r hr => ?_, by simp,
    by simp⟩
  rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, mem_Icc]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- **Trajectory points are reachable.** Every point `x t`, `t ≥ 0`, of a trajectory under a
piecewise-constant input with values in `A` lies in the reachable set of `x 0`. -/
theorem IsPiecewiseConstantTrajectory.mem_reachableSet {α : ℝ → ι} {x : ℝ → E}
    (hx : IsPiecewiseConstantTrajectory F α x) (hα : ∀ t, 0 ≤ t → α t ∈ A) {t : ℝ}
    (ht : 0 ≤ t) : x t ∈ reachableSet F A (x 0) := by
  obtain ⟨τ, ⟨hτ0, hτmono, hτlim, -⟩, hcurve⟩ := hx
  have hτnonneg : ∀ j, 0 ≤ τ j := fun j => hτ0 ▸ hτmono.monotone (Nat.zero_le j)
  -- each switching time is reachable
  have hswitch : ∀ j, x (τ j) ∈ reachableSet F A (x 0) := by
    intro j
    induction j with
    | zero => simpa [hτ0] using self_mem_reachableSet F A (x 0)
    | succ j ih =>
      refine reachableSet_subset_of_mem ih (forwardOrbit_subset_reachableSet
        (hα _ (hτnonneg j)) _ ?_)
      exact mem_forwardOrbit_of_isIntegralCurveOn (hcurve j) (hτmono j.lt_succ_self).le le_rfl
  -- `t` lies in some switching interval
  have hex : ∃ j, t < τ (j + 1) := by
    obtain ⟨j, hj⟩ := (hτlim.eventually_gt_atTop t).exists
    exact ⟨j, hj.trans (hτmono j.lt_succ_self)⟩
  classical
  set j := Nat.find hex with hjdef
  have htj : t < τ (j + 1) := Nat.find_spec hex
  have hjt : τ j ≤ t := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hs
    · rw [h0, hτ0]; exact ht
    · have hmin := Nat.find_min hex (show j - 1 < j by omega)
      rw [not_lt] at hmin
      rwa [show j - 1 + 1 = j by omega] at hmin
  exact reachableSet_subset_of_mem (hswitch j) (forwardOrbit_subset_reachableSet
    (hα _ (hτnonneg j)) _ (mem_forwardOrbit_of_isIntegralCurveOn (hcurve j) hjt htj.le))

end MathlibExt.Analysis.Control

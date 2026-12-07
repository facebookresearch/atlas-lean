/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The McKendrick–von Foerster equation along characteristics

The McKendrick–von Foerster equation `∂ₜ u + ∂ₐ u = f` governs a density `u(t, a)` of
individuals of age `a ≥ 0` at time `t ≥ 0` who age at unit speed: the age may be chronological
age, age of infection, time since vaccination, … The balance term `f(t, a)` collects mortality,
recovery, infection and the like; in a model it is built from `u` itself and from other
densities. The equation comes with an initial age profile `u(0, a) = u₀(a)` and a value at age
`0`, `u(t, 0) = b(t)`, the inflow of newborn, newly infected or newly vaccinated individuals.

A solution **along characteristics** integrates the equation along the characteristic lines
`a - t = c`: on `[0, T] × [0, ∞)` it is a function `u` such that `u(0, a) = u₀(a)` for `a ≥ 0`,
`u(t, 0) = b(t)` for `0 < t ≤ T`, and, for every point `(t, a)` of `[0, T] × [0, ∞)` and every
`0 ≤ h ≤ min t a`,

`u(t, a) = u(t - h, a - h) + ∫_{t-h}^t f(s, a - t + s) ds`.

Taking `h = min t a` gives the explicit formula (`IsSolution.eq_initial_add_charIntegral`,
`IsSolution.eq_inflow_add_charIntegral`):

* `u(t, a) = u₀(a - t) + ∫_0^t f(s, a - t + s) ds` for `t ≤ a`, transported from the initial
  profile;
* `u(t, a) = b(t - a) + ∫_{t-a}^t f(s, a - t + s) ds` for `a < t`, transported from the
  inflow at age `0`.

For a balance term `f` that does not depend on `u`, Colombo and Garavello (2019, §4.2) treat the
linear problem `∂ₜ u + ∂ₐ u = f`, `u(0, ·) = u₀`, `u(·, 0) = b` (their (4.8), with speed `g = 1`
and no mortality term `m`) under their hypothesis (f): `f ∈ C⁰([0, T]; L¹([0, ∞)))`, with
`‖f(t, ·)‖_{L¹}` and `‖f(t, ·)‖_{L^∞} + TV(f(t, ·); [0, ∞))` bounded in `t`. For
`u₀ ∈ (L¹ ∩ BV)([0, ∞))` and `b` of locally bounded variation, their Lemma 4.5 (SP.1) states that
the explicit formula (their (4.9)) solves it in the sense of distributions (their
Definition 4.3), and they state just before (4.9) that it is the unique such solution. When `f`
is built from `u`, the identity is a fixed-point condition along each characteristic.

## Conventions

* The initial profile is read at every age `a ≥ 0` and the inflow at every time `0 < t ≤ T`, so
  that no compatibility condition `u₀(0) = b(0)` is imposed: the characteristic `a = t` from the
  corner carries `u₀(0)`. Values of `u`, `u₀`, `b` and `f` at negative times or ages are not read.
* Lean reads the integral of a non-integrable function as `0`, so a solution asks `f` to be
  interval integrable along each characteristic segment of `[0, T] × [0, ∞)`.

## Main definitions

* `McKendrickVonFoerster.charIntegral f t a h`: the integral `∫_{t-h}^t f(s, a - t + s) ds` of
  `f` along the characteristic segment of duration `h` that ends at `(t, a)`.
* `McKendrickVonFoerster.IsSolution T f u₀ b u`: `u` solves `∂ₜ u + ∂ₐ u = f` along
  characteristics on `[0, T] × [0, ∞)`, with initial profile `u₀` and inflow `b` at age `0`.
* `McKendrickVonFoerster.charSolution f u₀ b`: the explicit formula.

## Main results

* `McKendrickVonFoerster.IsSolution.eq_charSolution`: a solution is given by the explicit
  formula, so two solutions with the same `f`, `u₀` and `b` agree on `[0, T] × [0, ∞)`.
* `McKendrickVonFoerster.isSolution_charSolution`: the explicit formula is a solution whenever
  `f` is interval integrable along the characteristic segments.
* `McKendrickVonFoerster.IsSolution.tendsto_along_characteristic`: along a characteristic, a
  solution tends to its value at `(t, a)` from below, `u(t - h, a - h) → u(t, a)` as `h → 0+`,
  for `0 < t ≤ T` and `0 < a`.

## References

* B. Perthame, *Transport Equations in Biology*, Frontiers in Mathematics, Birkhäuser, Basel
  (2007), Chapter 3.
* R. M. Colombo and M. Garavello, *Well posedness and control in a nonlocal SIR model*, Appl.
  Math. Optim. 84 (2021), 737–771, doi:10.1007/s00245-020-09660-9; preprint arXiv:1910.07389,
  §4.2.
* A. G. McKendrick, *Applications of mathematics to medical problems*, Proc. Edinburgh Math.
  Soc. 44 (1926), 98–130; H. von Foerster, *Some remarks on changing populations*, in *The
  Kinetics of Cellular Proliferation*, Grune and Stratton, New York (1959), 382–407.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.McKendrickVonFoerster

/-- **Integral along a characteristic.** The integral `∫_{t-h}^t f(s, a - t + s) ds` of `f` along
the characteristic segment of duration `h` that ends at `(t, a)`, the segment of the line
`a' - t' = a - t` from `(t - h, a - h)` to `(t, a)`. -/
noncomputable def charIntegral (f : ℝ → ℝ → ℝ) (t a h : ℝ) : ℝ :=
  ∫ s in (t - h)..t, f s (a - t + s)

/-- **Solution of the McKendrick–von Foerster equation along characteristics.** `u` solves
`∂ₜ u + ∂ₐ u = f` along characteristics on `[0, T] × [0, ∞)`, with initial age profile `u₀` and
inflow `b` at age `0`:

* `u(0, a) = u₀(a)` for every `a ≥ 0`, and `u(t, 0) = b(t)` for every `0 < t ≤ T`;
* `f` is interval integrable along the characteristic segment from the boundary of the quadrant
  to each point `(t, a)` of `[0, T] × [0, ∞)`, that is, on `[t - min t a, t]`;
* for every `(t, a)` in `[0, T] × [0, ∞)` and every `0 ≤ h ≤ min t a`,
  `u(t, a) = u(t - h, a - h) + ∫_{t-h}^t f(s, a - t + s) ds`.

The balance term `f` may be built from `u`. Values at negative times or ages are not read. -/
structure IsSolution (T : ℝ) (f : ℝ → ℝ → ℝ) (u₀ b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- The initial age profile. -/
  initial : ∀ a, 0 ≤ a → u 0 a = u₀ a
  /-- The inflow at age `0`. -/
  boundary : ∀ t, 0 < t → t ≤ T → u t 0 = b t
  /-- The balance term is interval integrable along each characteristic segment. -/
  integrable : ∀ t a, 0 ≤ t → t ≤ T → 0 ≤ a →
    IntervalIntegrable (fun s => f s (a - t + s)) volume (t - min t a) t
  /-- The equation integrated along characteristics. -/
  characteristic : ∀ t a h, 0 ≤ t → t ≤ T → 0 ≤ a → 0 ≤ h → h ≤ min t a →
    u t a = u (t - h) (a - h) + charIntegral f t a h

/-- **Explicit solution of the McKendrick–von Foerster equation.** The formula along
characteristics for `∂ₜ u + ∂ₐ u = f` with initial age profile `u₀` and inflow `b` at age `0`:
`u₀(a - t) + ∫_0^t f(s, a - t + s) ds` for `t ≤ a`, and `b(t - a) + ∫_{t-a}^t f(s, a - t + s) ds`
for `a < t`. Every solution on `[0, T] × [0, ∞)` agrees with it there
(`IsSolution.eq_charSolution`), and it is a solution when `f` is interval integrable along the
characteristic segments (`isSolution_charSolution`). -/
noncomputable def charSolution (f : ℝ → ℝ → ℝ) (u₀ b : ℝ → ℝ) (t a : ℝ) : ℝ :=
  if t ≤ a then u₀ (a - t) + charIntegral f t a t else b (t - a) + charIntegral f t a a

namespace IsSolution

variable {T : ℝ} {f : ℝ → ℝ → ℝ} {u₀ b : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

-- Below the diagonal, a solution is transported from the initial age profile.
theorem eq_initial_add_charIntegral (hu : IsSolution T f u₀ b u) {t a : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hta : t ≤ a) : u t a = u₀ (a - t) + charIntegral f t a t := by
  have h := hu.characteristic t a t ht hT (ht.trans hta) ht (le_min le_rfl hta)
  rwa [sub_self, hu.initial (a - t) (sub_nonneg.2 hta)] at h

-- Above the diagonal, a solution is transported from the inflow at age `0`.
theorem eq_inflow_add_charIntegral (hu : IsSolution T f u₀ b u) {t a : ℝ} (hT : t ≤ T) (ha : 0 ≤ a)
    (hat : a < t) : u t a = b (t - a) + charIntegral f t a a := by
  have h := hu.characteristic t a a (ha.trans hat.le) hT ha ha (le_min hat.le le_rfl)
  rwa [sub_self, hu.boundary (t - a) (sub_pos.2 hat) ((sub_le_self t ha).trans hT)] at h

-- A solution is given by the explicit formula.
theorem eq_charSolution (hu : IsSolution T f u₀ b u) {t a : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (ha : 0 ≤ a) : u t a = charSolution f u₀ b t a := by
  unfold charSolution
  split_ifs with hta
  · exact hu.eq_initial_add_charIntegral ht hT hta
  · exact hu.eq_inflow_add_charIntegral hT ha (lt_of_not_ge hta)

-- Uniqueness: two solutions with the same balance term, initial profile and inflow agree on
-- `[0, T] × [0, ∞)`.
theorem eq_of_isSolution {v : ℝ → ℝ → ℝ} (hu : IsSolution T f u₀ b u)
    (hv : IsSolution T f u₀ b v) {t a : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) :
    u t a = v t a := by
  rw [hu.eq_charSolution ht hT ha, hv.eq_charSolution ht hT ha]

-- Along a characteristic, a solution tends to its value at `(t, a)` from below:
-- `u (t - h) (a - h) → u t a` as `h → 0+`, for `0 < t ≤ T` and `0 < a`.
theorem tendsto_along_characteristic (hu : IsSolution T f u₀ b u) {t a : ℝ} (ht : 0 < t)
    (hT : t ≤ T) (ha : 0 < a) :
    Tendsto (fun h => u (t - h) (a - h)) (𝓝[>] 0) (𝓝 (u t a)) := by
  have hm : 0 < min t a := lt_min ht ha
  have hint := hu.integrable t a ht.le hT ha.le
  have hle : t - min t a ≤ t := sub_le_self t hm.le
  -- the characteristic integral over `[t - h, t]` tends to `0`
  have hcont := intervalIntegral.continuousOn_primitive_interval_left
    (μ := volume) (f := fun s => f s (a - t + s))
    (by rw [uIcc_of_le hle]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 hint)
  have hmem : t ∈ uIcc (t - min t a) t := right_mem_uIcc
  have hlim : Tendsto (fun x => ∫ s in x..t, f s (a - t + s)) (𝓝[uIcc (t - min t a) t] t)
      (𝓝 0) := by
    have := (hcont t hmem).tendsto
    rwa [intervalIntegral.integral_same] at this
  have hsub : Tendsto (fun h : ℝ => t - h) (𝓝[>] 0) (𝓝[uIcc (t - min t a) t] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => t - h) (𝓝 0) (𝓝 (t - 0)) := tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with h hh
      rw [uIcc_of_le hle]
      exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hci : Tendsto (fun h => charIntegral f t a h) (𝓝[>] 0) (𝓝 0) := hlim.comp hsub
  have heq : ∀ᶠ h in 𝓝[>] 0, u t a - charIntegral f t a h = u (t - h) (a - h) := by
    filter_upwards [Ioo_mem_nhdsGT hm] with h hh
    rw [hu.characteristic t a h ht.le hT ha.le hh.1.le hh.2.le]
    ring
  simpa using (tendsto_const_nhds.sub hci).congr' heq

end IsSolution

-- Splitting a characteristic integral at an intermediate time.
theorem charIntegral_add_adjacent {f : ℝ → ℝ → ℝ} {t a h k : ℝ} (hh : 0 ≤ h) (hhk : h ≤ k)
    (hf : IntervalIntegrable (fun s => f s (a - t + s)) volume (t - k) t) :
    charIntegral f (t - h) (a - h) (k - h) + charIntegral f t a h = charIntegral f t a k := by
  have hsub : (t - h) - (k - h) = t - k := by ring
  have hc : a - h - (t - h) = a - t := by ring
  unfold charIntegral
  rw [hsub, hc]
  have h1 : t - k ≤ t - h := by linarith
  have h2 : t - h ≤ t := by linarith
  have hs1 : uIcc (t - k) (t - h) ⊆ uIcc (t - k) t := by
    rw [uIcc_of_le h1, uIcc_of_le (h1.trans h2)]
    exact Icc_subset_Icc le_rfl h2
  have hs2 : uIcc (t - h) t ⊆ uIcc (t - k) t := by
    rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]
    exact Icc_subset_Icc h1 le_rfl
  exact intervalIntegral.integral_add_adjacent_intervals (hf.mono_set hs1) (hf.mono_set hs2)

-- Existence: the explicit formula is a solution once the balance term is interval integrable
-- along the characteristic segments.
theorem isSolution_charSolution {T : ℝ} {f : ℝ → ℝ → ℝ} {u₀ b : ℝ → ℝ}
    (hf : ∀ t a, 0 ≤ t → t ≤ T → 0 ≤ a →
      IntervalIntegrable (fun s => f s (a - t + s)) volume (t - min t a) t) :
    IsSolution T f u₀ b (charSolution f u₀ b) where
  initial a ha := by
    simp [charSolution, ha, charIntegral]
  boundary t ht _ := by
    simp [charSolution, not_le.2 ht, charIntegral]
  integrable := hf
  characteristic t a h ht hT ha hh hha := by
    have hint := hf t a ht hT ha
    unfold charSolution
    by_cases hta : t ≤ a
    · have hta' : t - h ≤ a - h := by linarith
      rw [min_eq_left hta] at hint hha
      simp only [hta, hta', ↓reduceIte, show a - h - (t - h) = a - t by ring]
      rw [add_assoc, charIntegral_add_adjacent hh hha hint]
    · have hta' : ¬ t - h ≤ a - h := by intro h'; exact hta (by linarith)
      rw [min_eq_right (le_of_lt (lt_of_not_ge hta))] at hint hha
      simp only [hta, hta', ↓reduceIte, show t - h - (a - h) = t - a by ring]
      rw [add_assoc, charIntegral_add_adjacent hh hha hint]

end Domains.Biology.Epidemiology.McKendrickVonFoerster

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Inverting sliding interval integrals

For a continuous input on the real line, observe its integral over every interval from $x$ to
$x+h$. If the input has period $qh$, for $q$ a positive integer and $h\ne0$, the possible
outputs are exactly the continuously differentiable functions whose sums over $q$ consecutive
translates by $h$ are constant. This holds for data in a real Banach space. At a single width,
the ambiguity consists of periodic perturbations with zero integral over one window. For
continuous real inputs without a period constraint, a family of widths determines every input
exactly when those widths generate a dense additive subgroup of the line.
-/

public section

open Finset Function MeasureTheory Set

namespace MathlibExt.WindowIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [_hE : CompleteSpace E]

private lemma window_deriv {f : ℝ → E} (hf : Continuous f) (h x : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in y..y+h, f t) (f (x+h) - f x) x := by
  let F y := ∫ t in 0..y, f t
  have eqn : (fun y ↦ ∫ t in y..y+h, f t) = fun y ↦ F (y+h) - F y := by
    funext y; have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 y) (hf.intervalIntegrable y (y+h)); dsimp [F]; rw [← H]; abel
  rw [eqn]; exact ((hf.integral_hasStrictDerivAt 0 (x+h)).hasDerivAt.comp_add_const x h).fun_sub
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

private abbrev block (h : ℝ) (g : ℝ → E) (n : ℕ) (x : ℝ) := ∑ j ∈ range n, g (x + j*h)

omit [NormedSpace ℝ E] _hE in
private lemma shift (h : ℝ) (g : ℝ → E) (n : ℕ) (x : ℝ) :
    block h g n (x+h) - block h g n x = g (x+n*h) - g x := by
  simpa [birkhoffSum, block, add_right_iterate, nsmul_eq_mul] using
    birkhoffSum_apply_sub_birkhoffSum (fun x : ℝ ↦ x+h) g n x

/-- **Which functions are window integrals of a periodic signal?**
For $h\ne0$ and a positive integer $q$, a function from the real line to a real Banach space
is the integral over $[x,x+h]$ of a continuous $qh$-periodic input exactly when it is $C^1$
and its $q$ values at $x,x+h,\ldots,x+(q-1)h$ have a sum independent of $x$. The window
integral is oriented when $h<0$. No period assumption on the proposed output is needed.

Source: proved here. -/
theorem periodic_range_iff {q : ℕ} (hq : 0 < q) {h : ℝ} (hh : h ≠ 0) (g : ℝ → E) :
    (∃ f : ℝ → E, Continuous f ∧ Periodic f (q*h) ∧ ∀ x, (∫ t in x..x+h, f t) = g x) ↔
      ContDiff ℝ 1 g ∧ ∃ c : E, ∀ x, (∑ j ∈ range q, g (x + j*h)) = c := by
  constructor
  · rintro ⟨f, hf, hp, rfl'⟩
    have der x : HasDerivAt g (f (x+h) - f x) x := funext rfl' ▸ window_deriv hf h x
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (der x).differentiableAt, ?_⟩,
      ∫ t in 0..q*h, f t, fun x ↦ ?_⟩
    · simp_rw [show deriv g = fun x ↦ f (x+h) - f x from funext fun x ↦ (der x).deriv]
      exact (hf.comp (continuous_id.add continuous_const)).sub hf
    · have adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := q)
        (a := fun j : ℕ ↦ x+j*h) (fun j _ ↦ hf.intervalIntegrable _ _)
      calc ∑ j ∈ range q, g (x + j*h) = ∫ t in x..x+q*h, f t := by
             simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add_one, add_mul, one_mul,
               ← add_assoc, rfl'] using adj
           _ = _ := by simpa using hp.intervalIntegral_add_eq x 0
  · rintro ⟨hg, c, hc⟩
    have qnz : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have per : Periodic g (q*h) := fun x ↦ sub_eq_zero.mp (by
      rw [← shift h g q x]; change (∑ j ∈ range q, _) - (∑ j ∈ range q, _) = 0
      rw [hc, hc, sub_self])
    let F (x : ℝ) := -(q : ℝ)⁻¹ • ∑ k ∈ range q, block h g k x
    have reg : ContDiff ℝ 1 F := ContDiff.const_smul _ (ContDiff.sum fun k _ ↦
      ContDiff.sum fun j _ ↦ hg.comp (contDiff_id.add contDiff_const))
    have cyc : Periodic F (q*h) := by
      intro x; dsimp [F, block]; congr 1; apply sum_congr rfl; intro k _; apply sum_congr rfl
      intro j _; rw [show x + q*h + j*h = (x + j*h) + q*h by ring, per]
    have delta x : F (x+h) - F x = g x - (q : ℝ)⁻¹ • c := by
      dsimp only [F]; rw [← smul_sub, ← sum_sub_distrib]
      simp_rw [shift]; rw [sum_sub_distrib, hc, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, neg_smul, neg_smul, inv_smul_smul₀ qnz]; abel
    let k := (q*h)⁻¹ • c
    refine ⟨fun x ↦ deriv F x + k, (reg.continuous_deriv le_rfl).add continuous_const, ?_,
      fun x ↦ ?_⟩
    · intro x; have eqn := congrArg (fun (A : ℝ → E) ↦ deriv A x) (funext cyc)
      exact congrArg (· + k) ((deriv_comp_add_const F (q*h) x).symm.trans eqn)
    · rw [intervalIntegral.integral_add ((reg.continuous_deriv le_rfl).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ reg.differentiable (by norm_num) t)
        ((reg.continuous_deriv le_rfl).intervalIntegrable _ _),
        intervalIntegral.integral_const, add_sub_cancel_left, delta]
      have hk : h • k = (q : ℝ)⁻¹ • c := by dsimp [k]; rw [smul_smul]; congr 1; field_simp
      rw [hk]; abel

/-- **The ambiguity at one width consists of periodic functions with zero integral.**
Two continuous functions on the real line with values in a real Banach space have equal
oriented integrals from $x$ to $x+h$ for every $x$ exactly when their difference has period
$h$ and integral zero from $0$ to $h$. For $h=0$ these conditions impose no restriction.

Source: proved here. -/
theorem same_windows_iff {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (h : ℝ) :
    (∀ x, (∫ t in x..x+h, f t) = ∫ t in x..x+h, g t) ↔
      Periodic (f - g) h ∧ (∫ t in 0..h, (f t - g t)) = 0 := by
  have D := hf.sub hg
  have H x := intervalIntegral.integral_sub (μ := volume) (hf.intervalIntegrable x (x+h))
    (hg.intervalIntegrable x (x+h))
  constructor
  · intro eqn
    have zero : (fun x ↦ ∫ t in x..x+h, (f - g) t) = fun _ ↦ 0 := by
      funext x; simp only [Pi.sub_apply, H, eqn, sub_self]
    refine ⟨fun x ↦ sub_eq_zero.mp ?_, by simpa using congrFun zero 0⟩
    have der := window_deriv D h x; rw [zero] at der
    simpa only [deriv_const] using der.deriv.symm
  · rintro ⟨hp, hz⟩ x; apply sub_eq_zero.mp; rw [← H]
    simpa only [zero_add, Pi.sub_apply, hz] using hp.intervalIntegral_add_eq x 0

/-- **Which families of window widths uniquely determine a continuous real signal?**
For continuous real-valued signals on the entire line, the integrals over all translates of
windows with widths in $W$ distinguish every pair of signals exactly when the additive subgroup
generated by $W$ is dense in the real line. The widths may be signed, and neither periodicity
nor boundedness of the signals is required.

Source: proved here. -/
theorem determining_widths_iff (W : Set ℝ) :
    (∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      (∀ h ∈ W, ∀ x, (∫ t in x..x+h, f t) = ∫ t in x..x+h, g t) → f = g) ↔
      Dense (AddSubgroup.closure W : Set ℝ) := by
  constructor
  · intro unique; by_contra non
    obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
      (((AddSubgroup.closure W).dense_or_isCyclic).resolve_left non)
    have mult {h : ℝ} (hw : h ∈ W) : ∃ k : ℤ, k • d = h := AddSubgroup.mem_zmultiples_iff.mp
      (hd.symm ▸ AddSubgroup.subset_closure hw)
    by_cases dz : d = 0
    · have eqn := unique (fun _ ↦ 1) (fun _ ↦ 0) continuous_const continuous_const (by
        intro h hw x; obtain ⟨k, rfl⟩ := mult hw; simp [dz])
      exact one_ne_zero (congrFun eqn 0)
    · let w := 2*Real.pi/d
      have w0 : w ≠ 0 := div_ne_zero (by positivity) dz
      have step : w*d = 2*Real.pi := div_mul_cancel₀ _ dz
      have eqn := unique (fun t ↦ Real.cos (w*t)) (fun _ ↦ 0) (by fun_prop) continuous_const (by
        intro h hw x; obtain ⟨k, rfl⟩ := mult hw
        rw [intervalIntegral.integral_comp_mul_left _ w0, integral_cos]
        rw [show w*(x + k • d) = w*x + k • (2*Real.pi) by rw [← step]; simp [zsmul_eq_mul]; ring,
          Real.sin_periodic.zsmul k, sub_self]; simp)
      simpa [w] using congrFun eqn 0
  · intro dense f g hf hg obs
    let D x := ∫ t in 0..x, (f t - g t)
    have derivD x : HasDerivAt D (f x - g x) x :=
      ((hf.sub hg).integral_hasStrictDerivAt 0 x).hasDerivAt
    have per (h : ℝ) (hw : h ∈ W) : Periodic D h := by
      intro x; have adj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun t ↦ f t - g t) ((hf.sub hg).intervalIntegrable 0 x)
        ((hf.sub hg).intervalIntegrable x (x+h))
      dsimp [D]; rw [← adj, intervalIntegral.integral_sub (hf.intervalIntegrable x (x+h))
        (hg.intervalIntegrable x (x+h)), obs h hw x, sub_self, add_zero]
    have onClosure h (hc : h ∈ AddSubgroup.closure W) : Periodic D h := by
      induction hc using AddSubgroup.closure_induction with
      | mem x hx => exact per x hx
      | zero => simp [Periodic]
      | add x y _ _ hx hy => exact hx.add_period hy
      | neg x _ hx => exact hx.neg
    have flat : D = fun _ ↦ D 0 := Continuous.ext_on dense
      (continuous_iff_continuousAt.mpr fun x ↦ (derivD x).continuousAt) continuous_const
      (fun x hx ↦ by simpa using onClosure x hx 0)
    funext x; apply sub_eq_zero.mp; have H := (derivD x).deriv.symm; rwa [flat, deriv_const] at H

end MathlibExt.WindowIntegrals

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathlibExt.Analysis.Complex.ContDiffOnPi

/-!
# Homogeneous entire functions are homogeneous polynomials

A function `f : (Fin n → ℂ) → ℂ` is *homogeneous of degree `k`* if `f (c • z) = c ^ k * f z` for
all `c : ℂ` and `z`. Homogeneous polynomials of degree `k` define homogeneous entire functions of
degree `k` (Mathlib's `MvPolynomial.IsHomogeneous.eval_smul`), and we prove the converse:

* `Differentiable.eq_inv_factorial_mul_iteratedFDeriv_zero_of_homogeneous`: an entire function
  `f` of `n` complex variables that is homogeneous of degree `k` satisfies
  `f z = (k!)⁻¹ Dᵏf(0)(z, …, z)`;
* `Differentiable.exists_isHomogeneous_eq_eval_of_homogeneous`: hence `f` is the evaluation of a
  homogeneous polynomial of degree `k`;
* `Complex.homogeneousEntireEquiv`: evaluation is a linear equivalence from the homogeneous
  polynomials of degree `k` in `n` variables onto the homogeneous entire functions of degree `k`
  (`Complex.homogeneousEntire`);
* `Continuous.eq_zero_of_forall_smul_eq_zpow_mul_of_neg`: a continuous function on `ℂⁿ` that is
  homogeneous of negative degree vanishes.

For the first point, `c ↦ f (c • z) = c ^ k f(z)` has `k`-th derivative `k! f(z)` at `0`, while by
the chain rule that derivative is `Dᵏf(0)(z, …, z)`, which is a homogeneous polynomial of degree `k`
in `z`. Smoothness of entire functions of several variables comes from ATLAS's
`Complex.contDiffOn_infty_of_differentiableOn_pi`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), proof of
  Proposition 2.4.1 (here for entire homogeneous functions on `ℂⁿ`).
  `Continuous.eq_zero_of_forall_smul_eq_zpow_mul_of_neg` is the analogue for functions of
  Corollary 2.4.2, which Huybrechts deduces from Proposition 2.4.1 and Exercise 2.2.5.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped ContDiff
open Finset

noncomputable section

namespace Complex

variable (n k : ℕ)

/-- The *homogeneous entire functions of degree `k`* on `ℂⁿ`: the complex differentiable
`f : (Fin n → ℂ) → ℂ` with `f (c • z) = c ^ k * f z` for all `c` and `z`. -/
def homogeneousEntire : Submodule ℂ ((Fin n → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ (c : ℂ) z, f (c • z) = c ^ k * f z}
  add_mem' {f g} hf hg :=
    ⟨hf.1.add hg.1, fun c z => by simp [hf.2 c z, hg.2 c z, mul_add]⟩
  zero_mem' := ⟨differentiable_const 0, fun c z => by simp⟩
  smul_mem' a f hf :=
    ⟨hf.1.const_smul a, fun c z => by simp [hf.2 c z, mul_left_comm]⟩

variable {n k}

/-- A function on `ℂⁿ` is a homogeneous entire function of degree `k` if and only if it is complex
differentiable and `f (c • z) = c ^ k * f z` for all `c` and `z`. -/
theorem mem_homogeneousEntire {f : (Fin n → ℂ) → ℂ} :
    f ∈ homogeneousEntire n k ↔ Differentiable ℂ f ∧ ∀ (c : ℂ) z, f (c • z) = c ^ k * f z :=
  Iff.rfl

end Complex

/-- The evaluation of a homogeneous polynomial of degree `k` is a homogeneous entire function of
degree `k`. -/
theorem MvPolynomial.IsHomogeneous.eval_mem_homogeneousEntire {n k : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous k) :
    (fun z => MvPolynomial.eval z p) ∈ Complex.homogeneousEntire n k :=
  ⟨fun z => ((AnalyticOnNhd.eval_mvPolynomial p) z trivial).differentiableAt,
    fun c z => hp.eval_smul c z⟩

open MvPolynomial

/-- **A homogeneous entire function is determined by its `k`-th derivative at `0`.** If
`f : (Fin n → ℂ) → ℂ` is complex differentiable on all of `ℂⁿ` and `f (c • z) = c ^ k * f z` for all
`c : ℂ` and `z`, then `f z = (k!)⁻¹ Dᵏf(0)(z, …, z)` for every `z`. -/
theorem Differentiable.eq_inv_factorial_mul_iteratedFDeriv_zero_of_homogeneous {n k : ℕ}
    {f : (Fin n → ℂ) → ℂ} (hf' : Differentiable ℂ f)
    (hhom : ∀ (c : ℂ) z, f (c • z) = c ^ k * f z) (z : Fin n → ℂ) :
    f z = ((k.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ k f 0 (fun _ => z) := by
  have hf : ContDiff ℂ ∞ f := by
    rw [← contDiffOn_univ]
    exact Complex.contDiffOn_infty_of_differentiableOn_pi isOpen_univ hf'.differentiableOn
  set L : ℂ →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z
  have hL : ∀ c : ℂ, L c = c • z := fun c => by simp [L]
  have hcomp : f ∘ L = fun c => f z * c ^ k := by
    funext c
    simp [hL, hhom, mul_comm]
  have h1 : iteratedDeriv k (f ∘ L) 0 = iteratedFDeriv ℂ k f 0 (fun _ => z) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast le_top)]
    simp [hL]
  have h2 : iteratedDeriv k (f ∘ L) 0 = f z * k.factorial := by
    rw [hcomp, iteratedDeriv_const_mul _ (contDiff_id.pow k).contDiffAt,
      iteratedDeriv_fun_pow_zero]
    simp
  rw [← h1, h2]
  field_simp [Nat.factorial_ne_zero]

/-- **Homogeneous entire functions are homogeneous polynomials.** If `f : (Fin n → ℂ) → ℂ` is
complex differentiable on all of `ℂⁿ` and `f (c • z) = c ^ k * f z` for all `c : ℂ` and `z`, then
`f` is the evaluation of a homogeneous polynomial of degree `k` (namely of
`z ↦ (k!)⁻¹ Dᵏf(0)(z, …, z)`,
`Differentiable.eq_inv_factorial_mul_iteratedFDeriv_zero_of_homogeneous`). -/
theorem Differentiable.exists_isHomogeneous_eq_eval_of_homogeneous {n k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hhom : ∀ (c : ℂ) z, f (c • z) = c ^ k * f z) :
    ∃ p : MvPolynomial (Fin n) ℂ, p.IsHomogeneous k ∧ ∀ z, f z = eval z p := by
  classical
  set m := iteratedFDeriv ℂ k f 0
  set e : Fin n → (Fin n → ℂ) := fun i => Pi.single i 1
  set p : MvPolynomial (Fin n) ℂ := ∑ r : Fin k → Fin n,
    C (((k.factorial : ℂ))⁻¹ * m (fun i => e (r i))) * ∏ i, X (r i)
  refine ⟨p, IsHomogeneous.sum _ _ _ fun r _ => ?_, fun z => ?_⟩
  · have := (IsHomogeneous.prod univ (fun i => X (r i)) (fun _ => 1)
      fun i _ => isHomogeneous_X ℂ (r i)).C_mul (((k.factorial : ℂ))⁻¹ * m (fun i => e (r i)))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using this
  · rw [hf.eq_inv_factorial_mul_iteratedFDeriv_zero_of_homogeneous hhom z]
    have hz : z = ∑ j, z j • e j := by
      ext i
      simp [e, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [m.map_sum, mul_sum]
    simp only [p, map_sum, eval_mul, eval_C, eval_prod, eval_X, m.map_smul_univ, smul_eq_mul]
    refine sum_congr rfl fun r _ => ?_
    ring

namespace Complex

/-- Evaluation of homogeneous polynomials of degree `k` in `n` variables as homogeneous entire
functions of degree `k`, as a linear map. -/
def homogeneousEntireEval (n k : ℕ) :
    homogeneousSubmodule (Fin n) ℂ k →ₗ[ℂ] homogeneousEntire n k where
  toFun p := ⟨fun z => eval z (p : MvPolynomial (Fin n) ℂ),
    IsHomogeneous.eval_mem_homogeneousEntire ((mem_homogeneousSubmodule _ _).mp p.2)⟩
  map_add' p q := by ext z; simp
  map_smul' a p := by ext z; simp

/-- **Homogeneous polynomials are the homogeneous entire functions.** Evaluation is a linear
equivalence from the homogeneous polynomials of degree `k` in `n` variables onto the homogeneous
entire functions of degree `k` on `ℂⁿ`. -/
def homogeneousEntireEquiv (n k : ℕ) :
    homogeneousSubmodule (Fin n) ℂ k ≃ₗ[ℂ] homogeneousEntire n k :=
  LinearEquiv.ofBijective (homogeneousEntireEval n k)
    ⟨fun p q hpq => Subtype.ext <| MvPolynomial.funext fun z =>
      congrFun (congrArg Subtype.val hpq) z,
    fun f => by
      obtain ⟨p, hp, hfp⟩ := f.2.1.exists_isHomogeneous_eq_eval_of_homogeneous f.2.2
      refine ⟨⟨p, (mem_homogeneousSubmodule _ _).mpr hp⟩, Subtype.ext <| _root_.funext fun z => ?_⟩
      exact (hfp z).symm⟩

/-- The homogeneous entire function attached to a homogeneous polynomial `p` is
`z ↦ eval z p`. -/
@[simp]
theorem homogeneousEntireEquiv_apply {n k : ℕ}
    (p : homogeneousSubmodule (Fin n) ℂ k) (z : Fin n → ℂ) :
    (homogeneousEntireEquiv n k p : (Fin n → ℂ) → ℂ) z = eval z (p : MvPolynomial (Fin n) ℂ) :=
  rfl

/-- The homogeneous polynomial attached to a homogeneous entire function `f` evaluates to `f`:
`eval z ((homogeneousEntireEquiv n k).symm f) = f z`. -/
@[simp]
theorem eval_homogeneousEntireEquiv_symm_apply {n k : ℕ} (f : homogeneousEntire n k)
    (z : Fin n → ℂ) :
    eval z ((homogeneousEntireEquiv n k).symm f : MvPolynomial (Fin n) ℂ) =
      (f : (Fin n → ℂ) → ℂ) z := by
  rw [← homogeneousEntireEquiv_apply, LinearEquiv.apply_symm_apply]

end Complex

/-- **No homogeneous functions of negative degree.** A continuous function `f` on `ℂⁿ` with
`f (c • z) = c ^ k * f z` for all `c ≠ 0` and `z`, for some integer `k < 0`, vanishes. -/
theorem Continuous.eq_zero_of_forall_smul_eq_zpow_mul_of_neg {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Continuous f) {k : ℤ} (hk : k < 0)
    (hhom : ∀ (c : ℂ), c ≠ 0 → ∀ z, f (c • z) = c ^ k * f z) : f = 0 := by
  funext z
  -- `f z = c ^ (-k) * f (c • z) → 0 · f 0 = 0` as `c → 0`.
  have hlim : Filter.Tendsto (fun c : ℂ => c ^ (-k) * f (c • z))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hc : Continuous (fun c : ℂ => c ^ (-k).toNat * f (c • z)) :=
      (continuous_id.pow _).mul (hf.comp (continuous_id.smul continuous_const))
    have h0 := hc.tendsto 0
    rw [zero_pow (by omega), zero_mul] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards with c
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hev : ∀ᶠ c in nhdsWithin (0 : ℂ) {0}ᶜ, c ^ (-k) * f (c • z) = f z := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [hhom c hc z, ← mul_assoc, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, one_mul]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hlim

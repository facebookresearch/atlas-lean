/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Calculus.TaylorLittleoRemainder

/-!
# Transcritical normal form at a calcium-gated voltage-nullcline crossing

The coordinates are centered at the crossing: `x = (V - Vtc, n - ntc)` and `J = Iapp - Itc`.
The experimentally motivated crossing is a hypothesis, not a numerical existence theorem.
The fast–slow field has original velocity `(f x + J, η * g x)`. The coordinate map is linear
after centering, so applying it to the velocity gives the transformed vector field.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.TranscriticalCalciumNeuron

open Filter Asymptotics
open scoped Topology

/-- In centered real coordinates, the map `(x, y) ↦ (αx + βy, s y)` with
`s = √(β² - γα)` is a continuous linear equivalence.
Hypotheses: `α ≠ 0` and `β² - γα > 0` (the half-Hessian is indefinite).
Sources: A. Franci, G. Drion, V. Seutin and R. Sepulchre, *A Novel Phase Portrait to Understand
Neuronal Excitability*, arXiv:1112.2588v1, supplement §S.3.1.1, proof of Lemma 1. -/
noncomputable def coordinates (α β γ : ℝ) (hα : α ≠ 0) (hD : 0 < β ^ 2 - γ * α) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let s := Real.sqrt (β ^ 2 - γ * α)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (α * p.1 + β * p.2, s * p.2)
      invFun := fun p ↦ ((p.1 - β * (p.2 / s)) / α, p.2 / s)
      map_add' := by intro p q; ext <;> dsimp <;> ring
      map_smul' := by intro c p; ext <;> dsimp <;> ring
      left_inv := by intro p; ext <;> dsimp <;> field_simp; ring
      right_inv := by intro p; ext <;> dsimp <;> field_simp; ring }
  exact e.toContinuousLinearEquiv

open MathlibExt.Analysis.Calculus.TaylorLittleoRemainderWanted in
private theorem cubic_remainder {f : ℝ × ℝ → ℝ} {Q : ℝ × ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0)
    (h2 : ∀ x, iteratedFDeriv ℝ 2 f 0 (fun _ ↦ x) = 2 * Q x) :
    (fun x ↦ f x - Q x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3 := by
  let D := iteratedFDeriv ℝ 3 f 0
  let T (x : ℝ × ℝ) := (6 : ℝ)⁻¹ * D (fun _ ↦ x)
  have ht : (fun x ↦ f x - (Q x + T x)) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3 := by
    have h := (taylor_isLittleO_multivariable (n := 3) hf).isBigO
    simpa [Finset.sum_range_succ, Nat.factorial_succ, iteratedFDeriv_one_apply, h0, h1, h2,
      T, D, smul_eq_mul] using h
  have hD : (fun x ↦ D (fun _ ↦ x)) =O[𝓝 (0 : ℝ × ℝ)] fun x ↦ ‖x‖ ^ 3 := by
    apply IsBigO.of_bound ‖D‖
    filter_upwards with x
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, norm_norm] using
      D.le_opNorm (fun _ ↦ x)
  exact (ht.add (hD.const_mul_left (6 : ℝ)⁻¹)).congr_left fun x ↦ by
    dsimp [T]
    ring

/-- The centered fast–slow vector field `(f(x) + J, η g(x))` has the transcritical normal form.
Put `s = √(β² - γα)`, `z = (v,w) = (αx₁ + βx₂, s x₂)`, `ε = -s g(0) η` and
`I = -(β/s) ε + αJ`. The time-scale multiplier is positive. In these coordinates the velocity is
`(v² - w² + I + R(z) + (β/s) ε K(z), ε (-1 + K(z)))`, where `R = O(‖z‖³)` and
`K = O(‖z‖)` at zero. Thus the fast remainder is cubic in the state plus a term of order
`|ε| ‖z‖`; the slow remainder inside the parentheses is of first order in the state.
Hypotheses: `f` is `C³` at the crossing, `f(0) = 0` and `Df(0) = 0`. Its Hessian satisfies
`D²f(0)[x,x] = 2(αx₁² + 2βx₁x₂ + γx₂²)` for every real pair `x`; `α ≠ 0` and `β² > γα`.
The recovery law `g` is differentiable at zero and `g(0) < 0`. The real current shift `J` enters
additively and the original time-scale parameter is `η`.
Sources: A. Franci, G. Drion, V. Seutin and R. Sepulchre, *A Novel Phase Portrait to Understand
Neuronal Excitability*, arXiv:1112.2588v1, supplement §S.3.1, (S5), and §S.3.1.1, Lemma 1,
(S6)–(S9). The factored remainder bounds are derived here from Taylor's theorem. -/
theorem transcritical_normal_form {f g : ℝ × ℝ → ℝ} {α β γ : ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0)
    (h2 : ∀ x : ℝ × ℝ, iteratedFDeriv ℝ 2 f 0 (fun _ ↦ x) =
      2 * (α * x.1 ^ 2 + 2 * β * x.1 * x.2 + γ * x.2 ^ 2))
    (hα : α ≠ 0) (hD : 0 < β ^ 2 - γ * α) (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 < 0) :
    let s := Real.sqrt (β ^ 2 - γ * α)
    let C := coordinates α β γ hα hD
    0 < -s * g 0 ∧ ∃ R K : ℝ × ℝ → ℝ,
      (R =O[𝓝 0] fun z ↦ ‖z‖ ^ 3) ∧ (K =O[𝓝 0] fun z ↦ ‖z‖) ∧
      ∀ (x : ℝ × ℝ) (η J : ℝ), let z := C x; let ε := -s * g 0 * η
        C (f x + J, η * g x) =
          (z.1 ^ 2 - z.2 ^ 2 + (-(β / s) * ε + α * J) + R z + β / s * ε * K z,
            ε * (-1 + K z)) := by
  let s := Real.sqrt (β ^ 2 - γ * α)
  let C := coordinates α β γ hα hD
  let Q (x : ℝ × ℝ) := α * x.1 ^ 2 + 2 * β * x.1 * x.2 + γ * x.2 ^ 2
  have hs : 0 < s := Real.sqrt_pos.2 hD
  have hsq : s ^ 2 = β ^ 2 - γ * α := Real.sq_sqrt hD.le
  have hc : Tendsto C.symm (𝓝 0) (𝓝 0) := by simpa using C.symm.continuous.tendsto 0
  have hb : (fun z ↦ ‖C.symm z‖) =O[𝓝 0] fun z ↦ ‖z‖ :=
    (C.symm.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_norm
  have hr := ((cubic_remainder hf h0 h1 h2).comp_tendsto hc).trans (hb.pow 3)
  have hl : (fun x ↦ g x - g 0) =O[𝓝 (0 : ℝ × ℝ)] fun x ↦ ‖x‖ := by
    simpa using hg.isBigO_sub.norm_right
  refine ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hs) hg0, _, _, hr.const_mul_left α,
    ((hl.comp_tendsto hc).trans hb).const_mul_left (-(g 0)⁻¹), ?_⟩
  intro x η J
  change C (f x + J, η * g x) =
    ((C x).1 ^ 2 - (C x).2 ^ 2 + (-(β / s) * (-s * g 0 * η) + α * J) +
      α * (f (C.symm (C x)) - Q (C.symm (C x))) +
      β / s * (-s * g 0 * η) * (-(g 0)⁻¹ * (g (C.symm (C x)) - g 0)),
      -s * g 0 * η * (-1 + -(g 0)⁻¹ * (g (C.symm (C x)) - g 0)))
  rw [C.symm_apply_apply]
  change (α * (f x + J) + β * (η * g x), s * (η * g x)) =
    ((α * x.1 + β * x.2) ^ 2 - (s * x.2) ^ 2 + (-(β / s) * (-s * g 0 * η) + α * J) +
      α * (f x - Q x) + β / s * (-s * g 0 * η) * (-(g 0)⁻¹ * (g x - g 0)),
      -s * g 0 * η * (-1 + -(g 0)⁻¹ * (g x - g 0)))
  ext <;> dsimp only [Q] <;> try rw [mul_pow, hsq]
  all_goals field_simp [hs.ne', hg0.ne]
  all_goals ring

/-- The truncated fast voltage velocity at recovery coordinate `w`, rescaled input `I` and
voltage `v` is `v² - w² + I`. No assertion is made that the cubic remainder vanishes in the
untruncated vector field.
Hypotheses: `w`, `I` and `v` are real; there are no sign restrictions.
Sources: A. Franci, G. Drion, V. Seutin and R. Sepulchre, *A Novel Phase Portrait to Understand
Neuronal Excitability*, arXiv:1112.2588v1, §3 and supplement §S.3.1.1, (S9a), quadratic part. -/
def quadraticFast (w I v : ℝ) : ℝ := v ^ 2 - w ^ 2 + I

/-- In the singular quadratic layer at critical input, the voltage equilibria are exactly the
branches `v = w` and `v = -w`. Their fast linearizations have slopes `2w` and `-2w`, so the
attracting and repelling branches exchange as `w` changes sign; at `w = 0` both slopes vanish.
Hypotheses: recovery `w` is frozen and input and remainders are zero; `v,w` are real.
Sources: A. Franci, G. Drion, V. Seutin and R. Sepulchre, *A Novel Phase Portrait to Understand
Neuronal Excitability*, arXiv:1112.2588v1, §3 and supplement §§S.3.1–S.3.1.1, Fig. 2a and (S9a).
The two derivatives are computed here for the quadratic layer. -/
theorem quadraticLayer_crossing (w : ℝ) :
    (∀ v, quadraticFast w 0 v = 0 ↔ v = w ∨ v = -w) ∧
    HasDerivAt (quadraticFast w 0) (2 * w) w ∧ HasDerivAt (quadraticFast w 0) (-2 * w) (-w) := by
  have hd (v : ℝ) : HasDerivAt (quadraticFast w 0) (2 * v) v := by
    change HasDerivAt (fun u : ℝ ↦ u ^ 2 - w ^ 2 + 0) (2 * v) v
    simpa only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hasDerivAt_pow 2 v).sub_const (w ^ 2))
  refine ⟨fun v ↦ ?_, hd w, by simpa using hd (-w)⟩
  rw [quadraticFast, add_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- For the truncated voltage field at arbitrary current, there are no fast equilibria if
`I > w²`; if `I = w²`, the unique voltage is zero; if `I < w²`, the two voltages are `±√(w² - I)`.
Hypotheses: `v,w,I` are real; recovery is frozen and the fast remainder is zero.
Sources: A. Franci, G. Drion, V. Seutin and R. Sepulchre, *A Novel Phase Portrait to Understand
Neuronal Excitability*, arXiv:1112.2588v1, §3 and supplement (S9a); the root formula is derived
here for the quadratic part. -/
theorem quadraticFast_eq_zero_iff (w I v : ℝ) :
    quadraticFast w I v = 0 ↔ I ≤ w ^ 2 ∧
      (v = Real.sqrt (w ^ 2 - I) ∨ v = -Real.sqrt (w ^ 2 - I)) := by
  change v ^ 2 - w ^ 2 + I = 0 ↔ _
  constructor
  · intro h
    have hn : 0 ≤ w ^ 2 - I := by nlinarith [sq_nonneg v]
    refine ⟨by linarith, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [Real.sq_sqrt hn]
    linarith
  · rintro ⟨h, hv⟩
    have he := sq_eq_sq_iff_eq_or_eq_neg.mpr hv
    rw [Real.sq_sqrt (sub_nonneg.mpr h)] at he
    linarith

/-- The Jacobian of the quadratic layer `(v² - w² + I, 0)` has exactly the real eigenvalues
`0` and `2v` (they coincide at `v = 0`). The zero comes from freezing recovery, not from an
assumption that the full slow–fast system is at equilibrium.
Hypotheses: `v,w,I,μ` are real, the recovery variable is frozen and remainders are zero.
Sources: A. Franci, G. Drion, V. Seutin and R. Sepulchre, *A Novel Phase Portrait to Understand
Neuronal Excitability*, arXiv:1112.2588v1, supplement (S9a) and (S12); the spectrum of the
quadratic truncation is derived here. -/
theorem quadraticLayer_hasEigenvalue_iff (v w I μ : ℝ) :
    Module.End.HasEigenvalue
      (fderiv ℝ (fun z : ℝ × ℝ ↦ (quadraticFast z.2 I z.1, (0 : ℝ))) (v, w)).toLinearMap μ ↔
      μ = 0 ∨ μ = 2 * v := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (@Prod.fst ℝ ℝ) X (v, w) := hasFDerivAt_fst
  have hy : HasFDerivAt (@Prod.snd ℝ ℝ) Y (v, w) := hasFDerivAt_snd
  let L := ((v • X + v • X) - (w • Y + w • Y)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ (quadraticFast z.2 I z.1, (0 : ℝ))) L (v, w) := by
    simpa only [quadraticFast, pow_two, Pi.mul_apply, Pi.sub_apply] using
      ((((hx.mul hx).sub (hy.mul hy)).add_const I).prodMk (hasFDerivAt_const (0 : ℝ) (v, w)))
  rw [hd.fderiv]
  have hfast : Module.End.HasEigenvalue L.toLinearMap (2 * v) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (1, 0))
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
    change (v * 1 + v * 1 - (w * 0 + w * 0), (0 : ℝ)) = (2 * v * 1, 2 * v * 0)
    congr 1 <;> ring
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hmem, hn⟩ := h.exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hmem
    change (v * a + v * a - (w * b + w * b), (0 : ℝ)) = (μ * a, μ * b) at he
    by_cases hμ : μ = 0
    · exact Or.inl hμ
    · have hb : b = 0 := (mul_eq_zero.mp (congrArg Prod.snd he).symm).resolve_left hμ
      subst b
      have ha : a ≠ 0 := fun ha ↦ hn (by simp [ha])
      apply Or.inr
      apply mul_right_cancel₀ ha
      have hfst := congrArg Prod.fst he
      change v * a + v * a - (w * 0 + w * 0) = μ * a at hfst
      linarith
  · rintro (rfl | rfl)
    · by_cases hv : v = 0
      · simpa [hv] using hfast
      · apply Module.End.hasEigenvalue_of_hasEigenvector (x := (w, v))
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hv (congrArg Prod.snd h)⟩
        change (v * w + v * w - (w * v + w * v), (0 : ℝ)) = (0 * w, 0 * v)
        congr 1 <;> ring
    · exact hfast

end Domains.Biology.Neuroscience.TranscriticalCalciumNeuron

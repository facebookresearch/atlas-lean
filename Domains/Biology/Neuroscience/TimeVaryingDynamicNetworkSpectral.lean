/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.Normed.Algebra.MatrixExponential


/-!
# Piecewise-constant spectral dynamics

`WantedExt.Biology.TimeVaryingDynamicNetworkWanted.spectral_solution` proves the segment
propagators, their active-mode expansion and accumulated exponential, and the continuity,
scalar differential equations and logarithmic slopes of the active coordinates.

The private helpers are
`Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.scalar_solution`,
`Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.diagonal_exp`,
`Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.modal_deriv`,
`Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.sum_before_succ`, and
`Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.sum_modes`.

## Main results

* `WantedExt.Biology.TimeVaryingDynamicNetworkWanted.spectral_solution`.

## References

Sources: F. Jiang, H. Jin, Y. Gao, X. Xie, J. Cummings, A. Raj, S. Nagarajan,
"Time-varying dynamic network model for dynamic resting state functional connectivity in
fMRI and MEG imaging", NeuroImage 254 (2022) 119131, §§2.1–2.2 and 2.3.4, Eqs. (1)–(3) and (5),
and Eq. (7) in the proof of Proposition 1 (Appendix E.2),
https://doi.org/10.1016/j.neuroimage.2022.119131.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral

open scoped Matrix Topology
open Set
open Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork

private theorem scalar_solution (a b : ℝ) (hab : a < b) (μ : ℂ) (y : ℝ → ℂ)
    (hy : Continuous y) (hd : ∀ t ∈ Ioo a b, HasDerivAt y (μ * y t) t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    y t = Complex.exp (μ * ((t - a : ℝ) : ℂ)) * y a := by
  let g := fun s : ℝ => Complex.exp (-μ * ((s - a : ℝ) : ℂ)) * y s
  have hg : Continuous g := by fun_prop
  have hg' : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := by
    intro s hs
    have he := (((hasDerivAt_id s).sub_const a).ofReal_comp.const_mul (-μ)).cexp
    convert he.mul (hd s hs) using 1
    · rfl
    · simp only [Complex.ofReal_one, mul_one]
      ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected (fun s hs => (hg' s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hg' s hs).deriv)
  have hc' : EqOn g (fun _ => c) (Icc a b) := by
    have h := (show EqOn g (fun _ => c) (Ioo a b) from hc).closure hg continuous_const
    simpa only [closure_Ioo hab.ne] using h
  have h : Complex.exp (-μ * ((t - a : ℝ) : ℂ)) * y t = y a := by
    calc
      _ = c := hc' ht
      _ = g a := (hc' ⟨le_rfl, hab.le⟩).symm
      _ = y a := by simp [g]
  calc
    y t = (Complex.exp (μ * ((t - a : ℝ) : ℂ)) *
        Complex.exp (-μ * ((t - a : ℝ) : ℂ))) * y t := by
      rw [← Complex.exp_add]; ring_nf; simp
    _ = Complex.exp (μ * ((t - a : ℝ) : ℂ)) * y a := by rw [mul_assoc, h]

private theorem diagonal_exp {d : ℕ} (U Uinv : Matrix (Fin d) (Fin d) ℂ)
    (hU : U * Uinv = 1) (hUinv : Uinv * U = 1) (v : Fin d → ℂ) :
    NormedSpace.exp (U * Matrix.diagonal v * Uinv) =
      U * Matrix.diagonal (fun j => Complex.exp (v j)) * Uinv := by
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨U, Uinv, hU, hUinv⟩
  have h := Matrix.exp_units_conj u (Matrix.diagonal v)
  change NormedSpace.exp (U * Matrix.diagonal v * Uinv) =
    U * NormedSpace.exp (Matrix.diagonal v) * Uinv at h
  simpa only [Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ] using h

private theorem modal_deriv {d : ℕ} (U Uinv : Matrix (Fin d) (Fin d) ℂ)
    (hUinv : Uinv * U = 1) (v : Fin d → ℂ) (X : ℝ → Fin d → ℂ) (t : ℝ)
    (hX : HasDerivAt X ((U * Matrix.diagonal v * Uinv) *ᵥ X t) t) (j : Fin d) :
    HasDerivAt (fun s => (Uinv *ᵥ X s) j) (v j * (Uinv *ᵥ X t) j) t := by
  have hj (i : Fin d) :=
    (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hX
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hj i).const_mul (Uinv j i))
  have he : Uinv *ᵥ ((U * Matrix.diagonal v * Uinv) *ᵥ X t) =
      Matrix.diagonal v *ᵥ (Uinv *ᵥ X t) := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUinv, Matrix.one_mul]
  change HasDerivAt (fun s => (Uinv *ᵥ X s) j)
    ((Uinv *ᵥ ((U * Matrix.diagonal v * Uinv) *ᵥ X t)) j) t at h
  rw [he] at h
  simpa only [Matrix.mulVec_diagonal] using h

private theorem sum_before_succ {S : ℕ} (f : Fin S → ℂ) (n : ℕ) (hn : n < S) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin S => l.val < n + 1), f l) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin S => l.val < n), f l) + f ⟨n, hn⟩ := by
  classical
  have he : Finset.univ.filter (fun l : Fin S => l.val < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter (fun l : Fin S => l.val < n)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [he, Finset.sum_insert (by simp)]
  exact add_comm _ _

private theorem sum_modes {d r : ℕ} (f : Fin d → ℂ) :
    (∑ j : Fin d, f j) = (∑ j : { j : Fin d // j.val < r }, f j.val) +
      ∑ j : { j : Fin d // r ≤ j.val }, f j.val := by
  classical
  have h := (Fintype.sum_subtype_add_sum_subtype (fun j : Fin d => j.val < r) f).symm
  have he : (∑ j : { j : Fin d // ¬j.val < r }, f j.val) =
      ∑ j : { j : Fin d // r ≤ j.val }, f j.val :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight (fun j : Fin d => not_lt)) _ _ (fun _ => rfl)
  exact h.trans (congrArg (fun v => (∑ j : { j : Fin d // j.val < r }, f j.val) + v) he)

end Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral

namespace WantedExt.Biology.TimeVaryingDynamicNetworkWanted

open scoped Matrix Topology
open Set
open Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork
open Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral

/-- **Piecewise-constant spectral dynamics of the time-varying dynamic network**
(Jiang et al. 2022, §§2.1–2.2 and 2.3.4, Eqs. (1)–(3) and (5), Proposition 1 and Eq. (7)).

Let `U` be a fixed invertible matrix and `Λₖ` the diagonal of eigenvalues on the `k`-th of the
`S` segments between the switching times `0 = τ₀ < ⋯ < τ_S = T`, with consecutive diagonals
different and the last `d - r` diagonal entries zero on every segment (the same `r` active modes
throughout). Let `X(t)`, the activity of `d` brain regions, be continuous and satisfy
`X' = Aₖ X` with `Aₖ = U Λₖ U⁻¹` on each open segment `(τₖ, τₖ₊₁)`.
Then: on each segment, `X` is the diagonalized exponential applied to the segment's initial
value, spelled out as the sum of the `r` active complex-exponential modes plus the constant
zero-eigenvalue tail; across segments, `X(t)` is the exponential of the summed generators
applied to `X(0)`; and the mode coordinates satisfy the decoupled system `X̃ⱼ' = λⱼ X̃ⱼ`, are
continuous, and each `log |X̃ⱼ|` has slope `Re λⱼ` on every segment interior when `X̃ⱼ(0) ≠ 0`
(so the slope changes at a switch exactly when `Re λⱼ` changes there).

`X` is stated complex-valued since `U` may be complex; the observation model
`Yⱼ = X(tⱼ) + εⱼ` is the paper's data setup for estimation and plays no role in the
dynamics. Continuity of `X`, which glues the segment solutions, is the standard
source-backed hypothesis.

Source: F. Jiang, H. Jin, Y. Gao, X. Xie, J. Cummings, A. Raj, S. Nagarajan,
"Time-varying dynamic network model for dynamic resting state functional connectivity in
fMRI and MEG imaging", NeuroImage 254 (2022) 119131, §§2.1–2.2 and 2.3.4, Eqs. (1)–(3) and (5),
and Eq. (7) in the proof of Proposition 1 (Appendix E.2),
https://doi.org/10.1016/j.neuroimage.2022.119131. -/
public theorem spectral_solution {d r S : ℕ} (hrd : r ≤ d) (hS : 0 < S)
    (T : ℝ) (hT : 0 < T)
    (τ : Fin (S + 1) → ℝ) (hτ0 : τ 0 = 0) (hτT : τ (Fin.last S) = T)
    (hτ : StrictMono τ)
    (U Uinv : Matrix (Fin d) (Fin d) ℂ) (hU : U * Uinv = 1)
    (hUinv : Uinv * U = 1)
    (Λ : Fin S → Fin d → ℂ)
    (hΛne : ∀ (k : Fin S) (h : k.val + 1 < S), Λ k ≠ Λ ⟨k.val + 1, h⟩)
    (hzero : ∀ (k : Fin S) (j : Fin d), r ≤ j.val → Λ k j = 0)
    (X : ℝ → Fin d → ℂ)
    (hX : ∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t < τ k.succ →
      HasDerivAt X ((segMatrix U Uinv (Λ k)) *ᵥ (X t)) t)
    (hXcont : Continuous X) :
    (∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t ≤ τ k.succ →
      X t = (U * Matrix.diagonal
        (fun j => Complex.exp (Λ k j * ((t - τ k.castSucc) : ℂ))) * Uinv) *ᵥ
        X (τ k.castSucc))
    ∧ (∀ (k : Fin S) (t : ℝ) (i : Fin d), τ k.castSucc < t → t ≤ τ k.succ →
      X t i
        = (∑ j : { j : Fin d // j.val < r },
            U i j.val * Complex.exp
              (((growthRate Λ k j.val : ℂ)
                + 2 * (Real.pi : ℂ) * (oscFreq Λ k j.val : ℂ) * Complex.I)
                * ((t - τ k.castSucc) : ℂ))
              * (Uinv *ᵥ X (τ k.castSucc)) j.val)
          + ∑ j : { j : Fin d // r ≤ j.val },
            U i j.val * (Uinv *ᵥ X (τ k.castSucc)) j.val)
    ∧ (∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t ≤ τ k.succ →
      X t = (NormedSpace.exp
        ((∑ l : { l : Fin S // l.val < k.val },
          ((τ l.val.succ - τ l.val.castSucc : ℝ) : ℂ) •
            segMatrix U Uinv (Λ l.val))
          + ((t - τ k.castSucc : ℝ) : ℂ) • segMatrix U Uinv (Λ k))) *ᵥ X 0)
    ∧ (∀ (k : Fin S) (j : Fin r) (t : ℝ), τ k.castSucc < t → t < τ k.succ →
      HasDerivAt (fun s => modeCoords hrd Uinv X s j)
        (Λ k (Fin.castLE hrd j) * modeCoords hrd Uinv X t j) t)
    ∧ Continuous (modeCoords hrd Uinv X)
    ∧ (∀ (j : Fin r), modeCoords hrd Uinv X 0 j ≠ 0 →
      ∀ (k : Fin S) (t : ℝ), τ k.castSucc < t → t < τ k.succ →
      HasDerivAt (fun s => Real.log ‖modeCoords hrd Uinv X s j‖)
        (Λ k (Fin.castLE hrd j)).re t)
    := by
  classical
  have _ := hS
  have _ := hT
  have _ := hτT
  have _ := hΛne
  let Y := fun t => Uinv *ᵥ X t
  have hYcont : Continuous Y := continuous_const.matrix_mulVec hXcont
  have hYderiv (k : Fin S) (j : Fin d) (t : ℝ)
      (hl : τ k.castSucc < t) (hu : t < τ k.succ) :
      HasDerivAt (fun s => Y s j) (Λ k j * Y t j) t :=
    modal_deriv U Uinv hUinv (Λ k) X t (hX k t hl hu) j
  have hseg (k : Fin S) (t : ℝ) (ht : t ∈ Set.Icc (τ k.castSucc) (τ k.succ))
      (j : Fin d) : Y t j = Complex.exp (Λ k j * ((t - τ k.castSucc : ℝ) : ℂ)) *
        Y (τ k.castSucc) j :=
    scalar_solution _ _ (hτ (Fin.castSucc_lt_succ (i := k))) _ _
      ((continuous_apply j).comp hYcont) (fun s hs => hYderiv k j s hs.1 hs.2) t ht
  have hreconstruct (t : ℝ) : X t = U *ᵥ Y t := by
    simp only [Y, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  -- If the modal coordinates satisfy `Y t j = e j * Y s j` for every `j`, then by
  -- `hreconstruct` the state `X t` is `U * diagonal e * Uinv` applied to `X s`.
  have hpropagateFromModes {e : Fin d → ℂ} {s t : ℝ} (h : ∀ j, Y t j = e j * Y s j) :
      X t = (U * Matrix.diagonal e * Uinv) *ᵥ X s := by
    rw [hreconstruct t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    apply congrArg (fun v => U *ᵥ v)
    funext j
    simpa only [Matrix.mulVec_diagonal, Y] using h j
  let accum := fun (n : ℕ) (j : Fin d) =>
    ∑ l ∈ Finset.univ.filter (fun l : Fin S => l.val < n),
      Λ l j * ((τ l.succ - τ l.castSucc : ℝ) : ℂ)
  have hinitial (n : ℕ) (hn : n ≤ S) (j : Fin d) :
      Y (τ ⟨n, Nat.lt_succ_of_le hn⟩) j = Complex.exp (accum n j) * Y 0 j := by
    induction n with
    | zero => simp [accum, hτ0]
    | succ n ih =>
      have hnS : n < S := hn
      have hleft : (⟨n, Nat.lt_succ_of_le (Nat.le_of_lt hnS)⟩ : Fin (S + 1)) =
          (⟨n, hnS⟩ : Fin S).castSucc := rfl
      have hright : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (S + 1)) =
          (⟨n, hnS⟩ : Fin S).succ := rfl
      rw [hright, hseg ⟨n, hnS⟩ _
        ⟨(hτ (Fin.castSucc_lt_succ (i := (⟨n, hnS⟩ : Fin S)))).le, le_rfl⟩,
        ← hleft, ih (Nat.le_of_lt hnS), ← mul_assoc, ← Complex.exp_add]
      congr 2
      exact (add_comm _ _).trans (sum_before_succ
        (fun l => Λ l j * ((τ l.succ - τ l.castSucc : ℝ) : ℂ))
        n hnS).symm
  have hinitial' (k : Fin S) (j : Fin d) :
      Y (τ k.castSucc) j = Complex.exp (accum k.val j) * Y 0 j := by
    have he : (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ : Fin (S + 1)) =
        k.castSucc := Fin.ext rfl
    simpa only [he] using hinitial k.val (Nat.le_of_lt k.isLt) j
  have hglobal (k : Fin S) (t : ℝ) (hl : τ k.castSucc < t) (hu : t ≤ τ k.succ)
      (j : Fin d) :
      Y t j = Complex.exp (accum k.val j + Λ k j * ((t - τ k.castSucc : ℝ) : ℂ)) *
        Y 0 j := by
    rw [hseg k t ⟨hl.le, hu⟩ j, hinitial' k j,
      ← mul_assoc, ← Complex.exp_add, add_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t hl hu
    exact hpropagateFromModes (by simpa only [Complex.ofReal_sub] using hseg k t ⟨hl.le, hu⟩)
  · intro k t i hl hu
    have hcoord : X t i = ∑ j : Fin d,
        U i j * Complex.exp (Λ k j * ((t - τ k.castSucc : ℝ) : ℂ)) *
          Y (τ k.castSucc) j := by
      rw [hreconstruct t]
      change (∑ j : Fin d, U i j * Y t j) = _
      apply Finset.sum_congr rfl
      intro j _
      rw [hseg k t ⟨hl.le, hu⟩ j, mul_assoc]
    rw [hcoord]
    simp_rw [growthRate_add_oscFreq]
    let f := fun j : Fin d => U i j * Complex.exp (Λ k j * ((t - τ k.castSucc : ℝ) : ℂ)) *
      Y (τ k.castSucc) j
    rw [sum_modes (r := r) f]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [f, Y, Complex.ofReal_sub]
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [hzero k j.val j.property]
      simp only [zero_mul, Complex.exp_zero, mul_one, Y]
  · intro k t hl hu
    let L := ((LinearMap.mulRight ℂ Uinv).comp (LinearMap.mulLeft ℂ U)).comp
      (Matrix.diagonalLinearMap (Fin d) ℂ ℂ)
    have hsum (j : Fin d) :
        (∑ l : { l : Fin S // l.val < k.val },
          Λ l.val j * ((τ l.val.succ - τ l.val.castSucc : ℝ) : ℂ)) = accum k.val j := by
      symm
      exact Finset.sum_subtype (Finset.univ.filter (fun l : Fin S => l.val < k.val))
        (by simp) _
    have hm :
        ((∑ l : { l : Fin S // l.val < k.val },
          ((τ l.val.succ - τ l.val.castSucc : ℝ) : ℂ) • segMatrix U Uinv (Λ l.val)) +
          ((t - τ k.castSucc : ℝ) : ℂ) • segMatrix U Uinv (Λ k)) =
        U * Matrix.diagonal (fun j => accum k.val j +
          Λ k j * ((t - τ k.castSucc : ℝ) : ℂ)) * Uinv := by
      change (∑ l : { l : Fin S // l.val < k.val },
        ((τ l.val.succ - τ l.val.castSucc : ℝ) : ℂ) • L (Λ l.val)) +
        ((t - τ k.castSucc : ℝ) : ℂ) • L (Λ k) = L _
      simp_rw [← L.map_smul]
      rw [← map_sum, ← map_add]
      apply congrArg L
      funext j
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm ((t - τ k.castSucc : ℝ) : ℂ)]
      congr 1
      simpa only [mul_comm] using hsum j
    rw [hm, diagonal_exp U Uinv hU hUinv]
    exact hpropagateFromModes (hglobal k t hl hu)
  · intro k j t hl hu
    exact hYderiv k (Fin.castLE hrd j) t hl hu
  · exact continuous_pi fun j => (continuous_apply (Fin.castLE hrd j)).comp hYcont
  · intro j hj k t hl hu
    let q := Fin.castLE hrd j
    have hzero' : Y 0 q ≠ 0 := hj
    have hstart : Y (τ k.castSucc) q ≠ 0 := by
      rw [hinitial' k q]
      exact mul_ne_zero (Complex.exp_ne_zero _) hzero'
    have heq : (fun s => Real.log ‖modeCoords hrd Uinv X s j‖) =ᶠ[𝓝 t]
        (fun s => (Λ k q).re * (s - τ k.castSucc) + Real.log ‖Y (τ k.castSucc) q‖) := by
      filter_upwards [Ioo_mem_nhds hl hu] with s hs
      change Real.log ‖Y s q‖ = _
      rw [hseg k s ⟨hs.1.le, hs.2.le⟩ q, norm_mul, Complex.norm_exp,
        Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hstart), Real.log_exp]
      simp
    simpa only [mul_one] using
      ((((hasDerivAt_id t).sub_const (τ k.castSucc)).const_mul (Λ k q).re).add_const
      (Real.log ‖Y (τ k.castSucc) q‖)).congr_of_eventuallyEq heq

end WantedExt.Biology.TimeVaryingDynamicNetworkWanted

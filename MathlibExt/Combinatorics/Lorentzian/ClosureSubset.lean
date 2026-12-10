/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.StrictHodgeRiemann
public import MathlibExt.Combinatorics.Lorentzian.RayleighSupport

/-!
# Limits of strictly Lorentzian polynomials are Lorentzian

One inclusion of Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
Theorem 2.25: `closure (Ŀ n d) ⊆ L n d`. A limit of strictly Lorentzian polynomials is
`2 (1 - 1 / d)`-Rayleigh (Proposition 2.19), so its coefficients are nonnegative and its support
is M-convex (Theorem 2.23); its partial derivatives are again limits of strictly Lorentzian
polynomials, and in degree at most two it is stable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {n : ℕ}

/-- The partial derivative `∂ᵢ : H n (d + 1) → H n d` as a linear map. -/
noncomputable def pderivH (i : Fin n) (d : ℕ) : H n (d + 1) →ₗ[ℝ] H n d where
  toFun f := ⟨pderiv i f.1, (isHomogeneous_val f).pderiv⟩
  map_add' f g := Subtype.ext <| by
    change pderiv i (f.1 + g.1) = pderiv i f.1 + pderiv i g.1
    exact map_add _ _ _
  map_smul' c f := Subtype.ext <| by
    change pderiv i (c • f.1) = c • pderiv i f.1
    exact (pderiv i).map_smul c f.1

@[simp]
theorem pderivH_apply_val (i : Fin n) (d : ℕ) (f : H n (d + 1)) :
    (pderivH i d f).1 = pderiv i f.1 :=
  rfl

theorem continuous_pderivH (i : Fin n) (d : ℕ) : Continuous (pderivH i d) := by
  have : IsModuleTopology ℝ (H n (d + 1)) := ⟨rfl⟩
  have : IsModuleTopology ℝ (H n d) := ⟨rfl⟩
  have : ContinuousAdd (H n d) := IsModuleTopology.toContinuousAdd ℝ (H n d)
  exact IsModuleTopology.continuous_of_linearMap (pderivH i d)

/-- Partial derivatives of limits of strictly Lorentzian polynomials of degree at least three are
limits of strictly Lorentzian polynomials. -/
theorem pderivH_mem_closure_strict {d : ℕ} {f : H n (d + 3)} (hf : f ∈ closure (Ŀ n (d + 3)))
    (i : Fin n) : pderivH i (d + 2) f ∈ closure (Ŀ n (d + 2)) :=
  map_mem_closure (continuous_pderivH i _) hf fun _ hg => pderiv_mem_strict hg i

theorem continuous_hessian : Continuous fun f : H n 2 => f.hessian := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i = j
  · simp only [H.hessian, hij, ite_true]
    exact continuous_const.mul (continuous_linearMap_val (lcoeff ℝ (Finsupp.single j 2)))
  · simp only [H.hessian, hij, ite_false]
    exact continuous_linearMap_val (lcoeff ℝ (Finsupp.single i 1 + Finsupp.single j 1))

/-- A homogeneous polynomial of degree zero is a constant. -/
theorem eq_C_coeff_zero_of_isHomogeneous_zero {σ : Type*} {f : MvPolynomial σ ℝ}
    (hf : f.IsHomogeneous 0) : f = C (f.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm]
  · exact hf.coeff_eq_zero (fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h).symm)

private theorem isStable_of_isHomogeneous_zero {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous 0) : IsStable f := by
  by_cases h0 : f.coeff 0 = 0
  · left
    rw [eq_C_coeff_zero_of_isHomogeneous_zero hf, h0, C_0]
  · right
    intro z
    rw [eq_C_coeff_zero_of_isHomogeneous_zero hf, aeval_C]
    simpa using h0

private theorem isStable_of_isHomogeneous_one {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous 1) (hnn : ∀ m, 0 ≤ f.coeff m) : IsStable f := by
  classical
  set c : Fin n → ℝ := fun i => (pderiv i f).coeff 0 with hc
  have hexp : f = ∑ i, X i * C (c i) := by
    have h := hf.sum_X_mul_pderiv
    rw [one_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_C_coeff_zero_of_isHomogeneous_zero (hf.pderiv (i := i))]
  have hcoeff : ∀ i, c i = f.coeff (Finsupp.single i 1) := by
    intro i
    conv_rhs => rw [hexp]
    rw [coeff_sum, Finset.sum_eq_single i]
    · rw [coeff_X_mul']
      simp
    · intro j _ hji
      rw [coeff_X_mul']
      simp only [Finsupp.mem_support_iff, Finsupp.single_apply, Ne.symm hji, ite_false,
        ne_eq, not_true_eq_false]
    · simp
  by_cases h0 : ∀ i, c i = 0
  · left
    rw [hexp]
    simp [h0]
  · right
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    have hck : 0 < c k := lt_of_le_of_ne (hcoeff k ▸ hnn _) (Ne.symm hk)
    intro z
    apply ne_of_apply_ne Complex.im
    rw [hexp]
    simp only [map_sum, map_mul, aeval_X, aeval_C, Complex.im_sum, Function.comp_apply,
      Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, Complex.zero_im, zero_add]
    apply ne_of_gt
    have hterm : ∀ i, 0 ≤ (z i : ℂ).im * c i := fun i =>
      mul_nonneg (z i).im_pos.le (hcoeff i ▸ hnn _)
    calc (0 : ℝ) < (z k : ℂ).im * c k := mul_pos (z k).im_pos hck
      _ ≤ ∑ i, (z i : ℂ).im * c i :=
        Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ k)

/-- **Limits of strictly Lorentzian polynomials are Lorentzian** (Brändén and Huh, *Lorentzian
polynomials*, Ann. of Math. 192 (2020), Theorem 2.25, the inclusion of the closure of
`Ŀ n d` in `L n d`, which holds for every `n` and `d`). -/
theorem closure_strict_subset_L : ∀ d : ℕ, closure (Ŀ n d) ⊆ L n d
  | 0 => fun f hf =>
    ⟨isStable_of_isHomogeneous_zero (isHomogeneous_val f), (isRayleigh_of_mem_closure_strict hf).1⟩
  | 1 => fun f hf =>
    ⟨isStable_of_isHomogeneous_one (isHomogeneous_val f) (isRayleigh_of_mem_closure_strict hf).1,
      (isRayleigh_of_mem_closure_strict hf).1⟩
  | 2 => fun f hf => by
    refine (mem_L_two_iff f).2 ⟨(isRayleigh_of_mem_closure_strict hf).1, ?_⟩
    have hsub : Ŀ n 2 ⊆ {g : H n 2 | AtMostOnePos g.hessian} := fun g hg => by
      obtain ⟨-, u, hu⟩ := (mem_strict_two_iff g).1 hg
      exact hu.atMostOnePos (hessian_isSymm g)
    exact closure_minimal hsub (isClosed_atMostOnePos.preimage continuous_hessian) hf
  | d + 3 => fun f hf =>
    ⟨⟨isMConvex_support_of_isRayleigh (isHomogeneous_val f) (isRayleigh_of_mem_closure_strict hf),
        (isRayleigh_of_mem_closure_strict hf).1⟩,
      fun i => closure_strict_subset_L (d + 2) (pderivH_mem_closure_strict hf i)⟩

end MathlibExt.Combinatorics.Lorentzian

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# Injectivity criterion for natural-number coefficients

This module defines `formationRate`, `IsInjective`, `formationPoly`, and `jacobianDetPoly`
for reaction networks with outflows, and proves `isInjective_iff_jacobianDet_ne_zero`.

Sources: G. Craciun, M. Feinberg, "Multiple equilibria in complex chemical reaction networks:
I. The injectivity property", SIAM J. Appl. Math. 65 (2005) 1526–1546, Definitions 2.1–2.8,
Theorem 3.1.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.InjectivityCriterionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- For finite species `S` (`[Fintype S]`) and finite reactions `ρ` (`[Fintype ρ]`), the
species-formation function of the network in a stirred-tank reactor, with rate constants
`k (Sum.inl r)` for the true reactions `r` and `k (Sum.inr s)` for the outflow reactions
`s → 0`: `p_N(c, k)_s = ∑_{r : ρ} k_r c^{src r} (src r s - prod r s) + k_{s→0} c_s`, where
`c^{src r} = ∏_{s' : S} c_{s'} ^ (src r s')`. -/
noncomputable def formationRate [Fintype S] [Fintype ρ] (k : ρ ⊕ S → ℝ) (c : S → ℝ) :
    S → ℝ :=
  fun s => (∑ r, k (.inl r) * (∏ s', c s' ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s)) +
    k (.inr s) * c s

/-- The network is injective: for every choice of positive rate constants on the true and outflow
reactions, the species-formation function is injective on positive concentrations. -/
def IsInjective [Fintype S] [Fintype ρ] : Prop :=
  ∀ k : ρ ⊕ S → ℝ, (∀ i, 0 < k i) → Set.InjOn (formationRate N k) {c | ∀ s, 0 < c s}

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the
species-formation function as an integer polynomial in the concentrations `X (inl s)` and the
rate constants `X (inr i)`. -/
noncomputable def formationPoly [Fintype S] [Fintype ρ] (s : S) :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
  (∑ r, X (.inr (.inl r)) * (∏ s', X (.inl s') ^ N.src r s') *
      C ((N.src r s : ℤ) - N.prod r s)) +
    X (.inr (.inr s)) * X (.inl s)

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the determinant of
the Jacobian matrix `∂p_N/∂c`, as an integer polynomial in the concentrations and the rate
constants. -/
noncomputable def jacobianDetPoly [Fintype S] [DecidableEq S] [Fintype ρ] :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
  (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).det

private noncomputable def expSlope (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

private theorem expSlope_pos (x : ℝ) : 0 < expSlope x := by
  unfold expSlope
  split_ifs with h
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne h with hx | hx
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)) hx
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) hx

private theorem expSlope_mul (x : ℝ) : expSlope x * x = Real.exp x - 1 := by
  unfold expSlope
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ h

private theorem monomial_exp {S : Type*} [Fintype S] (a : S → ℕ) (c u : S → ℝ) :
    (∏ s, (c s * Real.exp (u s)) ^ a s) =
      (∏ s, c s ^ a s) * Real.exp (∑ s, (a s : ℝ) * u s) := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul, Real.exp_sum]

private theorem weighted_pderiv_prod {S T : Type*} [Fintype S] (a : S → ℕ)
    (c : S → ℝ) (k : T → ℝ) (j : S) :
    c j * aeval (Sum.elim c k)
      (pderiv (.inl j) (∏ s, (X (.inl s) : MvPolynomial (S ⊕ T) ℤ) ^ a s)) =
      (a j : ℝ) * ∏ s, c s ^ a s := by
  classical
  let m : (S ⊕ T) →₀ ℕ := ∑ s, Finsupp.single (.inl s) (a s)
  have hp : (∏ s, (X (.inl s) : MvPolynomial (S ⊕ T) ℤ) ^ a s) =
      monomial m 1 := by
    simp_rw [X_pow_eq_monomial]
    exact (monomial_sum_one Finset.univ _).symm
  have hm : m (.inl j) = a j := by
    simp [m, Finsupp.single_apply]
  have h := congrArg (aeval (Sum.elim c k))
    (X_mul_pderiv_monomial (i := Sum.inl j) (m := m) (r := (1 : ℤ)))
  rw [← hp, hm] at h
  simpa [map_mul, map_prod, map_pow, aeval_X, nsmul_eq_mul] using h

private theorem aeval_formationPoly [Fintype S] [Fintype ρ] (k : ρ ⊕ S → ℝ) (c : S → ℝ)
    (s : S) :
    aeval (Sum.elim c k) (formationPoly N s) = formationRate N k c s := by
  simp [formationPoly, formationRate]

private theorem aeval_jacobianDetPoly [Fintype S] [DecidableEq S] [Fintype ρ] (c : S → ℝ)
    (k : ρ ⊕ S → ℝ) :
    aeval (Sum.elim c k) (jacobianDetPoly N) =
      (Matrix.of fun s s' => aeval (Sum.elim c k) (pderiv (.inl s') (formationPoly N s))).det := by
  rw [jacobianDetPoly, AlgHom.map_det]
  rfl

private theorem weighted_pderiv_formationPoly [Fintype S] [DecidableEq S] [Fintype ρ] (c : S → ℝ)
    (k : ρ ⊕ S → ℝ) (s j : S) :
    c j * aeval (Sum.elim c k) (pderiv (.inl j) (formationPoly N s)) =
      (∑ r, k (.inl r) * (∏ t, c t ^ N.src r t) *
        ((N.src r s : ℝ) - N.prod r s) * (N.src r j : ℝ)) +
      if j = s then k (.inr s) * c s else 0 := by
  classical
  have hprod := fun r => weighted_pderiv_prod (N.src r) c k j
  simp only [formationPoly, map_add, map_sum, pderiv_mul, pderiv_C]
  simp only [pderiv_X, Pi.single_apply, Sum.inr_ne_inl, ↓reduceIte, zero_mul, zero_add,
    mul_zero, add_zero, map_mul, aeval_X, Sum.elim_inr, map_sub,
    map_natCast, map_zero, Sum.inl.injEq]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    calc
      _ = k (.inl r) * ((N.src r s : ℝ) - N.prod r s) *
          (c j * aeval (Sum.elim c k)
            (pderiv (.inl j) (∏ t, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t))) := by
          ring
      _ = _ := by rw [hprod]; ring
  · by_cases h : j = s
    · subst j; simp [mul_comm]
    · simp [h, Ne.symm h]

private theorem jacobian_mulVec [Fintype S] [Fintype ρ] (c u : S → ℝ)
    (k : ρ ⊕ S → ℝ) (s : S) :
    (Matrix.of (fun s j => aeval (Sum.elim c k)
      (pderiv (.inl j) (formationPoly N s)))).mulVec (fun j => c j * u j) s =
      (∑ r, k (.inl r) * (∏ t, c t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s) *
        (∑ j, (N.src r j : ℝ) * u j)) + k (.inr s) * c s * u s := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hterm : ∀ j,
      aeval (Sum.elim c k) (pderiv (.inl j) (formationPoly N s)) * (c j * u j) =
      (∑ r, k (.inl r) * (∏ t, c t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s) *
        ((N.src r j : ℝ) * u j)) + if j = s then k (.inr s) * c s * u s else 0 := by
    intro j
    rw [← mul_assoc, mul_comm _ (c j), weighted_pderiv_formationPoly, add_mul,
      Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      ring
    · split_ifs with h <;> simp [h]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

private noncomputable def rateFactor [Fintype S] (u : S → ℝ) : ρ ⊕ S → ℝ :=
  Sum.elim (fun r => expSlope (∑ s, (N.src r s : ℝ) * u s)) (fun s => expSlope (u s))

private theorem rateFactor_pos [Fintype S] (u : S → ℝ) (i : ρ ⊕ S) :
    0 < rateFactor N u i := by
  cases i <;> exact expSlope_pos _

private theorem formationRate_sub_eq_mulVec [Fintype S] [Fintype ρ] (c u : S → ℝ)
    (k : ρ ⊕ S → ℝ) (s : S) :
    formationRate N k (fun j => c j * Real.exp (u j)) s -
      formationRate N k c s =
    (Matrix.of (fun s j => aeval (Sum.elim c (fun i => k i * rateFactor N u i))
      (pderiv (.inl j) (formationPoly N s)))).mulVec (fun j => c j * u j) s := by
  classical
  rw [jacobian_mulVec]
  simp only [formationRate, monomial_exp, rateFactor, Sum.elim_inl, Sum.elim_inr]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    rw [← mul_assoc]
    calc
      _ = k (.inl r) * (∏ j, c j ^ N.src r j) * ((N.src r s : ℝ) - N.prod r s) *
          (Real.exp (∑ j, (N.src r j : ℝ) * u j) - 1) := by ring
      _ = _ := by rw [← expSlope_mul]; ring
  · calc
      _ = k (.inr s) * c s * (Real.exp (u s) - 1) := by ring
      _ = _ := by rw [← expSlope_mul]; ring

/-- **Injectivity criterion for natural-number coefficients** (the case of natural-number
coefficients of Craciun–Feinberg 2005, Theorem 3.1). Let `N` be a network whose complexes have
natural-number coefficients, with finitely many species and reactions, with no reaction from a
complex to itself and at most one reaction between two complexes, operated with an outflow
reaction for every species. Then `N` is injective if and only if the Jacobian determinant
`det (∂p_N/∂c (c, k))` is nonzero for all positive concentrations `c` and all positive rate
constants `k`.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 65 (2005) 1526–1546, Theorem 3.1. -/
public theorem isInjective_iff_jacobianDet_ne_zero [Fintype S] [DecidableEq S] [Fintype ρ]
    (hloop : ∀ r, N.src r ≠ N.prod r)
    (hsimple : Function.Injective fun r => (N.src r, N.prod r)) :
    IsInjective N ↔ ∀ (c : S → ℝ) (k : ρ ⊕ S → ℝ), (∀ s, 0 < c s) → (∀ i, 0 < k i) →
      aeval (Sum.elim c k) (jacobianDetPoly N) ≠ 0 := by
  classical
  have _ := hloop
  have _ := hsimple
  constructor
  · intro hinj c k hc hk hzero
    rw [aeval_jacobianDetPoly] at hzero
    obtain ⟨v, hv, hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    let u : S → ℝ := fun s => v s / c s
    let k' : ρ ⊕ S → ℝ := fun i => k i / rateFactor N u i
    have hk' : ∀ i, 0 < k' i := fun i => div_pos (hk i) (rateFactor_pos N u i)
    have hscale : (fun i => k' i * rateFactor N u i) = k := by
      funext i
      exact div_mul_cancel₀ _ (ne_of_gt (rateFactor_pos N u i))
    have hcu : (fun s => c s * u s) = v := by
      funext s
      exact mul_div_cancel₀ _ (ne_of_gt (hc s))
    have heq : formationRate N k' (fun s => c s * Real.exp (u s)) =
        formationRate N k' c := by
      funext s
      apply sub_eq_zero.mp
      rw [formationRate_sub_eq_mulVec, hscale, hcu, hkernel]
      rfl
    have hequal := hinj k' hk' (fun s => mul_pos (hc s) (Real.exp_pos _)) hc heq
    apply hv
    funext s
    have hexp : Real.exp (u s) = 1 := by
      have h := congrFun hequal s
      exact (mul_left_cancel₀ (ne_of_gt (hc s)) (h.trans (mul_one (c s)).symm))
    have hu : u s = 0 := Real.exp_injective (hexp.trans Real.exp_zero.symm)
    exact (div_eq_zero_iff.mp hu).resolve_right (ne_of_gt (hc s))
  · intro hdet k hk a ha b hb hab
    let u : S → ℝ := fun s => Real.log (a s / b s)
    have haexp : (fun s => b s * Real.exp (u s)) = a := by
      funext s
      dsimp [u]
      rw [Real.exp_log (div_pos (ha s) (hb s))]
      exact mul_div_cancel₀ _ (ne_of_gt (hb s))
    have hk' : ∀ i, 0 < k i * rateFactor N u i :=
      fun i => mul_pos (hk i) (rateFactor_pos N u i)
    have hkernel :
        (Matrix.of (fun s j => aeval (Sum.elim b (fun i => k i * rateFactor N u i))
          (pderiv (.inl j) (formationPoly N s)))).mulVec (fun s => b s * u s) = 0 := by
      funext s
      rw [← formationRate_sub_eq_mulVec, haexp, hab, sub_self]
      rfl
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero
      (by simpa only [aeval_jacobianDetPoly] using hdet b _ hb hk') hkernel
    funext s
    have hu : u s = 0 := (mul_eq_zero.mp (congrFun hzero s)).resolve_left (ne_of_gt (hb s))
    have h := congrFun haexp s
    simpa [hu] using h.symm

end WantedExt.Biology.Biophysics.InjectivityCriterionWanted

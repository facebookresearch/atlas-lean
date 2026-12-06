/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeierstrassDivision
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Linear changes of coordinates and regularity in the first variable

A continuous linear map `L : ℂᵐ → ℂⁿ` induces a ring homomorphism
`holomorphicGerms.comap L : 𝒪_{ℂⁿ,0} → 𝒪_{ℂᵐ,0}`, `g ↦ g ∘ L`, which is a ring isomorphism when `L`
is a linear automorphism.

The Weierstrass theorems apply to germs that are regular in `z₁`. Every nonzero germ becomes regular
in `z₁` after a linear change of coordinates, of order equal to its order of vanishing at the
origin (the lowest total degree of a nonzero Taylor coefficient). Indeed, if `d` is that order and
`P` is the homogeneous part of degree `d` of the Taylor expansion of `g`, choose `v ≠ 0` with
`P(v) ≠ 0` and a linear automorphism `A` with `A e₁ = v`. The coefficient of `z₁ʲ w⁰` of `g ∘ A` is
the `j`-th Taylor coefficient of `t ↦ g(t v)`, which vanishes for `j < d` and equals `P(v)` for
`j = d`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGerms.comap` and `holomorphicGerms.comapEquiv`.
* `MathlibExt.SeveralComplexVariables.taylorCoeff_cons_zero`: the coefficient of `z₁ʲ w⁰` is the
  `j`-th Taylor coefficient along the `z₁`-axis.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.exists_isRegularInZ1_comapEquiv`: every
  nonzero germ is regular in `z₁` after a linear change of coordinates, of order equal to the order
  of its Taylor series.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Chapter 2, §1.
* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology MvPowerSeries
open scoped Nat

namespace MathlibExt.SeveralComplexVariables

namespace holomorphicGerms

variable {m n p : ℕ}

/-! ### Composition with linear maps -/

theorem analyticAt_comp_continuousLinearMap {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) : AnalyticAt ℂ (f ∘ L) 0 :=
  AnalyticAt.comp (by rwa [map_zero]) (L.analyticAt 0)

/-- The germ `g ∘ L` of the composition with a continuous linear map `L : ℂᵐ → ℂⁿ`. -/
def comapFun (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n) :
    holomorphicGerms m :=
  ofAnalyticAt (analyticRep g ∘ L)
    (analyticAt_comp_continuousLinearMap (analyticAt_analyticRep g) L)

private theorem tendsto_continuousLinearMap (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  simpa using L.continuous.tendsto 0

theorem comapFun_ofAnalyticAt (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    comapFun L (ofAnalyticAt f hf) =
      ofAnalyticAt (f ∘ L) (analyticAt_comp_continuousLinearMap hf L) :=
  (ofAnalyticAt_eq_ofAnalyticAt_iff _ _).2
    ((analyticRep_ofAnalyticAt f hf).comp_tendsto (tendsto_continuousLinearMap L))

/-- Composition with a continuous linear map `L : ℂᵐ → ℂⁿ`, as a ring homomorphism
`𝒪_{ℂⁿ,0} → 𝒪_{ℂᵐ,0}`. -/
def comap (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) : holomorphicGerms n →+* holomorphicGerms m where
  toFun := comapFun L
  map_zero' := by
    rw [show (0 : holomorphicGerms n) = ofAnalyticAt (fun _ => 0) analyticAt_const from rfl,
      comapFun_ofAnalyticAt]
    rfl
  map_one' := by
    rw [show (1 : holomorphicGerms n) = ofAnalyticAt (fun _ => 1) analyticAt_const from rfl,
      comapFun_ofAnalyticAt]
    rfl
  map_add' g h := by
    obtain ⟨f₁, h₁, rfl⟩ := exists_eq_ofAnalyticAt g
    obtain ⟨f₂, h₂, rfl⟩ := exists_eq_ofAnalyticAt h
    rw [show ofAnalyticAt f₁ h₁ + ofAnalyticAt f₂ h₂ = ofAnalyticAt (f₁ + f₂) (h₁.add h₂) from rfl,
      comapFun_ofAnalyticAt, comapFun_ofAnalyticAt, comapFun_ofAnalyticAt]
    rfl
  map_mul' g h := by
    obtain ⟨f₁, h₁, rfl⟩ := exists_eq_ofAnalyticAt g
    obtain ⟨f₂, h₂, rfl⟩ := exists_eq_ofAnalyticAt h
    rw [show ofAnalyticAt f₁ h₁ * ofAnalyticAt f₂ h₂ = ofAnalyticAt (f₁ * f₂) (h₁.mul h₂) from rfl,
      comapFun_ofAnalyticAt, comapFun_ofAnalyticAt, comapFun_ofAnalyticAt]
    rfl

@[simp]
theorem comap_ofAnalyticAt (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    comap L (ofAnalyticAt f hf) =
      ofAnalyticAt (f ∘ L) (analyticAt_comp_continuousLinearMap hf L) :=
  comapFun_ofAnalyticAt L f hf

theorem taylorMap_comap (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n) :
    taylorMap (comap L g) = taylorSeries (analyticRep g ∘ L) :=
  taylorMap_ofAnalyticAt _ (analyticAt_comp_continuousLinearMap (analyticAt_analyticRep g) L)

theorem comap_comp (L₁ : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (L₂ : (Fin p → ℂ) →L[ℂ] (Fin m → ℂ))
    (g : holomorphicGerms n) : comap L₂ (comap L₁ g) = comap (L₁.comp L₂) g := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_ofAnalyticAt g
  simp only [comap_ofAnalyticAt]
  rfl

theorem comap_id (g : holomorphicGerms n) : comap (ContinuousLinearMap.id ℂ (Fin n → ℂ)) g = g := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_ofAnalyticAt g
  simp only [comap_ofAnalyticAt]
  rfl

/-- A linear change of coordinates `A` of `ℂⁿ` induces the ring automorphism `g ↦ g ∘ A` of
`𝒪_{ℂⁿ,0}`. -/
def comapEquiv (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) : holomorphicGerms n ≃+* holomorphicGerms n where
  toFun := comap (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
  invFun := comap (A.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
  left_inv g := by
    rw [comap_comp, show ((A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).comp
      (A.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) = ContinuousLinearMap.id ℂ _ by ext; simp,
      comap_id]
  right_inv g := by
    rw [comap_comp, show ((A.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).comp
      (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) = ContinuousLinearMap.id ℂ _ by ext; simp,
      comap_id]
  map_mul' := map_mul _
  map_add' := map_add _

theorem comapEquiv_apply (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n) :
    comapEquiv A g = comap (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) g :=
  rfl

end holomorphicGerms

/-! ### Coefficients along the first axis -/

variable {n : ℕ}

private theorem degree_cons_zero (j : ℕ) : (Finsupp.cons j (0 : Fin n →₀ ℕ)).degree = j := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

private theorem exponentOf_eq_cons_zero_iff {j : ℕ} (t : Fin j → Fin (n + 1)) :
    exponentOf t = Finsupp.cons j 0 ↔ t = fun _ => 0 := by
  constructor
  · intro h
    funext s
    by_contra hs
    have h1 := DFunLike.congr_fun h (t s)
    rw [exponentOf_apply] at h1
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hs
    rw [← hi, Finsupp.cons_succ, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at h1
    exact h1 (Finset.mem_univ s) hi.symm
  · rintro rfl
    ext i
    rw [exponentOf_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp
    · rw [Finsupp.cons_succ]
      simp [(Fin.succ_ne_zero i).symm]

/-- The Taylor coefficient of `z₁ʲ w⁰` is the `j`-th Taylor coefficient along the `z₁`-axis. -/
theorem taylorCoeff_cons_zero (f : (Fin (n + 1) → ℂ) → ℂ) (j : ℕ) :
    taylorCoeff f (Finsupp.cons j 0) =
      (j ! : ℂ)⁻¹ * iteratedFDeriv ℂ j f 0 fun _ => Pi.single 0 1 := by
  classical
  rw [taylorCoeff]
  generalize hd : (Finsupp.cons j (0 : Fin n →₀ ℕ)).degree = d
  obtain rfl : d = j := by rw [← hd, degree_cons_zero]
  rw [Finset.filter_congr fun t _ => exponentOf_eq_cons_zero_iff t, Finset.filter_eq',
    ite_eq_left (Finset.mem_univ _), Finset.sum_singleton]

/-! ### Regularity after a linear change of coordinates -/

namespace holomorphicGerms

private theorem taylorCoeff_comp_cons_zero {f : (Fin (n + 1) → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (A : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ)) (v : Fin (n + 1) → ℂ)
    (hA : A (Pi.single 0 1) = v) (j : ℕ) :
    taylorCoeff (f ∘ (A : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))) (Finsupp.cons j 0) =
      MvPolynomial.eval v (taylorHomogeneousPart f j) := by
  rw [taylorCoeff_cons_zero, eval_taylorHomogeneousPart,
    ← iteratedDeriv_comp_smul_eq (analyticAt_comp_continuousLinearMap hf _),
    ← iteratedDeriv_comp_smul_eq hf]
  congr 2
  funext t
  simp [hA]

/-- **Regularity after a linear change of coordinates.** A nonzero convergent germ `g` at the
origin of `ℂⁿ⁺¹` becomes regular in `z₁`, of order equal to the order of its Taylor series, after a
linear change of coordinates. -/
theorem exists_isRegularInZ1_comapEquiv {g : holomorphicGerms (n + 1)} (hg : g ≠ 0) :
    ∃ (A : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ)) (k : ℕ),
      IsRegularInZ1 (comapEquiv A g) k ∧ ((k : ℕ) : ℕ∞) = (taylorMap g).order := by
  classical
  set f := analyticRep g
  have hf : AnalyticAt ℂ f 0 := analyticAt_analyticRep g
  have hΦ : taylorMap g ≠ 0 := fun h => hg (taylorMap_injective (h.trans (map_zero _).symm))
  set d := (taylorMap g).order.toNat
  have hd : (d : ℕ∞) = (taylorMap g).order := ne_zero_iff_order_finite.1 hΦ
  obtain ⟨m₀, hm₀, hm₀d⟩ := exists_coeff_ne_zero_and_order hd
  have hlow : ∀ m : Fin (n + 1) →₀ ℕ, m.degree < d → taylorCoeff f m = 0 := fun m hm =>
    coeff_of_lt_order (by rw [← hd]; exact_mod_cast hm)
  have hhom : ∀ j < d, taylorHomogeneousPart f j = 0 := by
    intro j hj
    ext m
    rw [coeff_taylorHomogeneousPart]
    split_ifs with h
    · simpa using hlow m (h ▸ hj)
    · simp
  have hP : taylorHomogeneousPart f d ≠ 0 := by
    intro h
    have h1 := congrArg (fun P : MvPolynomial (Fin (n + 1)) ℂ => P.coeff m₀) h
    simp only [coeff_taylorHomogeneousPart] at h1
    rw [ite_eq_left (by exact_mod_cast hm₀d.trans hd.symm)] at h1
    exact hm₀ (by rw [coeff_taylorMap]; simpa using h1)
  -- a nonzero direction on which the leading homogeneous part does not vanish
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧
      MvPolynomial.eval v (taylorHomogeneousPart f d) ≠ 0 := by
    obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w (taylorHomogeneousPart f d) ≠ 0 := by
      by_contra! h
      exact hP (MvPolynomial.funext fun w => by rw [h w, map_zero])
    by_cases hd0 : d = 0
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, ?_⟩
      rw [hd0] at hw ⊢
      rw [eval_taylorHomogeneousPart, iteratedFDeriv_zero_apply] at hw ⊢
      exact hw
    · refine ⟨w, fun hw0 => hw ?_, hw⟩
      rw [hw0, eval_taylorHomogeneousPart]
      have hz : (fun _ : Fin d => (0 : Fin (n + 1) → ℂ)) = 0 := rfl
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
      rw [hz, ContinuousMultilinearMap.map_zero, mul_zero]
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℂ)
    (x := (Pi.single 0 1 : Fin (n + 1) → ℂ)) (fun h => by simpa using congrFun h 0) hv0
  have hcoeff : ∀ j, coeff (Finsupp.cons j 0) (taylorMap (comapEquiv A g)) =
      MvPolynomial.eval v (taylorHomogeneousPart f j) := fun j => by
    rw [comapEquiv_apply, taylorMap_comap, coeff_taylorSeries,
      taylorCoeff_comp_cons_zero hf A v hA j]
  refine ⟨A, d, ⟨fun j hj => by rw [hcoeff, hhom j hj, map_zero], by rwa [hcoeff]⟩, hd⟩

end holomorphicGerms

end MathlibExt.SeveralComplexVariables

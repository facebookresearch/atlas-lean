/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.LinearChange
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished

import MathlibExt.Analysis.Complex.WeierstrassPreparation
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The Weierstrass preparation theorem for convergent power series germs

Write `𝒪ₙ = holomorphicGerms n` for the ring of convergent germs at the origin of `ℂⁿ`. A
polynomial `P = z₁ᵏ + a_{k-1} z₁ᵏ⁻¹ + ⋯ + a₀` with coefficients `aⱼ ∈ 𝒪ₙ` vanishing at the origin is
a *Weierstrass polynomial* of degree `k`; it defines a germ in `(z₁, w) ∈ ℂ × ℂⁿ` through the ring
homomorphism `holomorphicGerms.polyEmbed : 𝒪ₙ[X] →+* 𝒪ₙ₊₁` sending `X` to the coordinate `z₁` and
a coefficient `a` to the germ of `(z₁, w) ↦ a(w)`.

**Weierstrass preparation theorem.** If `g ∈ 𝒪ₙ₊₁` is regular of order `k` in `z₁`, then
`g = u P` for a unit `u ∈ 𝒪ₙ₊₁` and a Weierstrass polynomial `P` of degree `k`, and `u` and `P` are
unique.

Existence is deduced from the function form of the theorem already in this library
(`MathlibExt.Analysis.Complex.WeierstrassPreparationWanted.weierstrass_preparation`, stated on
`E × ℂ` with the distinguished variable last). Uniqueness follows from the uniqueness in the
Weierstrass division theorem, applied to the division of `z₁ᵏ` by `g`.

The Taylor series of `polyEmbed P` is computed: under the identification of power series in
`(z₁, w)` with power series in `z₁` over power series in `w`, it is the image of `P` with
coefficients replaced by their Taylor series. In particular `polyEmbed` is injective.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGerms.tailMap`, `holomorphicGerms.z1` and
  `holomorphicGerms.polyEmbed`, with `holomorphicGerms.z1Coeff_taylorMap_polyEmbed` and
  `holomorphicGerms.polyEmbed_injective`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.IsWeierstrassPolynomial` (Mathlib's
  `Polynomial.IsDistinguishedAt` at the maximal ideal, with a degree) and
  `holomorphicGerms.isWeierstrassPolynomial_iff`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.exists_weierstrass_preparation` and
  `holomorphicGerms.weierstrass_preparation_unique`.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Chapter 2, §2.
* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology MvPowerSeries

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-! ### Iterated derivatives of compositions with linear maps -/

/-- For `f` analytic at `0` and a continuous linear map `L`, the iterated derivatives at `0` of
`f ∘ L` are those of `f` composed with `L` in every argument. -/
private theorem iteratedFDeriv_comp_continuousLinearMap_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : F → ℂ}
    (hf : AnalyticAt ℂ f 0) (L : E →L[ℂ] F) (k : ℕ) :
    iteratedFDeriv ℂ k (f ∘ L) 0 = (iteratedFDeriv ℂ k f 0).compContinuousLinearMap fun _ => L := by
  obtain ⟨t, ht, htan⟩ := hf.eventually_analyticAt.exists_mem
  have hs : IsOpen (interior t) := isOpen_interior
  have h0 : (0 : F) ∈ interior t := mem_interior_iff_mem_nhds.2 ht
  have hcont : ContDiffOn ℂ k f (interior t) :=
    AnalyticOnNhd.contDiffOn (fun y hy => htan y (interior_subset hy)) hs.uniqueDiffOn
  have hpre : IsOpen (L ⁻¹' interior t) := hs.preimage L.continuous
  have h0' : L 0 ∈ interior t := by rwa [map_zero]
  have key := L.iteratedFDerivWithin_comp_right hcont hs.uniqueDiffOn hpre.uniqueDiffOn h0'
    (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k hpre (by simpa using h0'), map_zero,
    iteratedFDerivWithin_of_isOpen k hs h0] at key

/-! ### Taylor series of germs independent of `z₁`, and of the coordinate `z₁` -/

/-- The projection `(z₁, w) ↦ w` of `ℂⁿ⁺¹` onto `ℂⁿ`. -/
def tailProj : (Fin (n + 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

@[simp]
theorem tailProj_apply (z : Fin (n + 1) → ℂ) : tailProj z = Fin.tail z :=
  rfl

private theorem tailProj_single_zero : tailProj (Pi.single (0 : Fin (n + 1)) (1 : ℂ)) = 0 := by
  ext i
  simp [Fin.tail, Fin.succ_ne_zero]

private theorem tailProj_single_succ (i : Fin n) :
    tailProj (Pi.single i.succ (1 : ℂ)) = Pi.single i 1 := by
  ext j
  simp [Fin.tail, Pi.single_apply]

private theorem exponentOf_succ_comp {k : ℕ} (j : Fin k → Fin n) :
    exponentOf (Fin.succ ∘ j) = Finsupp.cons 0 (exponentOf j) := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [exponentOf_apply, Finsupp.cons_zero]
    simp [Fin.succ_ne_zero]
  · rw [exponentOf_apply, Finsupp.cons_succ, exponentOf_apply]
    simp

private theorem sum_iteratedFDeriv_tailProj (f : (Fin n → ℂ) → ℂ) (k : ℕ)
    (m : Fin (n + 1) →₀ ℕ) (h0 : m 0 = 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (n + 1) => exponentOf j = m),
        iteratedFDeriv ℂ k f 0 (fun t => tailProj (Pi.single (j t) 1)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n => exponentOf j = Finsupp.tail m),
        iteratedFDeriv ℂ k f 0 (fun t => Pi.single (j t) 1) := by
  classical
  have hm : m = Finsupp.cons 0 (Finsupp.tail m) := by rw [← h0, Finsupp.cons_tail]
  refine (Finset.sum_nbij (fun j' => Fin.succ ∘ j') (fun j' hj' => ?_) (fun a _ b _ hab => ?_)
    (fun j hj => ?_) (fun j' _ => ?_)).symm
  · rw [Finset.mem_filter] at hj' ⊢
    rw [exponentOf_succ_comp, hj'.2, ← hm]
    exact ⟨Finset.mem_univ _, rfl⟩
  · funext t
    exact Fin.succ_injective _ (congrFun hab t)
  · rw [Finset.mem_coe, Finset.mem_filter] at hj
    have hne : ∀ t, j t ≠ 0 := by
      intro t ht
      have h1 := DFunLike.congr_fun hj.2 0
      rw [exponentOf_apply, h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
      exact h1 (Finset.mem_univ t) ht
    refine ⟨fun t => (j t).pred (hne t), ?_, funext fun t => Fin.succ_pred _ _⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 : exponentOf (Fin.succ ∘ fun t => (j t).pred (hne t)) = m := by
      rw [show (Fin.succ ∘ fun t => (j t).pred (hne t)) = j from funext fun t =>
        Fin.succ_pred _ _, hj.2]
    rw [exponentOf_succ_comp] at h2
    rw [← h2, Finsupp.tail_cons]
  · simp only [Function.comp_apply, tailProj_single_succ]

/-- The Taylor coefficients of `(z₁, w) ↦ f(w)`: those of `f` on the multi-indices with no power of
`z₁`, and `0` elsewhere. -/
theorem taylorCoeff_comp_tailProj {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (m : Fin (n + 1) →₀ ℕ) :
    taylorCoeff (f ∘ tailProj) m = if m 0 = 0 then taylorCoeff f (Finsupp.tail m) else 0 := by
  classical
  rw [taylorCoeff, iteratedFDeriv_comp_continuousLinearMap_zero hf]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  split_ifs with h0
  · have hdeg : m.degree = (Finsupp.tail m).degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ, h0, zero_add]
      rfl
    rw [sum_iteratedFDeriv_tailProj f _ m h0, taylorCoeff]
    rw [hdeg]
  · rw [Finset.sum_eq_zero fun j hj => ?_, mul_zero]
    obtain ⟨t, ht⟩ : ∃ t, j t = 0 := by
      have h1 := DFunLike.congr_fun (Finset.mem_filter.1 hj).2 0
      rw [exponentOf_apply] at h1
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (h1.trans_ne h0))
      exact ⟨t, (Finset.mem_filter.1 ht).2⟩
    exact ContinuousMultilinearMap.map_coord_zero _ t (by rw [ht, tailProj_single_zero])

/-- The Taylor series of the coordinate `z₁` is the variable `X 0`. -/
theorem taylorSeries_eval_zero :
    taylorSeries (fun z : Fin (n + 1) → ℂ => z 0) = X 0 := by
  classical
  set L : (Fin (n + 1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hL : (fun z : Fin (n + 1) → ℂ => z 0) = L := rfl
  ext m
  rw [coeff_taylorSeries, coeff_X, taylorCoeff, hL]
  generalize hk : m.degree = k
  rcases k with _ | _ | k
  · obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).1 hk
    rw [ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm]
    simp
  · simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedFDeriv_one_apply, L.fderiv]
    have hexp : ∀ j : Fin 1 → Fin (n + 1), exponentOf j = Finsupp.single (j 0) 1 := fun j => by
      simp [exponentOf]
    by_cases hm : m = Finsupp.single 0 1
    · rw [ite_eq_left hm, Finset.sum_eq_single (fun _ => 0)]
      · simp [L]
      · intro j hj hne
        refine absurd (funext fun t => ?_) hne
        rw [Finset.mem_filter, hexp, hm] at hj
        rw [Subsingleton.elim t 0]
        exact Finsupp.single_left_injective one_ne_zero hj.2
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hexp, hm]⟩) h
    · rw [ite_eq_right hm, Finset.sum_eq_zero fun j hj => ?_]
      rw [Finset.mem_filter, hexp] at hj
      have hj0 : j 0 ≠ 0 := fun h => hm (by rw [← hj.2, h])
      simp [L, hj0]
  · rw [ite_eq_right fun hm => by simp [hm] at hk, Finset.sum_eq_zero fun j _ => ?_, mul_zero]
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [L.fderiv, Function.comp_apply]
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp

theorem analyticAt_apply_zero :
    AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ => z 0) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0).analyticAt 0

namespace holomorphicGerms

/-! ### Polynomials in `z₁` with coefficients in `𝒪ₙ` -/

/-- Germs in `w ∈ ℂⁿ`, viewed as germs in `(z₁, w) ∈ ℂ × ℂⁿ` independent of `z₁`. -/
def tailMap : holomorphicGerms n →+* holomorphicGerms (n + 1) :=
  comap tailProj

theorem taylorMap_tailMap (a : holomorphicGerms n) :
    taylorMap (tailMap a) = embedTail (taylorMap a) := by
  ext m
  rw [tailMap, taylorMap_comap, coeff_taylorSeries,
    taylorCoeff_comp_tailProj (analyticAt_analyticRep a), coeff_embedTail, coeff_taylorMap]

/-- The germ of the coordinate `z₁`. -/
def z1 : holomorphicGerms (n + 1) :=
  ofAnalyticAt (fun z => z 0) analyticAt_apply_zero

@[simp]
theorem taylorMap_z1 : taylorMap (z1 : holomorphicGerms (n + 1)) = X 0 := by
  rw [z1, taylorMap_ofAnalyticAt, taylorSeries_eval_zero]

/-- A polynomial in `z₁` with coefficients in `𝒪ₙ`, as a germ in `(z₁, w) ∈ ℂ × ℂⁿ`. -/
def polyEmbed : Polynomial (holomorphicGerms n) →+* holomorphicGerms (n + 1) :=
  Polynomial.eval₂RingHom tailMap z1

@[simp]
theorem polyEmbed_C (a : holomorphicGerms n) : polyEmbed (Polynomial.C a) = tailMap a :=
  Polynomial.eval₂_C _ _

@[simp]
theorem polyEmbed_X : polyEmbed (Polynomial.X : Polynomial (holomorphicGerms n)) = z1 :=
  Polynomial.eval₂_X _ _

/-- Under `MvPowerSeries.finSuccEquiv`, the Taylor series of `polyEmbed P` is `P` with its
coefficients replaced by their Taylor series. -/
theorem finSuccEquiv_taylorMap_polyEmbed (P : Polynomial (holomorphicGerms n)) :
    finSuccEquiv ℂ n (taylorMap (polyEmbed P)) = (P.map taylorMap : PowerSeries _) := by
  have h : ((finSuccEquiv ℂ n).toRingHom.comp (taylorMap.comp polyEmbed) :
      Polynomial (holomorphicGerms n) →+* PowerSeries (MvPowerSeries (Fin n) ℂ)) =
      Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom taylorMap) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [polyEmbed_C, taylorMap_tailMap, finSuccEquiv_embedTail,
        Polynomial.coeToPowerSeries.ringHom_apply]
    · simp [polyEmbed_X, taylorMap_z1, finSuccEquiv_X_zero,
        Polynomial.coeToPowerSeries.ringHom_apply]
  have h2 := RingHom.congr_fun h P
  simpa [Polynomial.coeToPowerSeries.ringHom_apply] using h2

theorem z1Coeff_taylorMap_polyEmbed (P : Polynomial (holomorphicGerms n)) (j : ℕ) :
    z1Coeff (taylorMap (polyEmbed P)) j = taylorMap (P.coeff j) := by
  rw [z1Coeff, finSuccEquiv_taylorMap_polyEmbed, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem polyEmbed_injective : Function.Injective (polyEmbed (n := n)) := by
  intro P Q h
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j => taylorMap_injective ?_)
  rw [← z1Coeff_taylorMap_polyEmbed, ← z1Coeff_taylorMap_polyEmbed, h]

theorem z1Coeff_taylorMap_polyEmbed_eq_zero {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : P.degree < k) {j : ℕ} (hj : k ≤ j) : z1Coeff (taylorMap (polyEmbed P)) j = 0 := by
  rw [z1Coeff_taylorMap_polyEmbed, Polynomial.coeff_eq_zero_of_degree_lt
    (hP.trans_le (by exact_mod_cast hj)), map_zero]

/-! ### The preparation theorem -/

/-- A Weierstrass polynomial of degree `k`: a polynomial of degree `k` over `𝒪ₙ` that is
distinguished at the maximal ideal, that is, monic with its other coefficients vanishing at the
origin (`isWeierstrassPolynomial_iff`). -/
def IsWeierstrassPolynomial (P : Polynomial (holomorphicGerms n)) (k : ℕ) : Prop :=
  P.IsDistinguishedAt (IsLocalRing.maximalIdeal (holomorphicGerms n)) ∧ P.natDegree = k

theorem isWeierstrassPolynomial_iff {P : Polynomial (holomorphicGerms n)} {k : ℕ} :
    IsWeierstrassPolynomial P k ↔
      P.Monic ∧ P.natDegree = k ∧ ∀ j < k, evalAtZero (P.coeff j) = 0 := by
  simp only [IsWeierstrassPolynomial, maximalIdeal_eq_ker_evalAtZero]
  constructor
  · rintro ⟨⟨⟨hmem⟩, hmon⟩, rfl⟩
    exact ⟨hmon, rfl, fun j hj => RingHom.mem_ker.1 (hmem hj)⟩
  · rintro ⟨hmon, rfl, h⟩
    exact ⟨⟨⟨fun hj => RingHom.mem_ker.2 (h _ hj)⟩, hmon⟩, rfl⟩

theorem IsWeierstrassPolynomial.monic {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) : P.Monic :=
  hP.1.monic

theorem IsWeierstrassPolynomial.natDegree_eq {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) : P.natDegree = k :=
  hP.2

theorem IsWeierstrassPolynomial.evalAtZero_coeff {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) {j : ℕ} (hj : j < k) : evalAtZero (P.coeff j) = 0 :=
  (isWeierstrassPolynomial_iff.1 hP).2.2 j hj

private theorem smul_single_zero (t : ℂ) :
    t • (Pi.single 0 1 : Fin (n + 1) → ℂ) = Fin.cons t 0 := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simp
  · simp [Fin.succ_ne_zero]

/-- **Weierstrass preparation theorem, existence.** If `g` is regular of order `k` in `z₁`, then
`g = u P(z₁)` for a unit `u` and a Weierstrass polynomial `P` of degree `k`. -/
theorem exists_weierstrass_preparation {g : holomorphicGerms (n + 1)} {k : ℕ}
    (hg : IsRegularInZ1 g k) :
    ∃ (u : holomorphicGerms (n + 1)) (P : Polynomial (holomorphicGerms n)),
      IsUnit u ∧ IsWeierstrassPolynomial P k ∧ g = u * polyEmbed P := by
  classical
  set E := Fin n → ℂ
  -- the identification `(w, z₁) ↦ (z₁, w)` of `E × ℂ` with `ℂⁿ⁺¹`
  set e : E × ℂ →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.pi fun i =>
    Fin.cases (motive := fun _ => E × ℂ →L[ℂ] ℂ) (ContinuousLinearMap.snd ℂ E ℂ)
      (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ E ℂ)) i
  have he : ∀ p : E × ℂ, e p = Fin.cons p.2 p.1 := fun p => by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> rfl
  set eInv : (Fin (n + 1) → ℂ) →L[ℂ] E × ℂ :=
    tailProj.prod (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)
  have heInv : ∀ z, e (eInv z) = z := fun z => by
    rw [he]
    exact Fin.cons_self_tail z
  set f₀ := analyticRep g
  have hf₀ : AnalyticAt ℂ f₀ 0 := analyticAt_analyticRep g
  set F : E × ℂ → ℂ := f₀ ∘ e
  have hF : AnalyticAt ℂ F 0 := AnalyticAt.comp (by rwa [map_zero]) (e.analyticAt 0)
  -- the restriction to the `z₁`-axis vanishes to order exactly `k`
  set ψ : ℂ → ℂ := fun t => f₀ (t • Pi.single 0 1)
  have hlin : AnalyticAt ℂ (fun t : ℂ => t • (Pi.single 0 1 : Fin (n + 1) → ℂ)) 0 :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single 0 1 : Fin (n + 1) → ℂ)).analyticAt 0
  have hψ : AnalyticAt ℂ ψ 0 := AnalyticAt.comp (g := f₀) (by rw [zero_smul]; exact hf₀) hlin
  have hderiv : ∀ j, iteratedDeriv j ψ 0 =
      (j.factorial : ℂ) * coeff (Finsupp.cons j 0) (taylorMap g) := fun j => by
    rw [iteratedDeriv_comp_smul_eq hf₀, coeff_taylorMap, taylorCoeff_cons_zero, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast j.factorial_ne_zero), one_mul]
  have hord : analyticOrderAt ψ 0 = k := by
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hψ).2 ⟨fun j hj => ?_, ?_⟩
    · rw [hderiv, hg.1 j hj, mul_zero]
    · rw [hderiv]
      exact mul_ne_zero (by exact_mod_cast k.factorial_ne_zero) hg.2
  obtain ⟨h, hh, hh0, hψh⟩ := (hψ.analyticOrderAt_eq_natCast).1 hord
  have h_order : ∀ᶠ t in 𝓝 (0 : ℂ), F ((0 : E), t) = t ^ k * h t := by
    filter_upwards [hψh] with t ht
    simp only [sub_zero, smul_eq_mul] at ht
    rw [← ht]
    simp only [F, ψ, Function.comp_apply, he, smul_single_zero]
  obtain ⟨a, u, ha, ha0, hu, hu0, U, hUo, hU0, hFU⟩ :=
    MathlibExt.Analysis.Complex.WeierstrassPreparationWanted.weierstrass_preparation hF hh hh0
      h_order
  -- the germs of the factors
  set aG : Fin k → holomorphicGerms n := fun j => ofAnalyticAt (a j) (ha j)
  set P : Polynomial (holomorphicGerms n) :=
    Polynomial.X ^ k + ∑ j : Fin k, Polynomial.C (aG j) * Polynomial.X ^ (j : ℕ)
  have hsum_deg :
      (∑ j : Fin k, Polynomial.C (aG j) * Polynomial.X ^ (j : ℕ)).degree < (k : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt aG
  have hPmonic : P.Monic := Polynomial.monic_X_pow_add hsum_deg
  have hPdeg : P.natDegree = k := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  have hPcoeff : ∀ j < k, evalAtZero (P.coeff j) = 0 := by
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hj.ne, zero_add,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    exact ha0 _
  set uG : holomorphicGerms (n + 1) :=
    ofAnalyticAt (u ∘ eInv) (AnalyticAt.comp (by rwa [map_zero]) (eInv.analyticAt 0))
  have huG : IsUnit uG := by
    rw [isUnit_iff_evalAtZero_ne_zero, evalAtZero_ofAnalyticAt, Function.comp_apply, map_zero]
    exact hu0
  refine ⟨uG, P, huG, isWeierstrassPolynomial_iff.2 ⟨hPmonic, hPdeg, hPcoeff⟩, ?_⟩
  -- compare representatives
  apply Subtype.ext
  have hP : (polyEmbed P : Germ (𝓝 (0 : Fin (n + 1) → ℂ)) ℂ) =
      ((fun z => z 0 ^ k + ∑ j : Fin k, a j (Fin.tail z) * z 0 ^ (j : ℕ) :
        (Fin (n + 1) → ℂ) → ℂ) : Germ (𝓝 (0 : Fin (n + 1) → ℂ)) ℂ) := by
    have hsub : ∀ x : holomorphicGerms (n + 1),
        (x : Germ (𝓝 (0 : Fin (n + 1) → ℂ)) ℂ) = (holomorphicGerms (n + 1)).subtype x :=
      fun _ => rfl
    have hcoe : ∀ f : (Fin (n + 1) → ℂ) → ℂ,
        (f : Germ (𝓝 (0 : Fin (n + 1) → ℂ)) ℂ) = Germ.coeRingHom _ f := fun _ => rfl
    have hfun : (fun z : Fin (n + 1) → ℂ =>
        z 0 ^ k + ∑ j : Fin k, a j (Fin.tail z) * z 0 ^ (j : ℕ)) =
        (fun z => z 0) ^ k + ∑ j : Fin k, (a j ∘ tailProj) * (fun z => z 0) ^ (j : ℕ) := by
      funext z
      simp [Finset.sum_apply]
    rw [hsub, hcoe, hfun]
    simp only [P, map_add, map_pow, map_sum, map_mul, polyEmbed_C, polyEmbed_X, z1, aG, tailMap,
      comap_ofAnalyticAt]
    rfl
  rw [Subring.coe_mul, hP, coe_ofAnalyticAt, ← Germ.coe_mul, ← coe_analyticRep g, Germ.coe_eq]
  have hcont : Tendsto eInv (𝓝 0) (𝓝 0) := by simpa using eInv.continuous.tendsto 0
  filter_upwards [hcont (hUo.mem_nhds hU0)] with z hz
  have h1 := hFU (eInv z) hz
  simp only [F, Function.comp_apply, heInv] at h1
  exact h1

/-- **Weierstrass preparation theorem, uniqueness.** If `g` is regular of order `k` in `z₁` and
`g = u P(z₁) = u' P'(z₁)` with units `u`, `u'` and Weierstrass polynomials `P`, `P'` of degree `k`,
then `u = u'` and `P = P'`. -/
theorem weierstrass_preparation_unique {g : holomorphicGerms (n + 1)} {k : ℕ}
    (hg : IsRegularInZ1 g k) {u u' : holomorphicGerms (n + 1)}
    {P P' : Polynomial (holomorphicGerms n)} (hu : IsUnit u) (hu' : IsUnit u')
    (hP : IsWeierstrassPolynomial P k) (hP' : IsWeierstrassPolynomial P' k)
    (h : g = u * polyEmbed P) (h' : g = u' * polyEmbed P') : u = u' ∧ P = P' := by
  -- `z₁ᵏ = u⁻¹ g + polyEmbed (X ^ k - P)`, a division of `z₁ᵏ` by `g`
  have hdeg : ∀ {Q : Polynomial (holomorphicGerms n)}, IsWeierstrassPolynomial Q k →
      (Polynomial.X ^ k - Q).degree < (k : WithBot ℕ) := fun {Q} hQ => by
    have hk : (Polynomial.X ^ k : Polynomial (holomorphicGerms n)).degree = k :=
      Polynomial.degree_X_pow k
    have hQk : Q.degree = k := by
      rw [Polynomial.degree_eq_natDegree hQ.monic.ne_zero, hQ.natDegree_eq]
    rw [← hk]
    exact Polynomial.degree_sub_lt_left (hk.trans hQk.symm) (pow_ne_zero k Polynomial.X_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_pow, hQ.monic.leadingCoeff])
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨U', rfl⟩ := hu'
  have key : ∀ (V : (holomorphicGerms (n + 1))ˣ) (Q : Polynomial (holomorphicGerms n)),
      g = V * polyEmbed Q →
        z1 ^ k = ((V⁻¹ : (holomorphicGerms (n + 1))ˣ) : holomorphicGerms (n + 1)) * g +
          polyEmbed (Polynomial.X ^ k - Q) := by
    intro V Q hQ
    rw [hQ, ← mul_assoc, Units.inv_mul, one_mul, map_sub, map_pow, polyEmbed_X]
    ring
  obtain ⟨h1, h2⟩ := weierstrass_division_unique hg
    (fun j hj => z1Coeff_taylorMap_polyEmbed_eq_zero (hdeg hP) hj)
    (fun j hj => z1Coeff_taylorMap_polyEmbed_eq_zero (hdeg hP') hj)
    ((key U P h).symm.trans (key U' P' h'))
  refine ⟨?_, sub_right_injective (polyEmbed_injective h2)⟩
  rw [inv_inj.1 (Units.ext h1)]

end holomorphicGerms

end MathlibExt.SeveralComplexVariables

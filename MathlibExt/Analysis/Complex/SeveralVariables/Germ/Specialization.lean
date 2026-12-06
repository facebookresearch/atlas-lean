/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.ZeroSet
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Specializing polynomials over convergent germs at points

A polynomial `Q ∈ 𝒪ₙ[X]` with coefficients convergent germs at the origin of `ℂⁿ` has, for each
point `w ∈ ℂⁿ`, a specialization `holomorphicGerms.specAt Q w ∈ ℂ[X]`: evaluate representatives of
the coefficients at `w`. It depends on the chosen representatives, but only away from the origin:
every polynomial identity among finitely many polynomials over `𝒪ₙ` holds for their
specializations at all `w` near `0`.

We prove this for products, compositions, the combinations `∑_{i<m} tⁱ Rᵢ` with `t ∈ ℕ`, and
resultants taken with formal degrees (`holomorphicGerms.eventually_analyticRep_resultant`); we
show that the representative of the germ `Q(z₁)` is, near the origin, `(z₁, w) ↦ (specAt Q w)(z₁)`;
and we bound the roots of the specializations of a Weierstrass polynomial: they tend to `0` with
`w`.

The **fibre lemma** (`holomorphicGerms.exists_fiber_point`) is the geometric input of the analytic
Nullstellensatz. Let `P` be a Weierstrass polynomial of degree `k`, `R₀, …, R_{m-1}` polynomials
of degree at most `N`, and `J` an ideal of `𝒪ₙ` containing the resultants, taken with formal
degrees `k` and `N`, of `P` with the combinations `∑_{i<m} tⁱ Rᵢ`, `t ∈ ℕ`. Then for every small
`w ∈ Z(J)` there is a small root `ξ` of `P_w` at which all the `Rᵢ,w` vanish. Otherwise a
combination with `t` avoiding finitely many values would have no root in common with `P_w`, so its
resultant with `P_w` would not vanish at `w`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGerms.specAt` and
  `holomorphicGerms.eventually_analyticRep_polyEmbed`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.eventually_analyticRep_resultant`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.eventually_norm_lt_of_eval_specAt_eq_zero`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.exists_fiber_point`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology Polynomial

namespace MathlibExt.SeveralComplexVariables

namespace holomorphicGerms

variable {n : ℕ}

/-! ### Lifting polynomials to representatives -/

/-- The polynomial over functions `ℂⁿ → ℂ` whose coefficients are the chosen representatives of the
nonzero coefficients of `Q`. -/
def liftPoly (Q : Polynomial (holomorphicGerms n)) : Polynomial ((Fin n → ℂ) → ℂ) :=
  Q.sum fun j a => C (analyticRep a) * X ^ j

/-- The coefficient of `liftPoly Q` in degree `j` is the chosen representative of the coefficient
of `Q` if that coefficient is nonzero, and `0` otherwise. -/
theorem coeff_liftPoly (Q : Polynomial (holomorphicGerms n)) (j : ℕ) :
    (liftPoly Q).coeff j = if j ∈ Q.support then analyticRep (Q.coeff j) else 0 := by
  classical
  rw [liftPoly, Polynomial.sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

/-- The degree of `liftPoly Q` is at most the degree of `Q`. -/
theorem natDegree_liftPoly_le (Q : Polynomial (holomorphicGerms n)) :
    (liftPoly Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  rw [coeff_liftPoly, ite_eq_right fun h => absurd (le_natDegree_of_mem_supp j h) (not_le.2 hj)]

/-- Taking germs at the origin of the coefficients of `liftPoly Q` gives back `Q`, as a polynomial
over the germs of functions at the origin. -/
theorem map_coeRingHom_liftPoly (Q : Polynomial (holomorphicGerms n)) :
    (liftPoly Q).map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) =
      Q.map (holomorphicGerms n).subtype := by
  ext j
  rw [coeff_map, coeff_map, coeff_liftPoly]
  split_ifs with h
  · exact coe_analyticRep _
  · rw [notMem_support_iff.1 h, map_zero, map_zero]

/-- The specialization of `Q` at `w`: the representatives of its nonzero coefficients evaluated at
`w`. -/
def specAt (Q : Polynomial (holomorphicGerms n)) (w : Fin n → ℂ) : Polynomial ℂ :=
  (liftPoly Q).map (Pi.evalRingHom (fun _ : Fin n → ℂ => ℂ) w)

/-- The coefficient of `specAt Q w` in degree `j` is the coefficient of `liftPoly Q` in degree `j`
evaluated at `w`. -/
theorem coeff_specAt (Q : Polynomial (holomorphicGerms n)) (w : Fin n → ℂ) (j : ℕ) :
    (specAt Q w).coeff j = (liftPoly Q).coeff j w := by
  rw [specAt, coeff_map]
  rfl

/-- The degree of the specialization `specAt Q w` is at most the degree of `Q`, for every `w`. -/
theorem natDegree_specAt_le (Q : Polynomial (holomorphicGerms n)) (w : Fin n → ℂ) :
    (specAt Q w).natDegree ≤ Q.natDegree :=
  natDegree_map_le.trans (natDegree_liftPoly_le Q)

/-- Two polynomials over functions with the same image over germs at the origin have the same
specializations at all points near the origin. -/
theorem eventually_map_eval_eq {F G : Polynomial ((Fin n → ℂ) → ℂ)}
    (h : F.map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) = G.map (Germ.coeRingHom _)) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), F.map (Pi.evalRingHom _ w) = G.map (Pi.evalRingHom _ w) := by
  classical
  have hc : ∀ j ∈ F.support ∪ G.support, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), F.coeff j w = G.coeff j w :=
    fun j _ => by
      have := congrArg (fun p => p.coeff j) h
      simp only [coeff_map] at this
      exact Germ.coe_eq.1 this
  filter_upwards [(Finset.eventually_all _).2 hc] with w hw
  ext j
  rw [coeff_map, coeff_map]
  by_cases hj : j ∈ F.support ∪ G.support
  · exact hw j hj
  · simp only [Finset.mem_union, mem_support_iff, not_or, not_not] at hj
    rw [hj.1, hj.2]

/-- A polynomial over functions whose image over germs at the origin is `Q` has, at all points near
the origin, the same specialization as `Q`. -/
theorem eventually_map_eval_eq_specAt {F : Polynomial ((Fin n → ℂ) → ℂ)}
    {Q : Polynomial (holomorphicGerms n)}
    (h : F.map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) = Q.map (holomorphicGerms n).subtype) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), F.map (Pi.evalRingHom _ w) = specAt Q w :=
  eventually_map_eval_eq (h.trans (map_coeRingHom_liftPoly Q).symm)

/-- Near the origin, the specialization of a product is the product of the specializations:
`specAt (A * B) w = specAt A w * specAt B w`. -/
theorem eventually_specAt_mul (A B : Polynomial (holomorphicGerms n)) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), specAt (A * B) w = specAt A w * specAt B w := by
  filter_upwards [eventually_map_eval_eq_specAt (F := liftPoly A * liftPoly B) (Q := A * B)
    (by rw [Polynomial.map_mul, Polynomial.map_mul, map_coeRingHom_liftPoly,
      map_coeRingHom_liftPoly])] with w hw
  rw [← hw, Polynomial.map_mul]
  rfl

/-- Near the origin, the specialization of a composition is the composition of the
specializations: `specAt (A.comp B) w = (specAt A w).comp (specAt B w)`. -/
theorem eventually_specAt_comp (A B : Polynomial (holomorphicGerms n)) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), specAt (A.comp B) w = (specAt A w).comp (specAt B w) := by
  filter_upwards [eventually_map_eval_eq_specAt (F := (liftPoly A).comp (liftPoly B))
    (Q := A.comp B) (by rw [map_comp, map_comp, map_coeRingHom_liftPoly,
      map_coeRingHom_liftPoly])] with w hw
  rw [← hw, map_comp]
  rfl

/-- Near the origin, the specialization of the combination `∑_{i<m} tⁱ Rᵢ`, for a natural number
`t`, is `∑_{i<m} tⁱ (specAt Rᵢ w)`. -/
theorem eventually_specAt_comb {m : ℕ} (R : Fin m → Polynomial (holomorphicGerms n)) (t : ℕ) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      specAt (∑ i : Fin m, C ((t : holomorphicGerms n) ^ (i : ℕ)) * R i) w =
        ∑ i : Fin m, C ((t : ℂ) ^ (i : ℕ)) * specAt (R i) w := by
  filter_upwards [eventually_map_eval_eq_specAt
    (F := ∑ i : Fin m, C ((t : (Fin n → ℂ) → ℂ) ^ (i : ℕ)) * liftPoly (R i))
    (Q := ∑ i : Fin m, C ((t : holomorphicGerms n) ^ (i : ℕ)) * R i)
    (by simp only [Polynomial.map_sum, Polynomial.map_mul, map_pow,
      map_natCast, Polynomial.map_pow, Polynomial.map_natCast, map_coeRingHom_liftPoly])] with w hw
  rw [← hw]
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_pow, map_natCast,
    Polynomial.map_pow, Polynomial.map_natCast, specAt]

/-- The representative of the resultant of two polynomials over `𝒪ₙ`, taken with formal degrees `k`
and `N`, is near the origin the resultant of their specializations with the same formal degrees. -/
theorem eventually_analyticRep_resultant (P Q : Polynomial (holomorphicGerms n)) (k N : ℕ) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      analyticRep (P.resultant Q k N) w = (specAt P w).resultant (specAt Q w) k N := by
  have h : (((liftPoly P).resultant (liftPoly Q) k N : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = (P.resultant Q k N : holomorphicGerms n) := by
    change Germ.coeRingHom _ _ = (holomorphicGerms n).subtype _
    rw [← resultant_map_map, ← resultant_map_map, map_coeRingHom_liftPoly,
      map_coeRingHom_liftPoly]
  filter_upwards [analyticRep_eventuallyEq_iff.2 h] with w hw
  rw [hw, specAt, specAt, resultant_map_map]
  rfl

/-! ### Representatives of polynomials in `z₁` -/

/-- Near the origin, the representative of `Q(z₁)` is `(z₁, w) ↦ (specAt Q w)(z₁)`. -/
theorem eventually_analyticRep_polyEmbed (Q : Polynomial (holomorphicGerms n)) :
    ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
      analyticRep (polyEmbed Q) z = (specAt Q (Fin.tail z)).eval (z 0) := by
  classical
  have hgerm : analyticRep (polyEmbed Q) =ᶠ[𝓝 0] ∑ j ∈ Finset.range (Q.natDegree + 1),
      (analyticRep (Q.coeff j) ∘ tailProj) * (fun z : Fin (n + 1) → ℂ => z 0) ^ j := by
    rw [analyticRep_eventuallyEq_iff]
    change Germ.coeRingHom _ _ = (holomorphicGerms (n + 1)).subtype (Q.eval₂ tailMap z1)
    rw [eval₂_eq_sum_range, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow]
    rfl
  have htail : Tendsto (tailProj (n := n)) (𝓝 0) (𝓝 0) :=
    (tailProj (n := n)).continuous.tendsto' 0 0 (map_zero _)
  have hz : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
      analyticRep (0 : holomorphicGerms n) (tailProj z) = 0 :=
    htail.eventually (analyticRep_zero_eventuallyEq (n := n))
  filter_upwards [hgerm, hz] with z h1 h2
  rw [h1, eval_eq_sum_range' (n := Q.natDegree + 1)
    (Nat.lt_succ_of_le (natDegree_specAt_le Q _))]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply, coeff_specAt,
    coeff_liftPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · rw [notMem_support_iff.1 hj, h2, zero_mul, Pi.zero_apply, zero_mul]

/-! ### Roots of specialized Weierstrass polynomials -/

/-- Near the origin, the specializations of a Weierstrass polynomial of degree `k` are monic of
degree `k`. -/
theorem eventually_specAt_monic {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), (specAt P w).Monic ∧ (specAt P w).natDegree = k := by
  have hk : P.coeff k = 1 := by
    rw [← hP.natDegree_eq]
    exact hP.monic.coeff_natDegree
  have hsupp : k ∈ P.support := by
    rw [mem_support_iff, hk]
    exact one_ne_zero
  filter_upwards [analyticRep_one_eventuallyEq (n := n)] with w hw
  have hc : (specAt P w).coeff k = 1 := by
    rw [coeff_specAt, coeff_liftPoly, ite_eq_left hsupp, hk, hw, Pi.one_apply]
  have hdeg : (specAt P w).natDegree = k :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_specAt_le P w).trans hP.natDegree_eq.le)
      (by rw [hc]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hc], hdeg⟩

private theorem eventually_norm_lt_of_eval_specAt_eq_zero_aux
    {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ ξ : ℂ, (specAt P w).eval ξ = 0 → ‖ξ‖ < ε := by
  classical
  set δ : ℝ := ε ^ k / (k + 1) with hδdef
  have hεk : 0 < ε ^ k := pow_pos hε k
  have hδ : 0 < δ := by positivity
  have hsmall : ∀ j ∈ Finset.range k,
      ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ‖(specAt P w).coeff j‖ < δ := by
    intro j hj
    have hcont : ContinuousAt (analyticRep (P.coeff j)) 0 :=
      (analyticAt_analyticRep _).continuousAt
    have h0 : analyticRep (P.coeff j) 0 = 0 := by
      rw [← evalAtZero_eq_analyticRep]
      exact hP.evalAtZero_coeff (Finset.mem_range.1 hj)
    rw [ContinuousAt, h0] at hcont
    filter_upwards [hcont (Metric.ball_mem_nhds 0 hδ)] with w hw
    rw [coeff_specAt, coeff_liftPoly]
    split_ifs
    · simpa using hw
    · simpa using hδ
  filter_upwards [(Finset.eventually_all _).2 hsmall, eventually_specAt_monic hP] with w hw hm ξ hξ
  by_contra hlt
  have hge : ε ≤ ‖ξ‖ := not_lt.1 hlt
  have hdeg : (specAt P w).natDegree < k + 1 := by rw [hm.2]; exact Nat.lt_succ_self k
  have hl : (specAt P w).coeff k = 1 := by
    rw [← hm.2]
    exact hm.1.coeff_natDegree
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, hl, one_mul] at hξ
  have hkey : ‖ξ‖ ^ k ≤ ∑ i ∈ Finset.range k, δ * ‖ξ‖ ^ i := by
    have h : ξ ^ k = -∑ i ∈ Finset.range k, (specAt P w).coeff i * ξ ^ i := by
      linear_combination hξ
    rw [← norm_pow, h, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hw i hi).le (by positivity)
  have hkδ : (k : ℝ) * δ < ε ^ k := by
    rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rcases le_or_gt ‖ξ‖ 1 with h1 | h1
  · have hs : ∑ i ∈ Finset.range k, δ * ‖ξ‖ ^ i ≤ k * δ := by
      calc ∑ i ∈ Finset.range k, δ * ‖ξ‖ ^ i ≤ ∑ _i ∈ Finset.range k, δ :=
            Finset.sum_le_sum fun i _ =>
              mul_le_of_le_one_right hδ.le (pow_le_one₀ (norm_nonneg _) h1)
        _ = k * δ := by simp
    have := pow_le_pow_left₀ hε.le hge k
    linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num at hkey
    have hs : ∑ i ∈ Finset.range k, δ * ‖ξ‖ ^ i ≤ k * δ * ‖ξ‖ ^ (k - 1) := by
      calc ∑ i ∈ Finset.range k, δ * ‖ξ‖ ^ i ≤ ∑ _i ∈ Finset.range k, δ * ‖ξ‖ ^ (k - 1) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)) hδ.le
        _ = k * δ * ‖ξ‖ ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have hpow : ‖ξ‖ ^ k = ‖ξ‖ * ‖ξ‖ ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpos : 0 < ‖ξ‖ ^ (k - 1) := by positivity
    have h2 : ‖ξ‖ ≤ k * δ := by nlinarith
    have := pow_le_one₀ hε.le hε1 (n := k)
    linarith

/-- **Root bound.** The roots of the specializations at `w` of a Weierstrass polynomial tend to `0`
as `w` tends to `0`. -/
theorem eventually_norm_lt_of_eval_specAt_eq_zero {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ ξ : ℂ, (specAt P w).eval ξ = 0 → ‖ξ‖ < ε := by
  filter_upwards [eventually_norm_lt_of_eval_specAt_eq_zero_aux hP (lt_min hε one_pos)
    (min_le_right _ _)] with w hw ξ hξ
  exact (hw ξ hξ).trans_le (min_le_left _ _)

/-! ### The fibre lemma -/

/-- The polynomial `∑ᵢ aᵢ Xⁱ` with coefficients `a : Fin m → ℂ` is nonzero if some `aᵢ` is. -/
private theorem sum_C_mul_X_pow_ne_zero {m : ℕ} {a : Fin m → ℂ} {i : Fin m} (hi : a i ≠ 0) :
    (∑ j : Fin m, C (a j) * X ^ (j : ℕ)) ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (fun p : Polynomial ℂ => p.coeff i) h
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (Fin.ext h.symm))
    (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl] at h1
  exact hi h1

/-- **Fibre lemma.** Let `P` be a Weierstrass polynomial of degree `k`, let `R₀, …, R_{m-1}` be
polynomials of degree `≤ N` over `𝒪ₙ`, and let `J` be an ideal of `𝒪ₙ` containing the resultants,
taken with formal degrees `k` and `N`, of `P` with all the combinations `∑_{i<m} tⁱ Rᵢ`, `t ∈ ℕ`.
Then for every `ε > 0` and every `w` close to the origin in the zero set of `J`, the specialization
`P_w` has a root `ξ` with `‖ξ‖ < ε` at which every `Rᵢ,w` vanishes. -/
theorem exists_fiber_point {P : Polynomial (holomorphicGerms n)} {k : ℕ}
    (hP : IsWeierstrassPolynomial P k) {m : ℕ} (R : Fin m → Polynomial (holomorphicGerms n))
    {N : ℕ} (hN : ∀ i, (R i).natDegree ≤ N) {J : Ideal (holomorphicGerms n)}
    (hJ : ∀ t : ℕ,
      P.resultant (∑ i : Fin m, C ((t : holomorphicGerms n) ^ (i : ℕ)) * R i) k N ∈ J)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), w ∈ zeroSet J →
      ∃ ξ : ℂ, ‖ξ‖ < ε ∧ (specAt P w).eval ξ = 0 ∧ ∀ i, (specAt (R i) w).eval ξ = 0 := by
  classical
  set T := Finset.range (k * m + 1)
  set Rt : ℕ → Polynomial (holomorphicGerms n) :=
    fun t => ∑ i : Fin m, C ((t : holomorphicGerms n) ^ (i : ℕ)) * R i
  have hres : ∀ t ∈ T, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      analyticRep (P.resultant (Rt t) k N) w = (specAt P w).resultant (specAt (Rt t) w) k N :=
    fun t _ => eventually_analyticRep_resultant P (Rt t) k N
  have hcomb : ∀ t ∈ T, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      specAt (Rt t) w = ∑ i : Fin m, C ((t : ℂ) ^ (i : ℕ)) * specAt (R i) w :=
    fun t _ => eventually_specAt_comb R t
  have hvan : ∀ t ∈ T, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      w ∈ zeroSet J → analyticRep (P.resultant (Rt t) k N) w = 0 :=
    fun t _ => le_vanishingIdeal_zeroSet J (hJ t)
  filter_upwards [eventually_norm_lt_of_eval_specAt_eq_zero hP hε, eventually_specAt_monic hP,
    (Finset.eventually_all _).2 hres, (Finset.eventually_all _).2 hcomb,
    (Finset.eventually_all _).2 hvan] with w hroot hmon hresw hcombw hvanw hwJ
  by_contra hno
  simp only [not_exists, not_and] at hno
  set Pw := specAt P w
  have hPw0 : Pw ≠ 0 := hmon.1.ne_zero
  -- at every root of `P_w` some `Rᵢ,w` does not vanish
  have hbad : ∀ ξ ∈ Pw.roots, ∃ i, (specAt (R i) w).eval ξ ≠ 0 := by
    intro ξ hξ
    have hξ0 : Pw.eval ξ = 0 := (mem_roots hPw0).1 hξ
    by_contra h
    simp only [not_exists, not_not] at h
    exact hno ξ (hroot ξ hξ0) hξ0 h
  set Qξ : ℂ → Polynomial ℂ := fun ξ => ∑ i : Fin m, C ((specAt (R i) w).eval ξ) * X ^ (i : ℕ)
  have hQ0 : ∀ ξ ∈ Pw.roots, Qξ ξ ≠ 0 := fun ξ hξ => by
    obtain ⟨i, hi⟩ := hbad ξ hξ
    exact sum_C_mul_X_pow_ne_zero hi
  set Pr := (Pw.roots.map Qξ).prod
  have hPr0 : Pr ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨ξ, hξ, hξ0⟩ := Multiset.mem_map.1 h
    exact hQ0 ξ hξ hξ0
  have hPrdeg : Pr.natDegree ≤ k * m := by
    refine (natDegree_multiset_prod_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ m fun x hx => ?_).trans ?_
    · obtain ⟨ξ, -, rfl⟩ := Multiset.mem_map.1 hx
      exact natDegree_le_of_degree_le (degree_sum_fin_lt _).le
    · rw [Multiset.card_map, smul_eq_mul, ← hmon.2]
      exact Nat.mul_le_mul_right m (card_roots' Pw)
  -- choose `t ∈ T` with `Pr(t) ≠ 0`
  obtain ⟨t, htT, htroot⟩ : ∃ t ∈ T.image (fun t : ℕ => (t : ℂ)), t ∉ Pr.roots.toFinset := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact (Multiset.toFinset_card_le _).trans_lt
      (Nat.lt_succ_of_le ((card_roots' _).trans hPrdeg))
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 htT
  have hPrt : Pr.eval (t : ℂ) ≠ 0 := fun h =>
    htroot (Multiset.mem_toFinset.2 ((mem_roots hPr0).2 h))
  -- the combination `R_t` has no root in common with `P_w`
  have hRt : ∀ ξ ∈ Pw.roots, (specAt (Rt t) w).eval ξ ≠ 0 := by
    intro ξ hξ h
    apply hPrt
    rw [eval_multiset_prod]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨ξ, hξ, rfl⟩, ?_⟩)
    rw [hcombw t ht] at h
    rw [← h]
    simp only [Qξ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcop : IsCoprime Pw (specAt (Rt t) w) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun a => ?_
    by_cases ha : Pw.eval a = 0
    · exact Or.inr (by simpa using hRt a ((mem_roots hPw0).2 ha))
    · exact Or.inl (by simpa using ha)
  have hne : Pw.resultant (specAt (Rt t) w) ≠ 0 := resultant_ne_zero _ _ hcop
  -- compare the resultants with the fixed degrees `k` and `N`
  have hdegR : (specAt (Rt t) w).natDegree ≤ N := by
    rw [hcombw t ht]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_le _ _).trans ((natDegree_specAt_le _ _).trans (hN i))
  have hkN : Pw.resultant (specAt (Rt t) w) k N = Pw.resultant (specAt (Rt t) w) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hdegR
    have hc : Pw.coeff k = 1 := by
      rw [← hmon.2]
      exact hmon.1.coeff_natDegree
    rw [hd, resultant_add_right_deg _ _ _ _ d le_rfl, hc, one_pow, one_mul, ← hmon.2]
  exact hne (hkN ▸ (hresw t ht).symm.trans (hvanw t ht hwJ))

end holomorphicGerms

end MathlibExt.SeveralComplexVariables

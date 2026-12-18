/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.List.OfFn
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferDegreeBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Structural identifiability from canonical LTI transfer coefficients

This module proves `structuralIdentifiability_iff_invariantFiber`: for an LTI structure with
positive state, output and parameter dimensions, a nonempty open parameter domain and a
positive observation horizon, structural global identifiability, structural local
identifiability and structural unidentifiability are characterized by the invariant fibers of
the canonical numerator and monic-denominator coefficients of the initial-condition and input
transfers.

The proof shows that two parameters give the same output on `[0, τ]` for every admissible input
exactly when they have the same Markov parameters `C Aʲ x₀` and `C Aʲ B`, and that equal Markov
parameters are equivalent to equal transfer functions, hence to equal canonical coefficients.
So every indistinguishable set equals the corresponding invariant fiber.

## References

* J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
  Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10;
  preprint arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (structural
  identifiability definition and the identifiability-testing proposition).
-/

section Analytic

open scoped Matrix Matrix.Norms.Operator

private noncomputable def obsMap {n k : ℕ} (C : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => C *ᵥ (M *ᵥ v)
      map_add' := fun M N => by simp [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun c M => by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_obs {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ v))
      (C *ᵥ (NormedSpace.exp (t • A) *ᵥ (A *ᵥ v))) t := by
  have h := (obsMap C v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)
  have e1 : ((obsMap C v) ∘ fun u : ℝ => NormedSpace.exp (u • A))
      = fun s => C *ᵥ (NormedSpace.exp (s • A) *ᵥ v) := by
    funext s
    simp [obsMap]
  have e2 : obsMap C v (NormedSpace.exp (t • A) * A)
      = C *ᵥ (NormedSpace.exp (t • A) *ᵥ (A *ᵥ v)) := by
    simp [obsMap, Matrix.mulVec_mulVec]
  rw [e1, e2] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem hasSum_obs {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasSum (fun j : ℕ => ((j.factorial : ℝ)⁻¹ * t ^ j) • (C *ᵥ (A ^ j *ᵥ v)))
      (C *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL (obsMap C v)
  simpa [obsMap, smul_pow, Matrix.smul_mulVec, Matrix.mulVec_smul, mul_smul] using h

end Analytic

section Markov

open scoped Matrix

private theorem continuous_obs {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) :
    Continuous fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ v) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_obs A C v t).continuousAt

private theorem mulVec_pow_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : ℕ)
    (w : Fin n → ℝ) : M *ᵥ (M ^ l *ᵥ w) = M ^ (l + 1) *ᵥ w := by
  rw [Matrix.mulVec_mulVec, pow_succ']

private theorem markov_of_eqOn {n k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (A A' : Matrix (Fin n) (Fin n) ℝ) (C C' : Matrix (Fin k) (Fin n) ℝ) (v v' : Fin n → ℝ)
    (h : ∀ t ∈ Set.Ioo 0 τ, C *ᵥ (NormedSpace.exp (t • A) *ᵥ v)
      = C' *ᵥ (NormedSpace.exp (t • A') *ᵥ v')) (l : ℕ) :
    C *ᵥ (A ^ l *ᵥ v) = C' *ᵥ (A' ^ l *ᵥ v') := by
  have hall : ∀ l : ℕ, ∀ t ∈ Set.Ioo 0 τ, C *ᵥ (NormedSpace.exp (t • A) *ᵥ (A ^ l *ᵥ v))
      = C' *ᵥ (NormedSpace.exp (t • A') *ᵥ (A' ^ l *ᵥ v')) := by
    intro l
    induction l with
    | zero => simpa using h
    | succ l ih =>
      intro t ht
      have hev : (fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ (A ^ l *ᵥ v)))
          =ᶠ[nhds t] (fun s : ℝ => C' *ᵥ (NormedSpace.exp (s • A') *ᵥ (A' ^ l *ᵥ v'))) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) ih
      have h1 := hasDerivAt_obs A C (A ^ l *ᵥ v) t
      have h2 := hasDerivAt_obs A' C' (A' ^ l *ᵥ v') t
      have h3 := (h1.congr_of_eventuallyEq hev.symm).unique h2
      rwa [mulVec_pow_mulVec, mulVec_pow_mulVec] at h3
  have hcl := Set.EqOn.closure (hall l) (continuous_obs A C _) (continuous_obs A' C' _)
  rw [closure_Ioo hτ.ne] at hcl
  simpa using hcl (Set.left_mem_Icc.2 hτ.le)

private theorem eq_of_markov {n k : ℕ}
    (A A' : Matrix (Fin n) (Fin n) ℝ) (C C' : Matrix (Fin k) (Fin n) ℝ) (v v' : Fin n → ℝ)
    (h : ∀ l : ℕ, C *ᵥ (A ^ l *ᵥ v) = C' *ᵥ (A' ^ l *ᵥ v')) (t : ℝ) :
    C *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = C' *ᵥ (NormedSpace.exp (t • A') *ᵥ v') := by
  have h1 := hasSum_obs A C v t
  have h2 := hasSum_obs A' C' v' t
  simp only [h] at h1
  exact h1.unique h2

private theorem integral_conv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    ∫ r in (0)..t, C *ᵥ (NormedSpace.exp ((t - r) • A) *ᵥ v)
      = ∫ s in (0)..t, C *ᵥ (NormedSpace.exp (s • A) *ᵥ v) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ => C *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at h
  exact h

private theorem eqOn_of_integral_eq {n k : ℕ} {τ : ℝ}
    (A A' : Matrix (Fin n) (Fin n) ℝ) (C C' : Matrix (Fin k) (Fin n) ℝ) (v v' : Fin n → ℝ)
    (h : ∀ t ∈ Set.Icc 0 τ, ∫ r in (0)..t, C *ᵥ (NormedSpace.exp ((t - r) • A) *ᵥ v)
      = ∫ r in (0)..t, C' *ᵥ (NormedSpace.exp ((t - r) • A') *ᵥ v')) :
    ∀ t ∈ Set.Ioo 0 τ, C *ᵥ (NormedSpace.exp (t • A) *ᵥ v)
      = C' *ᵥ (NormedSpace.exp (t • A') *ᵥ v') := by
  intro t ht
  have hev : (fun u : ℝ => ∫ s in (0)..u, C *ᵥ (NormedSpace.exp (s • A) *ᵥ v))
      =ᶠ[nhds t] (fun u : ℝ => ∫ s in (0)..u, C' *ᵥ (NormedSpace.exp (s • A') *ᵥ v')) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu => by
      dsimp only
      rw [← integral_conv, ← integral_conv]
      exact h u (Set.Ioo_subset_Icc_self hu)
  have h1 := ((continuous_obs A C v).integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := ((continuous_obs A' C' v').integral_hasStrictDerivAt 0 t).hasDerivAt
  exact h1.unique (h2.congr_of_eventuallyEq hev)

private theorem mulVec_single_eq_col {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    M *ᵥ Pi.single j 1 = fun a => M a j := by
  ext a
  simp

private theorem markov_all_of_cols {n m k : ℕ}
    (A A' : Matrix (Fin n) (Fin n) ℝ) (C C' : Matrix (Fin k) (Fin n) ℝ)
    (B B' : Matrix (Fin n) (Fin m) ℝ)
    (h : ∀ (j : Fin m) (l : ℕ), C *ᵥ (A ^ l *ᵥ fun a => B a j)
      = C' *ᵥ (A' ^ l *ᵥ fun a => B' a j)) (w : Fin m → ℝ) (l : ℕ) :
    C *ᵥ (A ^ l *ᵥ (B *ᵥ w)) = C' *ᵥ (A' ^ l *ᵥ (B' *ᵥ w)) := by
  have key : ∀ (D : Matrix (Fin k) (Fin n) ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
      (F : Matrix (Fin n) (Fin m) ℝ) (i : Fin k) (j : Fin m),
      (D * E * F) i j = (D *ᵥ (E *ᵥ fun a => F a j)) i := by
    intro D E F i j
    rw [← mulVec_single_eq_col F j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mulVec_single_eq_col]
  have hM : C * A ^ l * B = C' * A' ^ l * B' := by
    ext i j
    rw [key, key, h j l]
  calc C *ᵥ (A ^ l *ᵥ (B *ᵥ w)) = (C * A ^ l * B) *ᵥ w := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (C' * A' ^ l * B') *ᵥ w := by rw [hM]
    _ = C' *ᵥ (A' ^ l *ᵥ (B' *ᵥ w)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Markov

section Transfer

open scoped Matrix

private theorem natDegree_det_le {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (d : Fin n → ℕ) (h : ∀ i j, (P i j).natDegree ≤ d j) :
    P.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc ((↑↑(Equiv.Perm.sign σ) : Polynomial ℝ) * ∏ i, P (σ i) i).natDegree
      ≤ (∏ i, P (σ i) i).natDegree := by
        have hcast : ((↑↑(Equiv.Perm.sign σ) : ℤ) : Polynomial ℝ)
            = Polynomial.C (((↑(Equiv.Perm.sign σ) : ℤˣ) : ℤ) : ℝ) :=
          (map_intCast _ _).symm
        rw [hcast]
        calc (Polynomial.C _ * ∏ i, P (σ i) i).natDegree
            ≤ (Polynomial.C _).natDegree + (∏ i, P (σ i) i).natDegree :=
              Polynomial.natDegree_mul_le
          _ = (∏ i, P (σ i) i).natDegree := by rw [Polynomial.natDegree_C, zero_add]
    _ ≤ ∑ j, d j := by
        calc (∏ i, P (σ i) i).natDegree ≤ ∑ i, (P (σ i) i).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ j, d j := Finset.sum_le_sum fun i _ => h (σ i) i

private theorem charmat_entry_deg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C) a b).natDegree ≤ 1 := by
  have hentry : (((Polynomial.X : Polynomial ℝ)
      • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) - A.map Polynomial.C) a b)
      = if a = b then (Polynomial.X - Polynomial.C (A a b)) else (-Polynomial.C (A a b)) := by
    by_cases h : a = b
    · simp [h]
    · simp [h]
  rw [hentry]
  by_cases h : a = b
  · simp [h]
  · simp [h]

private theorem sum_update_one_zero {n : ℕ} (j : Fin n) :
    ∑ b : Fin n, Function.update (fun _ => 1) j 0 b = n - 1 := by
  have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  have hadd := Finset.add_sum_erase Finset.univ
    (fun b => Function.update (fun _ => 1) j 0 b) hmem
  rw [← hadd]
  have hself : Function.update (fun _ => 1) j 0 j = 0 := Function.update_self _ _ _
  rw [hself, zero_add]
  have hcongr : ∀ x ∈ Finset.univ.erase j, Function.update (fun _ => 1) j 0 x = 1 := by
    intro x hx
    exact Function.update_of_ne (Finset.mem_erase.mp hx).1 0 _
  have hsum : ∑ x ∈ Finset.univ.erase j, Function.update (fun _ => 1) j 0 x
      = ∑ x ∈ Finset.univ.erase j, 1 := Finset.sum_congr rfl hcongr
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_univ,
    Fintype.card_fin]
  simp

private theorem det_updateCol_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (j : Fin n) :
    (((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C).updateCol j (fun i => Polynomial.C (w i))).det.natDegree
      ≤ n - 1 := by
  calc (((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
        - A.map Polynomial.C).updateCol j (fun i => Polynomial.C (w i))).det.natDegree
      ≤ ∑ b, Function.update (fun _ => 1) j 0 b := by
        refine natDegree_det_le _ _ fun a b => ?_
        rw [Matrix.updateCol_apply]
        split
        · rename_i hb
          subst hb
          simp [Polynomial.natDegree_C, Function.update_self]
        · rename_i hb
          have hdb : Function.update (fun _ => 1) j 0 b = 1 :=
            Function.update_of_ne hb 0 _
          rw [hdb]
          exact charmat_entry_deg A a b
    _ = n - 1 := sum_update_one_zero j

private theorem resolventPoly_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C).map ⇑(algebraMap (Polynomial ℝ) (RatFunc ℝ)))
      = (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ))
        - A.map RatFunc.C := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, map_sub,
    RatFunc.algebraMap_C]
  by_cases h : a = b <;> simp [h, RatFunc.algebraMap_X]

private theorem det_map_algebraMap {n : ℕ} (N : Matrix (Fin n) (Fin n) (Polynomial ℝ)) :
    (N.map ⇑(algebraMap (Polynomial ℝ) (RatFunc ℝ))).det
      = algebraMap (Polynomial ℝ) (RatFunc ℝ) N.det := by
  have h : N.map ⇑(algebraMap (Polynomial ℝ) (RatFunc ℝ))
      = (algebraMap (Polynomial ℝ) (RatFunc ℝ)).mapMatrix N := rfl
  rw [h]
  exact (RingHom.map_det _ _).symm

private theorem inv_mulVec_entry {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (RatFunc ℝ)) (P₀ : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (v : Fin n → RatFunc ℝ) (v' : Fin n → Polynomial ℝ)
    (hM : M = P₀.map ⇑(algebraMap (Polynomial ℝ) (RatFunc ℝ)))
    (hv : ∀ i, v i = algebraMap (Polynomial ℝ) (RatFunc ℝ) (v' i))
    (hD : P₀.det ≠ 0) (l : Fin n) :
    Matrix.mulVec M⁻¹ v l = algebraMap (Polynomial ℝ) (RatFunc ℝ) (P₀.updateCol l v').det
      / algebraMap (Polynomial ℝ) (RatFunc ℝ) P₀.det := by
  have hinj := IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
  have hFD : algebraMap (Polynomial ℝ) (RatFunc ℝ) P₀.det ≠ 0 := by
    intro hcon
    exact hD ((map_eq_zero_iff _ hinj).mp hcon)
  have hdetM : M.det = algebraMap (Polynomial ℝ) (RatFunc ℝ) P₀.det := by
    rw [hM]
    exact det_map_algebraMap P₀
  have hunit : IsUnit M.det := by rw [hdetM]; exact isUnit_iff_ne_zero.mpr hFD
  have hcramer := Matrix.det_smul_inv_mulVec_eq_cramer M v hunit
  have hcongr := congrFun hcramer l
  rw [Matrix.cramer_apply] at hcongr
  have hupd : M.updateCol l v
      = (P₀.updateCol l v').map ⇑(algebraMap (Polynomial ℝ) (RatFunc ℝ)) := by
    rw [hM, Matrix.map_updateCol]
    congr 1
    ext i
    simp only [Function.comp_apply]
    exact hv i
  have hdetUpd : (M.updateCol l v).det
      = algebraMap (Polynomial ℝ) (RatFunc ℝ) (P₀.updateCol l v').det := by
    rw [hupd]
    exact det_map_algebraMap _
  simp only [Pi.smul_apply, smul_eq_mul] at hcongr
  rw [hdetM, hdetUpd] at hcongr
  rw [eq_div_iff hFD, mul_comm]
  exact hcongr

private theorem num_natDegree_le_of_eq_div {P D : Polynomial ℝ} (hD : D ≠ 0)
    {f : RatFunc ℝ} (hf : f = algebraMap (Polynomial ℝ) (RatFunc ℝ) P
      / algebraMap (Polynomial ℝ) (RatFunc ℝ) D) :
    f.num.natDegree ≤ P.natDegree ∧ f.denom.natDegree ≤ D.natDegree := by
  have hnum : f.num.natDegree ≤ P.natDegree := by
    by_cases hP : P = 0
    · subst hP
      rw [hf]
      simp only [map_zero, zero_div, RatFunc.num_zero, Polynomial.natDegree_zero, le_refl]
    · rw [hf]
      exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd P hD) hP
  have hdenom : f.denom.natDegree ≤ D.natDegree := by
    rw [hf]
    exact Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd P D) hD
  exact ⟨hnum, hdenom⟩

private theorem charmat_eq_charmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C = Matrix.charmatrix A := by
  ext a b
  simp only [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply]
  by_cases h : a = b
  · subst h
    rw [Matrix.one_apply_eq]
    simp
  · have h1 : (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) a b = 0 :=
      Matrix.one_apply_ne h
    rw [h1]
    simp [h]

private theorem charmat_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C).det ≠ 0 := by
  rw [charmat_eq_charmatrix]
  exact (Matrix.charpoly_monic A).ne_zero

private theorem transferV_rep {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin k) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ n - 1 ∧
      Matrix.mulVec (C.map RatFunc.C)
        (Matrix.mulVec ((RatFunc.X : RatFunc ℝ)
          • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹
          (fun l => RatFunc.C (x l))) i
        = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
          / algebraMap (Polynomial ℝ) (RatFunc ℝ)
            (((Polynomial.X : Polynomial ℝ)
              • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
              - A.map Polynomial.C).det) := by
  have hMm : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ))
      - A.map RatFunc.C)
      = (((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
        - A.map Polynomial.C).map ⇑(algebraMap (Polynomial ℝ) (RatFunc ℝ))) :=
    (resolventPoly_map A).symm
  have hD : (((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C).det) ≠ 0 := charmat_det_ne_zero A
  have hentry : ∀ l : Fin n,
      Matrix.mulVec ((RatFunc.X : RatFunc ℝ)
        • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹
        (fun l => RatFunc.C (x l)) l
      = algebraMap (Polynomial ℝ) (RatFunc ℝ)
          ((((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
            - A.map Polynomial.C).updateCol l
            (fun i => Polynomial.C (x i))).det)
        / algebraMap (Polynomial ℝ) (RatFunc ℝ)
          ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
            - A.map Polynomial.C).det := by
    intro l
    exact inv_mulVec_entry _ _ _ _ hMm (fun i => (RatFunc.algebraMap_C (x i)).symm) hD l
  have hsum : Matrix.mulVec (C.map RatFunc.C)
        (Matrix.mulVec ((RatFunc.X : RatFunc ℝ)
          • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹
          (fun l => RatFunc.C (x l))) i
      = ∑ l, (RatFunc.C (C i l)) * Matrix.mulVec ((RatFunc.X : RatFunc ℝ)
          • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹
          (fun l => RatFunc.C (x l)) l := rfl
  rw [hsum]
  refine ⟨∑ l, Polynomial.C (C i l) * ((((Polynomial.X : Polynomial ℝ)
      • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) - A.map Polynomial.C).updateCol l
      (fun i => Polynomial.C (x i))).det), ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    have hPl := det_updateCol_natDegree_le A x l
    calc (Polynomial.C (C i l) * ((((Polynomial.X : Polynomial ℝ)
          • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) - A.map Polynomial.C).updateCol l
          (fun i => Polynomial.C (x i))).det)).natDegree
        ≤ (Polynomial.C (C i l)).natDegree + (((((Polynomial.X : Polynomial ℝ)
          • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) - A.map Polynomial.C).updateCol l
          (fun i => Polynomial.C (x i))).det)).natDegree := Polynomial.natDegree_mul_le
      _ = 0 + (((((Polynomial.X : Polynomial ℝ)
          • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) - A.map Polynomial.C).updateCol l
          (fun i => Polynomial.C (x i))).det)).natDegree := by
          rw [Polynomial.natDegree_C]
      _ ≤ 0 + (n - 1) := Nat.add_le_add_left hPl 0
      _ = n - 1 := zero_add _
  · calc ∑ l, (RatFunc.C (C i l)) * Matrix.mulVec ((RatFunc.X : RatFunc ℝ)
          • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹
          (fun l => RatFunc.C (x l)) l
        = ∑ l, algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.C (C i l) *
            ((((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
              - A.map Polynomial.C).updateCol l (fun i => Polynomial.C (x i))).det))
            / algebraMap (Polynomial ℝ) (RatFunc ℝ)
              ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
                - A.map Polynomial.C).det := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hentry l]
          conv_lhs => rw [← RatFunc.algebraMap_C (C i l)]
          rw [← mul_div_assoc, ← map_mul]
      _ = algebraMap (Polynomial ℝ) (RatFunc ℝ) (∑ l, Polynomial.C (C i l) *
            ((((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
              - A.map Polynomial.C).updateCol l (fun i => Polynomial.C (x i))).det))
            / algebraMap (Polynomial ℝ) (RatFunc ℝ)
              ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
                - A.map Polynomial.C).det := by rw [map_sum, Finset.sum_div]

private theorem charpoly_natDegree_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.charpoly.natDegree = n := by
  have h := Matrix.charpoly_natDegree_eq_dim A
  rwa [Fintype.card_fin] at h

/-- The transfer vector `C (sI - A)⁻¹ y` over rational functions. -/
private noncomputable def tfv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℝ) : Fin k → RatFunc ℝ :=
  Matrix.mulVec (C.map RatFunc.C)
    (Matrix.mulVec ((RatFunc.X : RatFunc ℝ)
      • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C)⁻¹
      (fun l => RatFunc.C (y l)))

private theorem tfv_rep {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin k) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ n - 1 ∧
      tfv A C y i = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
        / algebraMap (Polynomial ℝ) (RatFunc ℝ) A.charpoly := by
  obtain ⟨Q, hQ, he⟩ := transferV_rep A C y i
  refine ⟨Q, hQ, ?_⟩
  rw [tfv, he, charmat_eq_charmatrix]
  rfl

private theorem tfv_deg {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin k) :
    (tfv A C y i).num.natDegree ≤ n ∧ (tfv A C y i).denom.natDegree ≤ n := by
  obtain ⟨Q, hQ, he⟩ := tfv_rep A C y i
  have h := num_natDegree_le_of_eq_div (Matrix.charpoly_monic A).ne_zero he
  rw [charpoly_natDegree_fin] at h
  exact ⟨h.1.trans (hQ.trans (Nat.sub_le n 1)), h.2⟩

private theorem tfv_succ {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin k) :
    RatFunc.X * tfv A C y i = RatFunc.C ((C *ᵥ y) i) + tfv A C (A *ᵥ y) i := by
  unfold tfv
  set M := (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ))
    - A.map RatFunc.C with hM
  have hinj := IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
  have hdet : IsUnit M.det := by
    rw [hM, ← resolventPoly_map, det_map_algebraMap]
    refine isUnit_iff_ne_zero.mpr fun hz => charmat_det_ne_zero A ?_
    exact (map_eq_zero_iff _ hinj).mp hz
  have hsub : M⁻¹ * M = (RatFunc.X : RatFunc ℝ) • M⁻¹ - M⁻¹ * A.map RatFunc.C := by
    rw [hM, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.nonsing_inv_mul M hdet] at hsub
  have hkey : (RatFunc.X : RatFunc ℝ) • M⁻¹ = 1 + M⁻¹ * A.map RatFunc.C :=
    sub_eq_iff_eq_add.mp hsub.symm
  have hAc : (A.map RatFunc.C *ᵥ fun l => RatFunc.C (y l))
      = fun l => RatFunc.C ((A *ᵥ y) l) :=
    funext fun l => (RingHom.map_mulVec RatFunc.C A y l).symm
  have hCc : (C.map RatFunc.C *ᵥ fun l => RatFunc.C (y l)) i = RatFunc.C ((C *ᵥ y) i) :=
    (RingHom.map_mulVec RatFunc.C C y i).symm
  have hv : (RatFunc.X : RatFunc ℝ) • (M⁻¹ *ᵥ fun l => RatFunc.C (y l))
      = (fun l => RatFunc.C (y l)) + M⁻¹ *ᵥ fun l => RatFunc.C ((A *ᵥ y) l) := by
    rw [← Matrix.smul_mulVec, hkey, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hAc]
  have hw : (RatFunc.X : RatFunc ℝ) • (C.map RatFunc.C *ᵥ (M⁻¹ *ᵥ fun l => RatFunc.C (y l)))
      = (C.map RatFunc.C *ᵥ fun l => RatFunc.C (y l))
        + C.map RatFunc.C *ᵥ (M⁻¹ *ᵥ fun l => RatFunc.C ((A *ᵥ y) l)) := by
    rw [← Matrix.mulVec_smul, hv, Matrix.mulVec_add]
  have h2 := congrFun hw i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h2
  rw [h2, hCc]

private theorem seq_zero_iff (E : ℕ → RatFunc ℝ) (d : ℕ → ℝ) (ψ : Polynomial ℝ)
    (P : ℕ → Polynomial ℝ) (hψ : ψ ≠ 0) (hP : ∀ j, (P j).natDegree < ψ.natDegree)
    (hE : ∀ j, E j * algebraMap (Polynomial ℝ) (RatFunc ℝ) ψ
      = algebraMap (Polynomial ℝ) (RatFunc ℝ) (P j))
    (hrec : ∀ j, RatFunc.X * E j = RatFunc.C (d j) + E (j + 1)) :
    E 0 = 0 ↔ ∀ j, d j = 0 := by
  have hinj := IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
  have hψ' : algebraMap (Polynomial ℝ) (RatFunc ℝ) ψ ≠ 0 :=
    fun h => hψ ((map_eq_zero_iff _ hinj).mp h)
  have step : ∀ j, E j = 0 → d j = 0 ∧ E (j + 1) = 0 := by
    intro j hj
    have h1 := hrec j
    rw [hj, mul_zero] at h1
    have h2 : E (j + 1) = -RatFunc.C (d j) := by linear_combination -h1
    have h3 := hE (j + 1)
    rw [h2, ← RatFunc.algebraMap_C, ← map_neg, ← map_mul] at h3
    have h4 := hinj h3
    have hd : d j = 0 := by
      by_contra hne
      have h5 := hP (j + 1)
      rw [← h4, Polynomial.natDegree_mul (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hne)) hψ,
        Polynomial.natDegree_neg, Polynomial.natDegree_C, zero_add] at h5
      exact lt_irrefl _ h5
    refine ⟨hd, ?_⟩
    rw [h2, hd, map_zero, neg_zero]
  constructor
  · intro h0
    have hall : ∀ j, E j = 0 := by
      intro j
      induction j with
      | zero => exact h0
      | succ j ih => exact (step j ih).2
    exact fun j => (step j (hall j)).1
  · intro hd
    have hpow : ∀ j, RatFunc.X ^ j * E 0 = E j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, hrec, hd, map_zero, zero_add]
    have h1 := hE ψ.natDegree
    rw [← hpow ψ.natDegree] at h1
    have h2 : algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ ψ.natDegree * P 0)
        = algebraMap (Polynomial ℝ) (RatFunc ℝ) (P ψ.natDegree) := by
      rw [map_mul, ← hE 0, map_pow, RatFunc.algebraMap_X, ← h1, mul_assoc]
    have h3 := hinj h2
    by_contra hne
    have hP0 : P 0 ≠ 0 := by
      intro hz
      apply hne
      have h4 := hE 0
      rw [hz, map_zero] at h4
      exact (mul_eq_zero.mp h4).resolve_right hψ'
    have h5 := hP ψ.natDegree
    rw [← h3, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hP0,
      Polynomial.natDegree_X_pow] at h5
    omega

private theorem tfv_eq_iff {n k : ℕ} (hn : 0 < n)
    (A A' : Matrix (Fin n) (Fin n) ℝ) (C C' : Matrix (Fin k) (Fin n) ℝ) (x x' : Fin n → ℝ) :
    tfv A C x = tfv A' C' x' ↔ ∀ l : ℕ, C *ᵥ (A ^ l *ᵥ x) = C' *ᵥ (A' ^ l *ᵥ x') := by
  have key : ∀ i, tfv A C x i = tfv A' C' x' i
      ↔ ∀ l : ℕ, (C *ᵥ (A ^ l *ᵥ x)) i = (C' *ᵥ (A' ^ l *ᵥ x')) i := by
    intro i
    choose Q hQ hQe using fun l : ℕ => tfv_rep A C (A ^ l *ᵥ x) i
    choose Q' hQ' hQe' using fun l : ℕ => tfv_rep A' C' (A' ^ l *ᵥ x') i
    have hχ := (Matrix.charpoly_monic A).ne_zero
    have hχ' := (Matrix.charpoly_monic A').ne_zero
    have hinj := IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
    have hχa : algebraMap (Polynomial ℝ) (RatFunc ℝ) A.charpoly ≠ 0 :=
      fun h => hχ ((map_eq_zero_iff _ hinj).mp h)
    have hχa' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A'.charpoly ≠ 0 :=
      fun h => hχ' ((map_eq_zero_iff _ hinj).mp h)
    have hd := charpoly_natDegree_fin A
    have hd' := charpoly_natDegree_fin A'
    have h := seq_zero_iff (fun l => tfv A C (A ^ l *ᵥ x) i - tfv A' C' (A' ^ l *ᵥ x') i)
      (fun l => (C *ᵥ (A ^ l *ᵥ x)) i - (C' *ᵥ (A' ^ l *ᵥ x')) i)
      (A.charpoly * A'.charpoly) (fun l => Q l * A'.charpoly - Q' l * A.charpoly)
      (mul_ne_zero hχ hχ') ?_ ?_ ?_
    · simp only [pow_zero, Matrix.one_mulVec, sub_eq_zero] at h
      exact h
    · intro l
      rw [Polynomial.natDegree_mul hχ hχ', hd, hd']
      have e1 := Polynomial.natDegree_mul_le (p := Q l) (q := A'.charpoly)
      have e2 := Polynomial.natDegree_mul_le (p := Q' l) (q := A.charpoly)
      have e3 := Polynomial.natDegree_sub_le (Q l * A'.charpoly) (Q' l * A.charpoly)
      have e4 := hQ l
      have e5 := hQ' l
      rw [hd] at e2
      rw [hd'] at e1
      omega
    · intro l
      rw [hQe l, hQe' l, map_mul, map_sub, map_mul, map_mul]
      field_simp
    · intro l
      rw [mul_sub, tfv_succ, tfv_succ, ← mulVec_pow_mulVec, ← mulVec_pow_mulVec, map_sub]
      ring
  simp only [funext_iff, key]
  exact forall_comm

end Transfer

@[expose] public section

namespace WantedExt.Biology.LtiTransferIdentifiabilityWanted

open MeasureTheory
open scoped Matrix BigOperators

/-- Admissible inputs on the observation interval `[0, τ]`: the inputs `u : ℝ → ℝᵐ` continuous on
`[0, τ]`. -/
def AdmissibleInput {m : ℕ} (τ : ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 τ)

/-- The time-domain LTI response
`y(t) = C(θ) e^{t A(θ)} x₀(θ) + ∫₀ᵗ C(θ) e^{(t - r) A(θ)} B(θ) u(r) dr`, the initial-condition
response plus the input convolution. -/
noncomputable def output {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin k → ℝ :=
  (S.C θ).mulVec ((NormedSpace.exp (t • S.A θ)).mulVec (S.x0 θ)) +
    ∫ r in (0)..t,
      (S.C θ).mulVec
        ((NormedSpace.exp ((t - r) • S.A θ)).mulVec ((S.B θ).mulVec (u r)))

/-- Equality of output trajectories on `[0, τ]` for every admissible input. -/
def SameOutput {n m k p : ℕ} (S : LTIStructure n m k p) (τ : ℝ)
    (θ θ' : Fin p → ℝ) : Prop :=
  ∀ u : ℝ → Fin m → ℝ, AdmissibleInput τ u →
    ∀ t ∈ Set.Icc 0 τ, output S θ' u t = output S θ u t

/-- The indistinguishable set
`I(θ) = {θ' ∈ Θ | y(t, u; θ') = y(t, u; θ) for every admissible u and every t ∈ [0, τ]}`. -/
def indistinguishableSet {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) (θ : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {θ' ∈ S.Theta | SameOutput S τ θ θ'}

/-- Structural global identifiability: singleton indistinguishability sets
for almost every parameter in `Θ`. -/
def StructGloballyIdentifiable {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict S.Theta), indistinguishableSet S τ θ = {θ}

/-- Structural local identifiability: countable indistinguishability sets
for almost every parameter in `Θ`. -/
def StructLocallyIdentifiable {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict S.Theta), (indistinguishableSet S τ θ).Countable

/-- Structural unidentifiability: uncountable indistinguishability sets
for almost every parameter in `Θ`. -/
def StructUnidentifiable {n m k p : ℕ} (S : LTIStructure n m k p)
    (τ : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume.restrict S.Theta), ¬ (indistinguishableSet S τ θ).Countable

/-- A fixed block of canonical coefficients of `f`: the coefficients of degrees `0, …, n` of the
numerator `RatFunc.num f`, then those of degrees `0, …, n` of the monic denominator
`RatFunc.denom f` (`f` in lowest terms); coefficients of degree above `n` are not recorded. -/
noncomputable def canonicalCoefficients (n : ℕ) (f : RatFunc ℝ) : List ℝ :=
  List.ofFn (fun d : Fin (n + 1) => f.num.coeff d) ++
    List.ofFn (fun d : Fin (n + 1) => f.denom.coeff d)

/-- The invariant vector `φ(θ)`: the canonical-coefficient blocks of the entries of `V` in output
order, followed by those of the entries of `W` in output-then-input order. -/
noncomputable def transferInvariants {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : List ℝ :=
  (List.ofFn (fun i : Fin k => canonicalCoefficients n (transferV S θ i))).flatten ++
    (List.ofFn (fun i : Fin k =>
      (List.ofFn (fun j : Fin m =>
        canonicalCoefficients n (transferW S θ i j))).flatten)).flatten

/-- The invariant fiber `{θ' ∈ Θ | φ(θ') = φ(θ)}`, the solution set of the canonical-coefficient
test equations in `Θ`. -/
noncomputable def invariantFiber {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {θ' ∈ S.Theta | transferInvariants S θ' = transferInvariants S θ}

private theorem cc_length (n : ℕ) (f : RatFunc ℝ) :
    (canonicalCoefficients n f).length = (n + 1) + (n + 1) := by
  simp only [canonicalCoefficients, List.length_append, List.length_ofFn]

private theorem cc_eq_iff {n : ℕ} {f g : RatFunc ℝ}
    (hf : f.num.natDegree ≤ n ∧ f.denom.natDegree ≤ n)
    (hg : g.num.natDegree ≤ n ∧ g.denom.natDegree ≤ n) :
    canonicalCoefficients n f = canonicalCoefficients n g ↔ f = g := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have e1 := List.ofFn_injective h1
    have e2 := List.ofFn_injective h2
    have key : ∀ {p q : Polynomial ℝ}, p.natDegree ≤ n → q.natDegree ≤ n →
        (fun d : Fin (n + 1) => p.coeff d) = (fun d : Fin (n + 1) => q.coeff d) → p = q := by
      intro p q hp hq hpq
      ext d
      by_cases hd : d ≤ n
      · exact congrFun hpq ⟨d, Nat.lt_succ_of_le hd⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g, key hf.1 hg.1 e1,
      key hf.2 hg.2 e2]
  · rintro rfl
    rfl

private theorem flatten_ofFn_append_iff {α : Type*} : ∀ {k : ℕ} {F G : Fin k → List α}
    (s t : List α), (∀ i, (F i).length = (G i).length) →
    ((List.ofFn F).flatten ++ s = (List.ofFn G).flatten ++ t ↔ F = G ∧ s = t)
  | 0, F, G, s, t, _ => by
    constructor
    · intro h
      exact ⟨funext fun i => i.elim0, by simpa using h⟩
    · rintro ⟨-, rfl⟩
      simp
  | k + 1, F, G, s, t, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons,
      List.append_assoc, List.append_assoc]
    constructor
    · intro he
      obtain ⟨h0, hrest⟩ := List.append_inj he (h 0)
      obtain ⟨hF, hst⟩ := (flatten_ofFn_append_iff (F := fun i => F i.succ)
        (G := fun i => G i.succ) s t (fun i => h i.succ)).1 hrest
      refine ⟨funext fun i => Fin.cases h0 (fun j => congrFun hF j) i, hst⟩
    · rintro ⟨rfl, rfl⟩
      rfl

private theorem flatten_ofFn_iff {α : Type*} {k : ℕ} {F G : Fin k → List α}
    (h : ∀ i, (F i).length = (G i).length) :
    (List.ofFn F).flatten = (List.ofFn G).flatten ↔ F = G := by
  have := flatten_ofFn_append_iff [] [] h
  simpa using this

private theorem length_flatten_ofFn_eq {α : Type*} {k : ℕ} {F G : Fin k → List α}
    (h : ∀ i, (F i).length = (G i).length) :
    (List.ofFn F).flatten.length = (List.ofFn G).flatten.length := by
  rw [List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn]
  congr 2
  funext i
  exact h i

private theorem transferInvariants_eq_iff {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ θ' : Fin p → ℝ) :
    transferInvariants S θ' = transferInvariants S θ ↔
      (∀ i, canonicalCoefficients n (transferV S θ' i)
        = canonicalCoefficients n (transferV S θ i)) ∧
      ∀ i j, canonicalCoefficients n (transferW S θ' i j)
        = canonicalCoefficients n (transferW S θ i j) := by
  unfold transferInvariants
  rw [flatten_ofFn_append_iff, flatten_ofFn_iff, funext_iff]
  · refine and_congr Iff.rfl ?_
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [flatten_ofFn_iff, funext_iff]
    intro j
    rw [cc_length, cc_length]
  · intro i
    exact length_flatten_ofFn_eq fun j => by rw [cc_length, cc_length]
  · intro i
    rw [cc_length, cc_length]

private theorem transferW_apply {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (i : Fin k) (j : Fin m) :
    transferW S θ i j = tfv (S.A θ) (S.C θ) (fun a => S.B θ a j) i := by
  rw [transferW, resolvent, Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  rfl

private theorem transferInvariants_eq_iff_markov {n m k p : ℕ} (hn : 0 < n)
    (S : LTIStructure n m k p) (θ θ' : Fin p → ℝ) :
    transferInvariants S θ' = transferInvariants S θ ↔
      (∀ l : ℕ, S.C θ' *ᵥ (S.A θ' ^ l *ᵥ S.x0 θ') = S.C θ *ᵥ (S.A θ ^ l *ᵥ S.x0 θ)) ∧
      ∀ (j : Fin m) (l : ℕ), S.C θ' *ᵥ (S.A θ' ^ l *ᵥ fun a => S.B θ' a j)
        = S.C θ *ᵥ (S.A θ ^ l *ᵥ fun a => S.B θ a j) := by
  rw [transferInvariants_eq_iff]
  refine and_congr ?_ ?_
  · have hV : ∀ θ₀, transferV S θ₀ = tfv (S.A θ₀) (S.C θ₀) (S.x0 θ₀) := fun _ => rfl
    simp only [hV]
    rw [← tfv_eq_iff hn, funext_iff]
    exact forall_congr' fun i => cc_eq_iff (tfv_deg _ _ _ i) (tfv_deg _ _ _ i)
  · simp only [transferW_apply]
    rw [forall_comm]
    refine forall_congr' fun j => ?_
    rw [← tfv_eq_iff hn, funext_iff]
    exact forall_congr' fun i => cc_eq_iff (tfv_deg _ _ _ i) (tfv_deg _ _ _ i)

private theorem sameOutput_iff_markov {n m k p : ℕ} (S : LTIStructure n m k p) {τ : ℝ}
    (hτ : 0 < τ) (θ θ' : Fin p → ℝ) :
    SameOutput S τ θ θ' ↔
      (∀ l : ℕ, S.C θ' *ᵥ (S.A θ' ^ l *ᵥ S.x0 θ') = S.C θ *ᵥ (S.A θ ^ l *ᵥ S.x0 θ)) ∧
      ∀ (j : Fin m) (l : ℕ), S.C θ' *ᵥ (S.A θ' ^ l *ᵥ fun a => S.B θ' a j)
        = S.C θ *ᵥ (S.A θ ^ l *ᵥ fun a => S.B θ a j) := by
  constructor
  · intro hS
    have h0 : ∀ t ∈ Set.Icc 0 τ, S.C θ' *ᵥ (NormedSpace.exp (t • S.A θ') *ᵥ S.x0 θ')
        = S.C θ *ᵥ (NormedSpace.exp (t • S.A θ) *ᵥ S.x0 θ) := by
      intro t ht
      have h := hS (fun _ => 0) continuousOn_const t ht
      simpa only [output, Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] using h
    refine ⟨markov_of_eqOn hτ _ _ _ _ _ _ fun t ht => h0 t (Set.Ioo_subset_Icc_self ht),
      fun j l => ?_⟩
    have hint : ∀ t ∈ Set.Icc 0 τ,
        ∫ r in (0)..t, S.C θ' *ᵥ (NormedSpace.exp ((t - r) • S.A θ')
          *ᵥ (S.B θ' *ᵥ Pi.single j 1))
        = ∫ r in (0)..t, S.C θ *ᵥ (NormedSpace.exp ((t - r) • S.A θ)
          *ᵥ (S.B θ *ᵥ Pi.single j 1)) := by
      intro t ht
      have h := hS (fun _ => Pi.single j 1) continuousOn_const t ht
      simp only [output] at h
      rw [h0 t ht] at h
      exact add_left_cancel h
    have h := markov_of_eqOn hτ _ _ _ _ _ _ (eqOn_of_integral_eq _ _ _ _ _ _ hint) l
    rwa [mulVec_single_eq_col, mulVec_single_eq_col] at h
  · rintro ⟨hv, hw⟩ u _ t _
    simp only [output]
    rw [eq_of_markov _ _ _ _ _ _ hv t]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    exact eq_of_markov _ _ _ _ _ _ (markov_all_of_cols _ _ _ _ _ _ hw (u r)) (t - r)

/-- **Transfer-function criteria for structural identifiability.** Let `n, k, p > 0`, let `Θ` be
nonempty and `τ > 0`. The structure is structurally globally identifiable iff the invariant
fiber of almost every `θ ∈ Θ` is `{θ}`; structurally locally identifiable (countable
indistinguishable sets almost everywhere) iff almost every invariant fiber is countable; and
structurally unidentifiable (uncountable indistinguishable sets almost everywhere) iff almost
every invariant fiber is uncountable. SLI does not exclude SGI, and no exhaustive trichotomy is
asserted. The hypotheses are those of the whole test: positive state, output and parameter
dimensions, a nonempty open parameter domain, a positive observation horizon `τ`, and, when
there are no inputs, an initial state that is not an equilibrium (`A(θ) x₀(θ) ≠ 0`) for almost
every parameter.

Source: J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10; preprint
arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (structural identifiability
definition and the identifiability-testing proposition). -/
public theorem structuralIdentifiability_iff_invariantFiber (n m k p : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hp : 0 < p)
    (S : LTIStructure n m k p) (hΘ : S.Theta.Nonempty)
    (τ : ℝ) (hτ : 0 < τ)
    (heq : m = 0 → ∀ᵐ θ ∂(volume.restrict S.Theta),
      (S.A θ).mulVec (S.x0 θ) ≠ 0) :
    (StructGloballyIdentifiable S τ ↔
      ∀ᵐ θ ∂(volume.restrict S.Theta), invariantFiber S θ = {θ}) ∧
    (StructLocallyIdentifiable S τ ↔
      ∀ᵐ θ ∂(volume.restrict S.Theta), (invariantFiber S θ).Countable) ∧
    (StructUnidentifiable S τ ↔
      ∀ᵐ θ ∂(volume.restrict S.Theta), ¬ (invariantFiber S θ).Countable)
    := by
  have _ := hk
  have _ := hp
  have _ := hΘ
  have _ := heq
  have hset : ∀ θ, indistinguishableSet S τ θ = invariantFiber S θ := by
    intro θ
    ext θ'
    exact and_congr_right fun _ =>
      (sameOutput_iff_markov S hτ θ θ').trans (transferInvariants_eq_iff_markov hn S θ θ').symm
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [StructGloballyIdentifiable, StructLocallyIdentifiable, StructUnidentifiable, hset]

end WantedExt.Biology.LtiTransferIdentifiabilityWanted

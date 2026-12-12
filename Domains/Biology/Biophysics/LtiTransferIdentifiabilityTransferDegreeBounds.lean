/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Degree bounds for LTI transfer functions

This module defines LTI structures (`LTIStructure`) over a parameter domain, compartmental
state matrices (`IsCompartmentalMatrix`, `IsCompartmental`), the resolvent (`resolvent`) and
the initial-condition and input transfers (`transferV`, `transferW`), and proves degree
bounds for every transfer entry in lowest terms at parameters in the domain
(`transfer_degree_bounds`): under positive state, output and parameter dimensions, a nonempty
parameter domain, a positive observation horizon, and the almost-everywhere non-equilibrium
hypothesis when there are no inputs, each denominator has degree at most the state dimension,
and on compartmental structures each numerator has degree at most one less.

## References

* J. M. Whyte, "Model Structures and Structural Identifiability: What? Why? How?", MATRIX
  Book Series, Springer, 2021, pp. 185–213, https://doi.org/10.1007/978-3-030-62497-2_10;
  preprint arXiv:2101.06382, https://doi.org/10.48550/arXiv.2101.06382 (transfer-matrix
  definition and degree property).
-/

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

private theorem charmat_det_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
      - A.map Polynomial.C).det.natDegree = n := by
  rw [charmat_eq_charmatrix]
  have h := Matrix.charpoly_natDegree_eq_dim A
  rw [Fintype.card_fin] at h
  exact h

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


private theorem transferW_rep {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin k) (j : Fin m) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ n - 1 ∧
      ((((C.map RatFunc.C) * (((RatFunc.X : RatFunc ℝ)
        • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) - A.map RatFunc.C))⁻¹))
        * (B.map RatFunc.C)) i j
        = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
          / algebraMap (Polynomial ℝ) (RatFunc ℝ)
            (((Polynomial.X : Polynomial ℝ)
              • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
              - A.map Polynomial.C).det) := by
  obtain ⟨Q, hQdeg, hQeq⟩ := transferV_rep A C (fun t => B t j) i
  refine ⟨Q, hQdeg, ?_⟩
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  exact hQeq

@[expose] public section

namespace WantedExt.Biology.LtiTransferIdentifiabilityWanted

open MeasureTheory
open scoped Matrix BigOperators

/-- An LTI structure `ẋ = A(θ)x + B(θ)u`, `y = C(θ)x`, `x(0) = x₀(θ)`,
parameterized by an open subset of real parameter space. -/
structure LTIStructure (n m k p : ℕ) where
  Theta : Set (Fin p → ℝ)
  Theta_open : IsOpen Theta
  A : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ
  B : (Fin p → ℝ) → Matrix (Fin n) (Fin m) ℝ
  C : (Fin p → ℝ) → Matrix (Fin k) (Fin n) ℝ
  x0 : (Fin p → ℝ) → (Fin n → ℝ)

/-- A compartmental matrix has nonnegative off-diagonal entries and
nonpositive column sums. -/
def IsCompartmentalMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j ≤ 0)

/-- The state matrix is compartmental throughout the parameter domain. -/
def IsCompartmental {n m k p : ℕ} (S : LTIStructure n m k p) : Prop :=
  ∀ θ ∈ S.Theta, IsCompartmentalMatrix (S.A θ)

/-- The resolvent `(sIₙ - A(θ))⁻¹` over rational functions. -/
noncomputable def resolvent {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : Matrix (Fin n) (Fin n) (RatFunc ℝ) :=
  ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin n) (Fin n) (RatFunc ℝ)) -
    (S.A θ).map RatFunc.C)⁻¹

/-- The initial-condition transfer `V = C(sI - A)⁻¹x₀`. -/
noncomputable def transferV {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : Fin k → RatFunc ℝ :=
  ((S.C θ).map RatFunc.C).mulVec
    ((resolvent S θ).mulVec (fun i => RatFunc.C (S.x0 θ i)))

/-- The input transfer `W = C(sI - A)⁻¹B`. -/
noncomputable def transferW {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) : Matrix (Fin k) (Fin m) (RatFunc ℝ) :=
  (S.C θ).map RatFunc.C * resolvent S θ * (S.B θ).map RatFunc.C


/-- **Degree bounds for LTI transfer functions.** Let `n, k, p > 0`, let `Θ` be nonempty and
`τ > 0`. For every `θ ∈ Θ`, each entry of `V = C(sI - A)⁻¹x₀` and of `W = C(sI - A)⁻¹B`, in
lowest terms, has denominator degree at most `n`; if the structure is compartmental, each has
numerator degree at most `n - 1`. The hypotheses are those of the whole test: positive state,
output and parameter dimensions, a nonempty open parameter domain, a positive observation
horizon `τ`, and, when there are no inputs, an initial state that is not an equilibrium
(`A(θ) x₀(θ) ≠ 0`) for almost every parameter.

Source: J. M. Whyte, "Model Structures and Structural Identifiability: What?
Why? How?", MATRIX Book Series, Springer, 2021, pp. 185–213,
https://doi.org/10.1007/978-3-030-62497-2_10; preprint arXiv:2101.06382,
https://doi.org/10.48550/arXiv.2101.06382 (transfer-matrix definition and degree property). -/
public theorem transfer_degree_bounds (n m k p : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hp : 0 < p)
    (S : LTIStructure n m k p) (hΘ : S.Theta.Nonempty)
    (τ : ℝ) (hτ : 0 < τ)
    (heq : m = 0 → ∀ᵐ θ ∂(volume.restrict S.Theta),
      (S.A θ).mulVec (S.x0 θ) ≠ 0) :
    (∀ θ ∈ S.Theta, ∀ i, (transferV S θ i).denom.natDegree ≤ n) ∧
    (∀ θ ∈ S.Theta, ∀ i j, (transferW S θ i j).denom.natDegree ≤ n) ∧
    (IsCompartmental S → ∀ θ ∈ S.Theta,
      (∀ i, (transferV S θ i).num.natDegree ≤ n - 1) ∧
      (∀ i j, (transferW S θ i j).num.natDegree ≤ n - 1))
    := by
  have _ := hn
  have _ := hk
  have _ := hp
  have _ := hΘ
  have _ := τ
  have _ := hτ
  have _ := heq
  refine ⟨?_, ?_, ?_⟩
  · intro θ _ i
    obtain ⟨Q, hQdeg, hQeq⟩ := transferV_rep (S.A θ) (S.C θ) (S.x0 θ) i
    have hD := charmat_det_ne_zero (S.A θ)
    have hfrac : transferV S θ i = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
        / algebraMap (Polynomial ℝ) (RatFunc ℝ)
          (((Polynomial.X : Polynomial ℝ)
            • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
            - (S.A θ).map Polynomial.C).det) := by
      simpa only [transferV, resolvent] using hQeq
    have hdeg := (num_natDegree_le_of_eq_div hD hfrac).2
    rw [charmat_det_natDegree] at hdeg
    exact hdeg
  · intro θ _ i j
    obtain ⟨Q, hQdeg, hQeq⟩ := transferW_rep (S.A θ) (S.C θ) (S.B θ) i j
    have hD := charmat_det_ne_zero (S.A θ)
    have hfrac : transferW S θ i j = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
        / algebraMap (Polynomial ℝ) (RatFunc ℝ)
          (((Polynomial.X : Polynomial ℝ)
            • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
            - (S.A θ).map Polynomial.C).det) := by
      simpa only [transferW, resolvent] using hQeq
    have hdeg := (num_natDegree_le_of_eq_div hD hfrac).2
    rw [charmat_det_natDegree] at hdeg
    exact hdeg
  · intro _ θ _
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨Q, hQdeg, hQeq⟩ := transferV_rep (S.A θ) (S.C θ) (S.x0 θ) i
      have hD := charmat_det_ne_zero (S.A θ)
      have hfrac : transferV S θ i = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
          / algebraMap (Polynomial ℝ) (RatFunc ℝ)
            (((Polynomial.X : Polynomial ℝ)
              • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
              - (S.A θ).map Polynomial.C).det) := by
        simpa only [transferV, resolvent] using hQeq
      have hdeg := (num_natDegree_le_of_eq_div hD hfrac).1
      exact le_trans hdeg hQdeg
    · intro i j
      obtain ⟨Q, hQdeg, hQeq⟩ := transferW_rep (S.A θ) (S.C θ) (S.B θ) i j
      have hD := charmat_det_ne_zero (S.A θ)
      have hfrac : transferW S θ i j = algebraMap (Polynomial ℝ) (RatFunc ℝ) Q
          / algebraMap (Polynomial ℝ) (RatFunc ℝ)
            (((Polynomial.X : Polynomial ℝ)
              • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ))
              - (S.A θ).map Polynomial.C).det) := by
        simpa only [transferW, resolvent] using hQeq
      have hdeg := (num_natDegree_le_of_eq_div hD hfrac).1
      exact le_trans hdeg hQdeg

end WantedExt.Biology.LtiTransferIdentifiabilityWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Lean.Elab.Tactic.Omega

/-!
# Stationary first and second moment bounds

`DomainsTest.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron.stationary_moment_bounds`
specializes the rational-moment theorem to one species, a constant denominator and
truncation degree two. It retains the moment equations, obtains a nonnegative first
moment from the coordinate-localizing matrix, and bounds the squared first moment
by the second moment through a two-by-two principal moment matrix. A concrete
birth/death network on the counts one and two verifies first moment three-halves,
second moment five-halves and strictly positive variance. A second instance on the
same network uses the nonconstant denominator `X 0 + C 1`, checks the degree-one
moment equations, the normalization constraint and the semidefinite Gram
constraints against it, and verifies the rational moments through degree two
explicitly.

## Main results

* `DomainsTest.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron.stationary_moment_bounds`

## References

Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5.
-/

@[expose] public section

namespace DomainsTest.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open WantedExt.Biology.ChemicalMasterMomentBoundsWanted
open scoped BigOperators

private theorem variance_of_psd (z : (Fin 1 → ℕ) → ℝ)
    (hM : Matrix.PosSemidef (momentMatrix z 2)) (hz : z (fun _ => 0) = 1) :
    z (fun _ => 1) ^ 2 ≤ z (fun _ => 2) := by
  classical
  let a : ↥(momentMatrixIndices 1 2) := ⟨fun _ => 0, by simp [momentMatrixIndices]⟩
  let b : ↥(momentMatrixIndices 1 2) := ⟨fun _ => 1, by simp [momentMatrixIndices]⟩
  have h := (hM.submatrix (fun j : Fin 2 => if j = 0 then a else b)).dotProduct_mulVec_nonneg
    ![-z (fun _ => 1), 1]
  have hab : (a.1 + b.1) = (fun _ => 1) := rfl
  have hba : (b.1 + a.1) = (fun _ => 1) := rfl
  have hbb : (b.1 + b.1) = (fun _ => 2) := rfl
  have haa : (a.1 + a.1) = (fun _ => 0) := rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero,
    ite_false, star_trivial, momentMatrix, hab, hba, hbb, haa, hz] at h
  nlinarith

private theorem bounds_of_mem {m : ℕ} (N : ReactionNetwork (Fin 1) (Fin m))
    (b : Fin m → MvPolynomial (Fin 1) ℝ) (z : (Fin 1 → ℕ) → ℝ)
    (hmem : z ∈ spectrahedron N b (MvPolynomial.C 1) 1 0 2) (hz : z (fun _ => 0) = 1) :
    (∀ α : Fin 1 → ℕ, (∑ i, α i) ≤ 2 →
      dotTrunc (fun β => polyCoeff (gPoly N b α) β) z 2 = 0) ∧
    0 ≤ z (fun _ => 1) ∧ z (fun _ => 1) ^ 2 ≤ z (fun _ => 2) := by
  classical
  refine ⟨fun α hα => hmem.1 α (by omega), ?_, variance_of_psd z hmem.2.2.1 hz⟩
  let a : ↥(localMatrixIndices 1 2) := ⟨fun _ => 0, by simp [localMatrixIndices]⟩
  have he : a.1 + a.1 + Function.update (0 : Fin 1 → ℕ) 0 1 = (fun _ => 1) := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  simpa only [localMatrix, he] using (hmem.2.2.2 0).diag_nonneg (i := a)

/-- `DomainsTest.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron.stationary_moment_bounds`
gives the degree-two moment equations, nonnegativity of the first moment and the
variance inequality for one-species stationary solutions on a state space `S`
closed under firing reactions with nonzero propensity. The propensities agree on
`S` with polynomials of total degree at most one, the moments through degree three
are summable, and `g_α` has no coefficient above degree two whenever `|α| ≤ 2`. -/
public theorem stationary_moment_bounds {m : ℕ}
    (crn : StochasticCRN (Fin 1) (Fin m)) (S : Set (Fin 1 → ℕ))
    (b : Fin m → MvPolynomial (Fin 1) ℝ) (π : (Fin 1 → ℕ) → ℝ)
    (hS : ∀ j x, x ∈ S → crn.propensity j x ≠ 0 → crn.network.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → crn.propensity j x = polyEval (b j) x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ 1) (hstat : IsStationarySolution crn S π)
    (hA1 : ∀ β : Fin 1 → ℕ, (∑ i, β i) ≤ 3 →
      Summable fun x => π x * monomialEval x β)
    (hg_supp : ∀ α : Fin 1 → ℕ, (∑ i, α i) ≤ 2 →
      ∀ β : Fin 1 → ℕ, 2 < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0) :
    (∀ α : Fin 1 → ℕ, (∑ i, α i) ≤ 2 →
      dotTrunc (fun β => polyCoeff (gPoly crn.network b α) β)
        (rationalMomentVec π (MvPolynomial.C 1)) 2 = 0) ∧
    0 ≤ rationalMomentVec π (MvPolynomial.C 1) (fun _ => 1) ∧
    rationalMomentVec π (MvPolynomial.C 1) (fun _ => 1) ^ 2 ≤
      rationalMomentVec π (MvPolynomial.C 1) (fun _ => 2) := by
  have hmem := rationalMomentVec_mem_spectrahedron crn S b (MvPolynomial.C 1) 1 0 2 π hS
    (fun j x hx => by simpa [polyEval] using ha_rat j x hx)
    (fun x _ => by simp [polyEval])
    hb_deg (by simp) (by decide) hstat
    (fun β hβ => by simpa [polyEval] using hA1 β hβ)
    (fun α hα => hg_supp α (by omega))
  have hz : rationalMomentVec π (MvPolynomial.C 1) (fun _ => 0) = 1 := by
    simpa [rationalMomentVec, monomialEval, polyEval] using hstat.2.2.1.tsum_eq
  exact bounds_of_mem crn.network b _ hmem hz

private def countState (k : ℕ) : Fin 1 → ℕ := fun _ => k

private def twoStateNetwork : ReactionNetwork (Fin 1) (Fin 2) where
  src := ![countState 0, countState 1]
  prod := ![countState 1, countState 0]

private noncomputable def twoStateRate (j : Fin 2) (x : Fin 1 → ℕ) : ℝ :=
  if j = 0 then if x = countState 1 then 1 else 0
  else if x = countState 2 then 1 else 0

private noncomputable def twoStateMass (x : Fin 1 → ℕ) : ℝ :=
  (if x = countState 1 then 1 / 2 else 0) + (if x = countState 2 then 1 / 2 else 0)

private noncomputable def twoStateNumerator (j : Fin 2) : MvPolynomial (Fin 1) ℝ :=
  if j = 0 then MvPolynomial.C 2 - MvPolynomial.X 0
  else MvPolynomial.X 0 - MvPolynomial.C 1

private theorem twoState_rate_nonneg (j : Fin 2) (x : Fin 1 → ℕ) :
    0 ≤ twoStateRate j x := by
  unfold twoStateRate
  split_ifs <;> norm_num

private theorem twoState_rate_zero (j : Fin 2) (x : Fin 1 → ℕ)
    (h : ¬ twoStateNetwork.src j ≤ x) : twoStateRate j x = 0 := by
  fin_cases j
  · exact False.elim (h (by intro i; change 0 ≤ x i; omega))
  · by_cases hx : x = countState 2
    · subst x
      exact False.elim (h (by intro i; change (1 : ℕ) ≤ 2; omega))
    · simp [twoStateRate, hx]

private theorem twoState_closed (j : Fin 2) (x : Fin 1 → ℕ)
    (hx : x ∈ ({countState 1, countState 2} : Set (Fin 1 → ℕ)))
    (hr : twoStateRate j x ≠ 0) :
    twoStateNetwork.fire j x ∈ ({countState 1, countState 2} : Set (Fin 1 → ℕ)) := by
  rcases hx with rfl | rfl <;> fin_cases j <;>
    simp [twoStateRate, twoStateNetwork, ReactionNetwork.fire, countState, funext_iff] at hr ⊢

private theorem twoState_rational (j : Fin 2) (x : Fin 1 → ℕ)
    (hx : x ∈ ({countState 1, countState 2} : Set (Fin 1 → ℕ))) :
    twoStateRate j x = polyEval (twoStateNumerator j) x := by
  rcases hx with rfl | rfl <;> fin_cases j <;>
    norm_num [twoStateRate, twoStateNumerator, polyEval, countState, funext_iff]

private theorem twoState_numerator_degree (j : Fin 2) :
    (twoStateNumerator j).totalDegree ≤ 1 := by
  fin_cases j
  · simpa [twoStateNumerator] using
      MvPolynomial.totalDegree_sub (MvPolynomial.C (2 : ℝ)) (MvPolynomial.X (0 : Fin 1))
  · simpa [twoStateNumerator] using
      MvPolynomial.totalDegree_sub (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C (1 : ℝ))

private theorem twoState_stationary :
    (∀ x, 0 ≤ twoStateMass x) ∧
    (∀ x ∉ ({countState 1, countState 2} : Set (Fin 1 → ℕ)), twoStateMass x = 0) ∧
    HasSum twoStateMass 1 ∧
    ∀ x ∈ ({countState 1, countState 2} : Set (Fin 1 → ℕ)),
      twoStateMass x * (∑ j, twoStateRate j x) =
        ∑ j ∈ Finset.univ.filter (fun j => twoStateNetwork.prod j ≤ x),
          twoStateMass (twoStateNetwork.unfire j x) *
            twoStateRate j (twoStateNetwork.unfire j x) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold twoStateMass
    split_ifs <;> norm_num
  · intro x hx
    have h1 : x ≠ countState 1 := fun h => hx (Or.inl h)
    have h2 : x ≠ countState 2 := fun h => hx (Or.inr h)
    simp [twoStateMass, h1, h2]
  · convert (hasSum_ite_eq (countState 1) (1 / 2 : ℝ)).add
      (hasSum_ite_eq (countState 2) (1 / 2 : ℝ)) using 1
    · rfl
    · norm_num
  · intro x hx
    rcases hx with rfl | rfl <;> rw [Finset.sum_filter, Fin.sum_univ_two] <;>
      norm_num [twoStateMass, twoStateRate, twoStateNetwork, ReactionNetwork.unfire,
        countState, funext_iff, Fin.sum_univ_two, Finset.sum_filter, Pi.le_def]

private theorem twoState_moment_sum (β : Fin 1 → ℕ) :
    HasSum (fun x => twoStateMass x * monomialEval x β)
      ((1 / 2 : ℝ) * monomialEval (countState 1) β +
        (1 / 2 : ℝ) * monomialEval (countState 2) β) := by
  classical
  have h := (hasSum_ite_eq (countState 1) ((1 / 2 : ℝ) * monomialEval (countState 1) β)).add
    (hasSum_ite_eq (countState 2) ((1 / 2 : ℝ) * monomialEval (countState 2) β))
  apply h.congr_fun
  intro x
  by_cases h1 : x = countState 1
  · subst x
    simp [twoStateMass, countState, funext_iff]
  · by_cases h2 : x = countState 2
    · subst x
      simp [twoStateMass, countState, funext_iff]
    · simp [twoStateMass, h1, h2]

private theorem twoState_g_degree (α : Fin 1 → ℕ) (hα : (∑ i, α i) ≤ 2) :
    (gPoly twoStateNetwork twoStateNumerator α).totalDegree ≤ 2 := by
  have ha : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 := by
    have h : α 0 ≤ 2 := by simpa using hα
    omega
  have he (k : ℕ) (hk : α 0 = k) : α = countState k := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hk
  rcases ha with ha | ha | ha
  · rw [he 0 ha]
    simp [gPoly, countState]
  · rw [he 1 ha]
    have hg : gPoly twoStateNetwork twoStateNumerator (countState 1) =
        MvPolynomial.C 3 - MvPolynomial.C 2 * MvPolynomial.X 0 := by
      norm_num [gPoly, twoStateNetwork, twoStateNumerator, countState, stoichVec,
        Fin.sum_univ_two, Fin.prod_univ_one]
      simp only [map_ofNat]
      ring
    rw [hg]
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by norm_num)
  · rw [he 2 ha]
    have hg : gPoly twoStateNetwork twoStateNumerator (countState 2) =
        MvPolynomial.C (-4) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C 6 * MvPolynomial.X 0 + MvPolynomial.C 1 := by
      norm_num [gPoly, twoStateNetwork, twoStateNumerator, countState, stoichVec,
        Fin.sum_univ_two, Fin.prod_univ_one]
      simp only [map_ofNat]
      ring
    rw [hg]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · exact (MvPolynomial.totalDegree_mul (MvPolynomial.C (-4 : ℝ))
          ((MvPolynomial.X (0 : Fin 1)) ^ 2)).trans (by norm_num)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by norm_num)
    · simp

private theorem twoState_g_support (α : Fin 1 → ℕ) (hα : (∑ i, α i) ≤ 2)
    (β : Fin 1 → ℕ) (hβ : 2 < ∑ i, β i) :
    polyCoeff (gPoly twoStateNetwork twoStateNumerator α) β = 0 := by
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  have he : (∑ i ∈ (Finsupp.equivFunOnFinite.symm β).support,
      (Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by
    change (Finsupp.equivFunOnFinite.symm β).sum (fun _ v => v) = _
    exact Finsupp.equivFunOnFinite_symm_sum β
  rw [he]
  exact (twoState_g_degree α hα).trans_lt hβ

/-- A two-state birth/death network has first moment three-halves, second moment
five-halves and strictly positive variance. -/
private theorem two_state_stationary_moments :
    (∀ α : Fin 1 → ℕ, (∑ i, α i) ≤ 2 →
      dotTrunc (fun β => polyCoeff (gPoly twoStateNetwork twoStateNumerator α) β)
        (rationalMomentVec twoStateMass (MvPolynomial.C 1)) 2 = 0) ∧
    0 ≤ rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 1) ∧
    rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 1) ^ 2 ≤
      rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 2) ∧
    rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 1) = 3 / 2 ∧
    rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 2) = 5 / 2 ∧
    0 < rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 2) -
      rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 1) ^ 2 := by
  let crn : StochasticCRN (Fin 1) (Fin 2) :=
    { network := twoStateNetwork
      propensity := twoStateRate
      propensity_nonneg := twoState_rate_nonneg
      propensity_eq_zero := twoState_rate_zero }
  have hmem := rationalMomentVec_mem_spectrahedron crn {countState 1, countState 2}
    twoStateNumerator (MvPolynomial.C 1) 1 0 2 twoStateMass twoState_closed
    (fun j x hx => by simpa [polyEval] using twoState_rational j x hx)
    (fun x _ => by simp [polyEval]) twoState_numerator_degree (by simp) (by decide)
    twoState_stationary
    (fun β _ => by simpa [polyEval] using (twoState_moment_sum β).summable)
    (fun α hα => twoState_g_support α (by omega))
  have hm (k : ℕ) : rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState k) =
      (1 / 2 : ℝ) * 1 ^ k + (1 / 2 : ℝ) * 2 ^ k := by
    simpa [rationalMomentVec, polyEval, monomialEval, countState] using
      (twoState_moment_sum (countState k)).tsum_eq
  have hz : rationalMomentVec twoStateMass (MvPolynomial.C 1) (fun _ => 0) = 1 := by
    change rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 0) = 1
    rw [hm]
    norm_num
  have hbounds := bounds_of_mem twoStateNetwork twoStateNumerator _ hmem hz
  have h1 : rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 1) = 3 / 2 := by
    rw [hm]
    norm_num
  have h2 : rationalMomentVec twoStateMass (MvPolynomial.C 1) (countState 2) = 5 / 2 := by
    rw [hm]
    norm_num
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2, h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

private noncomputable def twoStateDenom : MvPolynomial (Fin 1) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.C 1

private noncomputable def twoStateRatNumerator (j : Fin 2) : MvPolynomial (Fin 1) ℝ :=
  twoStateNumerator j * twoStateDenom

private theorem twoState_denom_pos (x : Fin 1 → ℕ)
    (hx : x ∈ ({countState 1, countState 2} : Set (Fin 1 → ℕ))) :
    0 < polyEval twoStateDenom x := by
  rcases hx with rfl | rfl <;>
    norm_num [twoStateDenom, polyEval, countState]

private theorem twoState_denom_degree : twoStateDenom.totalDegree ≤ 1 := by
  simpa [twoStateDenom] using
    MvPolynomial.totalDegree_add (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C (1 : ℝ))

private theorem twoState_denom_eval_one :
    polyEval twoStateDenom (countState 1) = 2 := by
  norm_num [twoStateDenom, polyEval, countState]

private theorem twoState_denom_eval_two :
    polyEval twoStateDenom (countState 2) = 3 := by
  norm_num [twoStateDenom, polyEval, countState]

private theorem twoState_rat_numerator_degree (j : Fin 2) :
    (twoStateRatNumerator j).totalDegree ≤ 2 := by
  calc (twoStateRatNumerator j).totalDegree
      ≤ (twoStateNumerator j).totalDegree + twoStateDenom.totalDegree := by
        simpa [twoStateRatNumerator] using MvPolynomial.totalDegree_mul _ _
    _ ≤ 2 := by
        have h1 := twoState_numerator_degree j
        have h2 := twoState_denom_degree
        omega

private theorem twoState_rat_rational (j : Fin 2) (x : Fin 1 → ℕ)
    (hx : x ∈ ({countState 1, countState 2} : Set (Fin 1 → ℕ))) :
    twoStateRate j x =
      polyEval (twoStateRatNumerator j) x / polyEval twoStateDenom x := by
  have hrat := twoState_rational j x hx
  have hs_ne : polyEval twoStateDenom x ≠ 0 := ne_of_gt (twoState_denom_pos x hx)
  have hmul : polyEval (twoStateRatNumerator j) x =
      polyEval (twoStateNumerator j) x * polyEval twoStateDenom x := by
    simp [twoStateRatNumerator, polyEval]
  rw [hmul, mul_div_cancel_right₀ _ hs_ne]
  exact hrat

private theorem twoState_rat_moment_sum (β : Fin 1 → ℕ) :
    HasSum (fun x => twoStateMass x * (monomialEval x β / polyEval twoStateDenom x))
      ((1 / 2 : ℝ) * (monomialEval (countState 1) β / 2) +
        (1 / 2 : ℝ) * (monomialEval (countState 2) β / 3)) := by
  classical
  have h := (hasSum_ite_eq (countState 1)
    ((1 / 2 : ℝ) * (monomialEval (countState 1) β / 2))).add
    (hasSum_ite_eq (countState 2) ((1 / 2 : ℝ) * (monomialEval (countState 2) β / 3)))
  apply h.congr_fun
  intro x
  by_cases h1 : x = countState 1
  · subst x
    simp [twoStateMass, countState, funext_iff, twoState_denom_eval_one]
  · by_cases h2 : x = countState 2
    · subst x
      simp [twoStateMass, countState, funext_iff, twoState_denom_eval_two]
    · simp [twoStateMass, h1, h2]

private theorem twoState_rat_g_degree (α : Fin 1 → ℕ) (hα : (∑ i, α i) ≤ 1) :
    (gPoly twoStateNetwork twoStateRatNumerator α).totalDegree ≤ 2 := by
  have ha : α 0 = 0 ∨ α 0 = 1 := by
    have h : α 0 ≤ 1 := by simpa using hα
    omega
  have he (k : ℕ) (hk : α 0 = k) : α = countState k := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hk
  rcases ha with ha | ha
  · rw [he 0 ha]
    simp [gPoly, countState]
  · rw [he 1 ha]
    have hg : gPoly twoStateNetwork twoStateRatNumerator (countState 1) =
        MvPolynomial.C (-2) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 3 := by
      norm_num [gPoly, twoStateNetwork, twoStateRatNumerator, twoStateNumerator,
        twoStateDenom, countState, stoichVec, Fin.sum_univ_two, Fin.prod_univ_one]
      simp only [map_ofNat]
      ring
    rw [hg]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · exact (MvPolynomial.totalDegree_mul (MvPolynomial.C (-2 : ℝ))
          ((MvPolynomial.X (0 : Fin 1)) ^ 2)).trans (by norm_num)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by norm_num)
    · simp

private theorem twoState_rat_g_support (α : Fin 1 → ℕ) (hα : (∑ i, α i) + 2 ≤ 2 + 1)
    (β : Fin 1 → ℕ) (hβ : 2 < ∑ i, β i) :
    polyCoeff (gPoly twoStateNetwork twoStateRatNumerator α) β = 0 := by
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  have he : (∑ i ∈ (Finsupp.equivFunOnFinite.symm β).support,
      (Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by
    change (Finsupp.equivFunOnFinite.symm β).sum (fun _ v => v) = _
    exact Finsupp.equivFunOnFinite_symm_sum β
  rw [he]
  exact (twoState_rat_g_degree α (by omega)).trans_lt hβ

/-- A two-state birth/death network with nonconstant denominator `X 0 + C 1`
satisfies the degree-one moment equations, the normalization constraint and the
semidefinite Gram constraints, with the rational moments through degree two
checked explicitly. -/
private theorem two_state_rational_moments :
    (∀ α : Fin 1 → ℕ, (∑ i, α i) ≤ 1 →
      dotTrunc (fun β => polyCoeff (gPoly twoStateNetwork twoStateRatNumerator α) β)
        (rationalMomentVec twoStateMass twoStateDenom) 2 = 0) ∧
    dotTrunc (fun β => polyCoeff twoStateDenom β)
      (rationalMomentVec twoStateMass twoStateDenom) 2 = 1 ∧
    Matrix.PosSemidef (momentMatrix (rationalMomentVec twoStateMass twoStateDenom) 2) ∧
    Matrix.PosSemidef (localMatrix (rationalMomentVec twoStateMass twoStateDenom) 2 0) ∧
    rationalMomentVec twoStateMass twoStateDenom (countState 0) =
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 3) ∧
    rationalMomentVec twoStateMass twoStateDenom (countState 1) =
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (2 / 3) ∧
    rationalMomentVec twoStateMass twoStateDenom (countState 2) =
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (4 / 3) := by
  let crn : StochasticCRN (Fin 1) (Fin 2) :=
    { network := twoStateNetwork
      propensity := twoStateRate
      propensity_nonneg := twoState_rate_nonneg
      propensity_eq_zero := twoState_rate_zero }
  have hmem := rationalMomentVec_mem_spectrahedron crn {countState 1, countState 2}
    twoStateRatNumerator twoStateDenom 2 1 2 twoStateMass twoState_closed
    twoState_rat_rational twoState_denom_pos twoState_rat_numerator_degree
    twoState_denom_degree (by decide)
    twoState_stationary
    (fun β _ => (twoState_rat_moment_sum β).summable)
    (fun α hα => twoState_rat_g_support α hα)
  have hm (k : ℕ) : rationalMomentVec twoStateMass twoStateDenom (countState k) =
      (1 / 2 : ℝ) * (1 ^ k / 2) + (1 / 2) * (2 ^ k / 3) := by
    simpa [rationalMomentVec, polyEval, monomialEval, countState] using
      (twoState_rat_moment_sum (countState k)).tsum_eq
  have h0 : rationalMomentVec twoStateMass twoStateDenom (countState 0) =
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 3) := by
    rw [hm]
    norm_num
  have h1 : rationalMomentVec twoStateMass twoStateDenom (countState 1) =
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (2 / 3) := by
    rw [hm]
    norm_num
  have h2 : rationalMomentVec twoStateMass twoStateDenom (countState 2) =
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (4 / 3) := by
    rw [hm]
    norm_num
  refine ⟨fun α hα => hmem.1 α (by omega), hmem.2.1, hmem.2.2.1, hmem.2.2.2 0, h0, h1,
    h2⟩

end DomainsTest.Biology.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron

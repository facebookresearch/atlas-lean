/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Monotone dwell-time densities under detailed balance

For a finite irreducible rate matrix with a strictly positive stationary probability vector
and a nonempty proper mesostate, the stationary correlation proves survival decay. Detailed
balance symmetrizes the killed generator; its Dirichlet form gives positive decay rates, and
spectral decomposition yields complete monotonicity. Entropy production and singleton formulas
are proved alongside these results.

Sources: R. Shelansky, S. Abrahamsson, C. R. Brown, M. Doody, T. L. Lenstra, D. R. Larson and
H. Boeger, "Single gene analysis in yeast suggests nonequilibrium regulatory dynamics for
transcription", Nature Communications 15 (2024), 6226, Results (Figs. 2–3) and Supplementary
Information (Corollary 1, Theorem 4), https://doi.org/10.1038/s41467-024-50419-5;
Y. Tu, "The nonequilibrium mechanism for ultrasensitivity in a biological switch: sensing by
Maxwell's demons", PNAS 105 (2008), 11737–11741, https://doi.org/10.1073/pnas.0804641105.
-/

@[expose] public section

namespace WantedExt.Biology.MonotoneDwellTimeWanted

open Finset Matrix ProbabilityTheory Filter
open scoped Topology

/-- Stationary incoming flux across the boundary of `A`, counting jumps from `Aᶜ` into `A`. -/
noncomputable def entryFlux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, π j * Q j i

/-- Distribution of the first state in a visit to `A`, sampled at a stationary entry jump.
Division is totalized; the theorem asserts positive flux for a nonempty proper mesostate. -/
noncomputable def entryDistribution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (i : A) : ℝ :=
  (∑ j ∈ Aᶜ, π j * Q j i) / entryFlux Q π A

/-- Survival of a visit sampled at a stationary entry jump, represented by the killed
semigroup on `A`. Restricting the original generator retains its diagonal and exit rates. -/
noncomputable def dwellSurvival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (t : ℝ) : ℝ :=
  ∑ i : A, entryDistribution Q π A i *
    ∑ j : A, ctmcTransition (Q.submatrix (fun i : A => i.val) (fun j : A => j.val)) t i j

/-- Dwell-time density `-S'`, using the smooth real extension of the killed-semigroup survival.
Only nonnegative times have the dwell-time interpretation. -/
noncomputable def dwellDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (t : ℝ) : ℝ :=
  -deriv (dwellSurvival Q π A) t

/-- Stationary entropy production in units with Boltzmann's constant equal to one:
`(1/2) ∑ᵢⱼ (πᵢ Qᵢⱼ - πⱼ Qⱼᵢ) log(πᵢ Qᵢⱼ / (πⱼ Qⱼᵢ))` over distinct states.
An edge with zero flux in both directions contributes zero; a one-way edge contributes
infinity, the limiting convention for irreversible jumps. -/
noncomputable def entropyProduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) : ENNReal :=
  ∑ i, ∑ j, if i = j then 0 else
    let a := π i * Q i j
    let b := π j * Q j i
    if a = 0 ∧ b = 0 then 0 else if a = 0 ∨ b = 0 then ⊤ else
      ENNReal.ofReal ((a - b) * Real.log (a / b) / 2)

private theorem boundary_edge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (A : Finset ι) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ∃ i ∈ A, ∃ j ∈ Aᶜ, 0 < Q j i := by
  let W : Matrix ι ι ℝ := fun i j => if i = j then 0 else Q i j
  by_contra hn
  push Not at hn
  have hz (j : ι) (hj : j ∈ Aᶜ) (i : ι) (hi : i ∈ A) : W j i = 0 := by
    have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
    exact le_antisymm (by simpa [W, hji] using hn i hi j hj) (hirr.nonneg j i)
  have hp (n : ℕ) (j : ι) (hj : j ∈ Aᶜ) (i : ι) (hi : i ∈ A) :
      (W ^ n) j i = 0 := by
    induction n generalizing j i with
    | zero =>
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      simp [hji]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ A
      · rw [ih j hj k hk, zero_mul]
      · rw [hz k (Finset.mem_compl.mpr hk) i hi, mul_zero]
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hAc
  obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr j i
  exact (ne_of_gt hn) (hp n j hj i hi)

private theorem incoming_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hQ : IsRateMatrix Q) (hπpos : ∀ i, 0 < π i) (i : A) :
    0 ≤ ∑ j ∈ Aᶜ, π j * Q j i := by
  apply Finset.sum_nonneg
  intro j hj
  have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ i.property)
  exact mul_nonneg (hπpos j).le (hQ.nonneg_of_ne hji)

private theorem entryFlux_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    0 < entryFlux Q π A := by
  obtain ⟨i, hi, j, hj, hji⟩ := boundary_edge Q hirr A hA hAc
  have hterm : 0 < π j * Q j i := mul_pos (hπpos j) hji
  have hinner : π j * Q j i ≤ ∑ k ∈ Aᶜ, π k * Q k i :=
    Finset.single_le_sum (f := fun k => π k * Q k i) (fun k hk => mul_nonneg (hπpos k).le
      (hQ.nonneg_of_ne (fun h => (Finset.mem_compl.mp hk) (h ▸ hi)))) hj
  have houter : (∑ k ∈ Aᶜ, π k * Q k i) ≤ entryFlux Q π A :=
    Finset.single_le_sum (f := fun k => ∑ l ∈ Aᶜ, π l * Q l k)
      (fun k hk => incoming_nonneg Q π A hQ hπpos ⟨k, hk⟩) hi
  exact hterm.trans_le (hinner.trans houter)

private theorem entryDistribution_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hQ : IsRateMatrix Q) (hπpos : ∀ i, 0 < π i) (hflux : 0 < entryFlux Q π A) :
    (∀ i : A, 0 ≤ entryDistribution Q π A i) ∧
    (∑ i : A, entryDistribution Q π A i = 1) := by
  constructor
  · intro i
    exact div_nonneg (incoming_nonneg Q π A hQ hπpos i) hflux.le
  · unfold entryDistribution
    rw [← Finset.sum_div]
    rw [← Finset.sum_subtype A (fun _ => Iff.rfl) (fun i => ∑ j ∈ Aᶜ, π j * Q j i)]
    exact div_self (ne_of_gt hflux)

private theorem dwellSurvival_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hnorm : ∑ i : A, entryDistribution Q π A i = 1) :
    dwellSurvival Q π A 0 = 1 := by
  simpa [dwellSurvival, Matrix.one_apply] using hnorm

private theorem transition_entry_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (i j : ι) :
    ContDiff ℝ ⊤ (fun t => ctmcTransition Q t i j) := by
  let := Matrix.linftyOpNormedRing (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (n := ι) (R := ℝ) (α := ℝ)
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i)).toContinuousLinearMap
  have he : ContDiff ℝ ⊤ (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    AnalyticOnNhd.contDiff (fun M _ => NormedSpace.exp_analytic M)
  simpa [L, ctmcTransition] using! L.contDiff.comp (he.comp (contDiff_id.smul_const Q))

private theorem transition_entry_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => ctmcTransition Q s i j) ((ctmcTransition Q t * Q) i j) t := by
  let := Matrix.linftyOpNormedRing (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (n := ι) (R := ℝ) (α := ℝ)
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i)).toContinuousLinearMap
  simpa [L] using! L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ctmcTransition_forward Q t)

private theorem dwellSurvival_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) :
    ContDiff ℝ ⊤ (dwellSurvival Q π A) := by
  apply ContDiff.sum
  intro i _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro j _
  exact transition_entry_contDiff _ i j

private theorem dwellSurvival_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (t : ℝ) :
    HasDerivAt (dwellSurvival Q π A) (-dwellDensity Q π A t) t := by
  have hs := (dwellSurvival_contDiff Q π A).differentiable (by simp) t
  simpa [dwellDensity] using hs.hasDerivAt

private theorem density_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q) (t : ℝ) :
    dwellDensity Q π A t =
      ∑ i : A, entryDistribution Q π A i *
        ∑ k : A, ctmcTransition (Q.submatrix Subtype.val Subtype.val) t i k *
          ∑ j ∈ Aᶜ, Q k j := by
  let K := Q.submatrix (fun i : A => i.val) (fun j : A => j.val)
  have hd : HasDerivAt (dwellSurvival Q π A)
      (∑ i : A, entryDistribution Q π A i * ∑ j : A, (ctmcTransition K t * K) i j) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro j _
    exact transition_entry_hasDerivAt K t i j
  have hrow (k : A) : ∑ j : A, Q k j = -∑ j ∈ Aᶜ, Q k j := by
    have h := hQ.sum_row k
    rw [← Finset.sum_add_sum_compl A, Finset.sum_subtype A (fun _ => Iff.rfl)] at h
    linarith
  unfold dwellDensity
  rw [hd.deriv, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  simp only [Matrix.mul_apply, K, Matrix.submatrix_apply]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, mul_neg]
  simp [Finset.sum_neg_distrib]

private theorem dwellDensity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hentry : ∀ i : A, 0 ≤ entryDistribution Q π A i) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ dwellDensity Q π A t := by
  rw [density_formula Q π A hQ t]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hentry i)
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg
  · apply ctmcTransition_nonneg_of_offDiag_nonneg _ ht
    intro a b hab
    exact hQ.nonneg_of_ne (fun h => hab (Subtype.ext h))
  · apply Finset.sum_nonneg
    intro j hj
    exact hQ.nonneg_of_ne (fun h => (Finset.mem_compl.mp hj) (h ▸ k.property))

private theorem flux_entropy_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < (a - b) * Real.log (a / b) / 2 := by
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  apply div_pos _ (by norm_num)
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr (Real.log_lt_log ha hab))
  · exact mul_pos (sub_pos.mpr hba) (sub_pos.mpr (Real.log_lt_log hb hba))

private theorem entropyProduction_pos_of_not_detailedBalance {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (π : ι → ℝ)
    (hQ : IsRateMatrix Q) (hπpos : ∀ i, 0 < π i) (hdb : ¬IsDetailedBalance π Q) :
    0 < entropyProduction Q π := by
  change ¬(∀ i j, π i * Q i j = π j * Q j i) at hdb
  push Not at hdb
  obtain ⟨i, j, hne⟩ := hdb
  have hij : i ≠ j := fun h => hne (by subst j; rfl)
  have ha : 0 ≤ π i * Q i j := mul_nonneg (hπpos i).le (hQ.nonneg_of_ne hij)
  have hb : 0 ≤ π j * Q j i := mul_nonneg (hπpos j).le (hQ.nonneg_of_ne hij.symm)
  unfold entropyProduction
  apply Finset.sum_pos_iff.mpr
  refine ⟨i, Finset.mem_univ _, Finset.sum_pos_iff.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
  simp only [hij, ↓reduceIte]
  by_cases ha0 : π i * Q i j = 0
  · have hb0 : π j * Q j i ≠ 0 := fun h => hne (ha0.trans h.symm)
    simp [ha0, hb0]
  · by_cases hb0 : π j * Q j i = 0
    · simp [ha0, hb0]
    · simp only [ha0, hb0, false_and, false_or, ↓reduceIte]
      exact ENNReal.ofReal_pos.mpr
        (flux_entropy_pos _ _ (lt_of_le_of_ne ha (Ne.symm ha0))
          (lt_of_le_of_ne hb (Ne.symm hb0)) hne)

private theorem singleton_formulas {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (i : ι) (hAc : ({i} : Finset ι)ᶜ.Nonempty) :
    let r := ∑ j ∈ univ.erase i, Q i j
    0 < r ∧ ∀ t : ℝ, 0 ≤ t →
      dwellSurvival Q π {i} t = Real.exp (-r * t) ∧
      dwellDensity Q π {i} t = r * Real.exp (-r * t) := by
  obtain ⟨j, hj⟩ := hAc
  have hji : j ≠ i := by simpa using Finset.mem_compl.mp hj
  let : Nontrivial ι := nontrivial_of_ne j i hji
  have hr : 0 < ∑ j ∈ univ.erase i, Q i j := by
    obtain ⟨k, hk⟩ := hirr.exists_pos i
    have hik : i ≠ k := by intro h; simp [h] at hk
    have hrate : 0 < Q i k := by simpa [hik] using hk
    exact hrate.trans_le (Finset.single_le_sum (f := fun j => Q i j)
      (fun j hj => hQ.nonneg_of_ne (ne_of_mem_erase hj).symm)
      (mem_erase.mpr ⟨hik.symm, mem_univ _⟩))
  have hflux := entryFlux_pos Q π {i} hQ hirr hπpos (singleton_nonempty i) ⟨j, hj⟩
  have hnorm := (entryDistribution_properties Q π {i} hQ hπpos hflux).2
  have he (a : ({i} : Finset ι)) : entryDistribution Q π {i} a = 1 := by
    have ha : a = default := Subsingleton.elim _ _
    simpa only [Fintype.sum_unique, ha] using hnorm
  have hK : Q.submatrix (fun a : ({i} : Finset ι) => a.val) Subtype.val =
      Matrix.diagonal (fun _ => Q i i) := by
    ext a b
    have ha : a.val = i := mem_singleton.mp a.property
    have hb : b.val = i := mem_singleton.mp b.property
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, hb, hab]
  have hp (t : ℝ) (a b : ({i} : Finset ι)) :
      ctmcTransition (Q.submatrix Subtype.val Subtype.val) t a b =
        Real.exp (t * Q i i) := by
    have hab : a = b := Subsingleton.elim _ _
    rw [ctmcTransition, hK, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    simp only [hab, Matrix.diagonal_apply_eq, Pi.exp_def, Pi.smul_apply,
      smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  refine ⟨hr, fun t _ => ⟨?_, ?_⟩⟩
  · unfold dwellSurvival
    simp only [hp, he, Fintype.sum_unique, one_mul]
    rw [hQ.diag_eq i]
    congr 1
    ring
  · rw [density_formula Q π {i} hQ t]
    simp only [hp, he, Fintype.sum_unique, one_mul]
    have hd : (default : ({i} : Finset ι)).val = i :=
      mem_singleton.mp (default : ({i} : Finset ι)).property
    rw [hd, Finset.compl_singleton, hQ.diag_eq i]
    rw [mul_comm t, neg_mul]
    exact mul_comm _ _

private theorem dwellDensity_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) :
    ContDiff ℝ ⊤ (dwellDensity Q π A) := by
  have hs : ContDiff ℝ (⊤ + 1) (dwellSurvival Q π A) := by
    simpa using dwellSurvival_contDiff Q π A
  exact hs.deriv'.neg

private theorem curvature_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (t : ℝ) :
    iteratedDeriv 2 (dwellSurvival Q π A) t = -deriv (dwellDensity Q π A) t := by
  have hf : (fun s => -dwellDensity Q π A s) = deriv (dwellSurvival Q π A) := by
    ext s
    simp [dwellDensity]
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, ← hf, deriv.fun_neg]

private theorem mixture_consequences {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (n : ℕ) (c μ : Fin n → ℝ) (hcoeff : ∀ k, 0 ≤ c k ∧ 0 < μ k)
    (hrepr : ∀ t : ℝ, dwellDensity Q π A t = ∑ k, c k * Real.exp (-μ k * t)) :
    (∀ (m : ℕ) (t : ℝ), 0 ≤ t →
      0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (dwellDensity Q π A) t) ∧
    AntitoneOn (dwellDensity Q π A) (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → dwellDensity Q π A t ≤ dwellDensity Q π A 0) ∧
    ConvexOn ℝ (Set.Ici 0) (dwellSurvival Q π A) := by
  have hfun : dwellDensity Q π A = fun t => ∑ k, c k * Real.exp (-μ k * t) :=
    funext hrepr
  have hcm (m : ℕ) (t : ℝ) (_ht : 0 ≤ t) :
      0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (dwellDensity Q π A) t := by
    rw [hfun, iteratedDeriv_fun_sum]
    · simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_nonneg
      intro k _
      have hsign : (-1 : ℝ) ^ m * (-μ k) ^ m = μ k ^ m := by
        rw [← mul_pow]
        simp
      have heq : (-1 : ℝ) ^ m * (c k * ((-μ k) ^ m * Real.exp (-μ k * t))) =
          c k * (μ k ^ m * Real.exp (-μ k * t)) := by
        calc
          _ = c k * (((-1 : ℝ) ^ m * (-μ k) ^ m) * Real.exp (-μ k * t)) := by ring
          _ = _ := by rw [hsign]
      rw [heq]
      exact mul_nonneg (hcoeff k).1
        (mul_nonneg (pow_nonneg (hcoeff k).2.le m) (Real.exp_pos _).le)
    · intro k _
      exact (contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have hfd := dwellDensity_contDiff Q π A
  have hsd := dwellSurvival_contDiff Q π A
  have hderiv (t : ℝ) (ht : 0 ≤ t) : deriv (dwellDensity Q π A) t ≤ 0 := by
    have h := hcm 1 t ht
    simpa only [iteratedDeriv_one, pow_one, neg_one_mul, neg_nonneg] using h
  have hanti : AntitoneOn (dwellDensity Q π A) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hfd.continuous.continuousOn
      (hfd.differentiable (by simp)).differentiableOn
      (fun t ht => hderiv t (Set.mem_Ici.mp (interior_subset ht)))
  refine ⟨hcm, hanti, fun t ht => hanti (by simp) ht ht, ?_⟩
  apply convexOn_of_deriv2_nonneg (convex_Ici 0) hsd.continuous.continuousOn
    (hsd.differentiable (by simp)).differentiableOn
  · have hs : ContDiff ℝ (⊤ + 1) (dwellSurvival Q π A) := by simpa using hsd
    exact (hs.deriv'.differentiable (by simp)).differentiableOn
  · intro t ht
    rw [← iteratedDeriv_eq_iterate, curvature_identity]
    exact neg_nonneg.mpr (hderiv t (Set.mem_Ici.mp (interior_subset ht)))

private theorem symmetrized_isHermitian {ι : Type*}
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hπpos : ∀ i, 0 < π i) (hdb : IsDetailedBalance π Q) :
    Matrix.IsHermitian (fun a b : A => Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b)) := by
  apply Matrix.IsHermitian.ext
  intro a b
  change Real.sqrt (π b) * (-Q b a) / Real.sqrt (π a) =
    Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b)
  apply (div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr (hπpos a)))
    (ne_of_gt (Real.sqrt_pos.mpr (hπpos b)))).mpr
  have ha := Real.sq_sqrt (hπpos a).le
  have hb := Real.sq_sqrt (hπpos b).le
  linear_combination -(Q b a) * hb + (Q a b) * ha + hdb a b
private theorem dirichlet_identity {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (π y : ι → ℝ) (hQ : IsRateMatrix Q) (hstationary : π ᵥ* Q = 0) :
    (∑ i, ∑ j, π i * Q i j * (y i - y j) ^ 2) =
      -2 * ∑ i, π i * y i * ∑ j, Q i j * y j := by
  have hrow : ∑ i, ∑ j, π i * Q i j * y i ^ 2 = 0 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.sum_row, mul_zero, zero_mul]
    simp
  have hcol : ∑ i, ∑ j, π i * Q i j * y j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    have hs (j : ι) : ∑ i, π i * Q i j = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hstationary j
    simp_rw [← Finset.sum_mul, hs, zero_mul]
    simp
  calc
    _ = (∑ i, ∑ j, π i * Q i j * y i ^ 2) +
        (∑ i, ∑ j, π i * Q i j * y j ^ 2) -
        2 * (∑ i, π i * y i * ∑ j, Q i j * y j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hrow, hcol]; ring

private theorem dirichlet_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π y : ι → ℝ) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (a b : ι) (hab : y a ≠ y b) :
    0 < ∑ i, ∑ j, π i * Q i j * (y i - y j) ^ 2 := by
  classical
  let B := univ.filter (fun i => y i = y a)
  have hB : B.Nonempty := ⟨a, by simp [B]⟩
  have hBc : Bᶜ.Nonempty := ⟨b, by simp [B, Ne.symm hab]⟩
  obtain ⟨i, hi, j, hj, hji⟩ := boundary_edge Q hirr B hB hBc
  have hyi : y i = y a := (mem_filter.mp hi).2
  have hyj : y j ≠ y a := by simpa [B] using hj
  have hdiff : y j - y i ≠ 0 := sub_ne_zero.mpr (by simpa [hyi] using hyj)
  have hterm : 0 < π j * Q j i * (y j - y i) ^ 2 :=
    mul_pos (mul_pos (hπpos j) hji) (sq_pos_of_ne_zero hdiff)
  have hnn (i j : ι) : 0 ≤ π i * Q i j * (y i - y j) ^ 2 := by
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonneg (mul_nonneg (hπpos i).le (hQ.nonneg_of_ne hij)) (sq_nonneg _)
  exact hterm.trans_le ((Finset.single_le_sum (f := fun k => π j * Q j k * (y j - y k) ^ 2)
    (fun k _ => hnn j k) (mem_univ i)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, π k * Q k l * (y k - y l) ^ 2)
      (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (mem_univ j)))

private theorem killed_energy_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hstationary : π ᵥ* Q = 0) (hAc : Aᶜ.Nonempty)
    (x : A → ℝ) (hx : x ≠ 0) :
    0 < -∑ i : A, π i * x i * ∑ j : A, Q i j * x j := by
  classical
  let y : ι → ℝ := fun i => if hi : i ∈ A then x ⟨i, hi⟩ else 0
  have hin (i : A) : y i = x i := by simp [y]
  have hout (i : ι) (hi : i ∉ A) : y i = 0 := by simp [y, hi]
  have hrow (i : ι) : ∑ j, Q i j * y j = ∑ j : A, Q i j * x j := by
    calc
      _ = ∑ j ∈ A, Q i j * y j := (Finset.sum_subset (subset_univ A)
        (fun j _ hj => by rw [hout j hj, mul_zero])).symm
      _ = ∑ j : A, Q i j * y j := Finset.sum_subtype A (fun _ => Iff.rfl) _
      _ = _ := Finset.sum_congr rfl (fun j _ => by rw [hin])
  have hrestrict : (∑ i, π i * y i * ∑ j, Q i j * y j) =
      ∑ i : A, π i * x i * ∑ j : A, Q i j * x j := by
    calc
      _ = ∑ i ∈ A, π i * y i * ∑ j, Q i j * y j :=
        (Finset.sum_subset (subset_univ A) (fun i _ hi => by rw [hout i hi]; ring)).symm
      _ = ∑ i : A, π i * y i * ∑ j, Q i j * y j :=
        Finset.sum_subtype A (fun _ => Iff.rfl) _
      _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hin, hrow])
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := hAc
  have hab : y a ≠ y b := by
    rw [hin, hout b (mem_compl.mp hb)]
    exact ha
  have hpos := dirichlet_positive Q π y hQ hirr hπpos a b hab
  rw [dirichlet_identity Q π y hQ hstationary, hrestrict] at hpos
  linarith

private theorem symmetrized_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hstationary : π ᵥ* Q = 0) (hAc : Aᶜ.Nonempty)
    (hdb : IsDetailedBalance π Q) :
    Matrix.PosDef (fun a b : A => Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b)) := by
  apply (Matrix.posDef_iff_dotProduct_mulVec (M :=
    fun a b : A => Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b))).mpr
  refine ⟨symmetrized_isHermitian Q π A hπpos hdb, ?_⟩
  intro x hx
  let y : A → ℝ := fun i => x i / Real.sqrt (π i)
  have hy : y ≠ 0 := by
    intro h
    apply hx
    ext i
    have hi := congrFun h i
    simpa [y, ne_of_gt (Real.sqrt_pos.mpr (hπpos i))] using hi
  have hs (i : A) : π i * (x i / Real.sqrt (π i)) = x i * Real.sqrt (π i) := by
    rw [← mul_div_assoc]
    apply (div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (hπpos i)))).mpr
    linear_combination -(x i) * Real.sq_sqrt (hπpos i).le
  have hpos := killed_energy_pos Q π A hQ hirr hπpos hstationary hAc y hy
  convert hpos using 1
  simp only [dotProduct, Matrix.mulVec, star_trivial, y]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem hermitian_transition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (t : ℝ) (i j : ι) :
    ctmcTransition H t i j = ∑ k, hH.eigenvectorUnitary i k *
      Real.exp (t * hH.eigenvalues k) * hH.eigenvectorUnitary j k := by
  let U := hH.eigenvectorUnitary
  let D := Matrix.diagonal hH.eigenvalues
  have hHU : H * U = U * D := by
    have hs := hH.spectral_theorem
    simpa [D, U, Function.comp_def, mul_assoc] using
      congrArg (fun M : Matrix ι ι ℝ => M * U) hs
  have hconj : SemiconjBy (U : Matrix ι ι ℝ) (t • D) (t • H) := by
    change U * (t • D) = (t • H) * U
    rw [Matrix.mul_smul, Matrix.smul_mul, hHU]
  have he : U * NormedSpace.exp (t • D) = NormedSpace.exp (t • H) * U :=
    open scoped Matrix.Norms.Operator in hconj.exp_right
  have hexp : ctmcTransition H t = U *
      Matrix.diagonal (fun k => Real.exp (t * hH.eigenvalues k)) * star U := by
    calc
      _ = (NormedSpace.exp (t • H) * U) * star U := by
        simp [mul_assoc, ctmcTransition]
      _ = (U * NormedSpace.exp (t • D)) * star U := by rw [he]
      _ = _ := by
        dsimp only [D]
        rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
        simp [Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [hexp, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, U, Matrix.star_apply, mul_assoc]

private theorem killed_transition_similarity {ι : Type*} [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hπpos : ∀ i, 0 < π i)
    (t : ℝ) (i j : A) :
    π i * ctmcTransition (Q.submatrix Subtype.val Subtype.val) t i j =
      Real.sqrt (π i) * ctmcTransition
        (fun a b : A => Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b)) (-t) i j *
        Real.sqrt (π j) := by
  let K : Matrix A A ℝ := Q.submatrix (fun i : A => i.val) Subtype.val
  let H : Matrix A A ℝ := fun a b => Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b)
  let D := Matrix.diagonal (fun a : A => Real.sqrt (π a))
  have hc : SemiconjBy D (t • K) ((-t) • H) := by
    ext a b
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change Real.sqrt (π a) * (t * Q a b) =
      ((-t) * (Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b))) * Real.sqrt (π b)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hπpos b))]
  have he : D * ctmcTransition K t = ctmcTransition H (-t) * D :=
    open scoped Matrix.Norms.Operator in hc.exp_right
  have hij := congrFun (congrFun he i) j
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
  have hs := Real.sq_sqrt (hπpos i).le
  dsimp only [K, H] at hij
  linear_combination Real.sqrt (π i) * hij - ctmcTransition K t i j * hs

private theorem equilibrium_correlation {ι : Type*} [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hπpos : ∀ i, 0 < π i) (hdb : IsDetailedBalance π Q) (t : ℝ) :
    let hH := symmetrized_isHermitian Q π A hπpos hdb
    (∑ i : A, π i * ∑ j : A, ctmcTransition (Q.submatrix Subtype.val Subtype.val) t i j) =
      ∑ k : A, (∑ i : A, Real.sqrt (π i) * hH.eigenvectorUnitary i k) ^ 2 *
        Real.exp (-hH.eigenvalues k * t) := by
  let H : Matrix A A ℝ := fun a b => Real.sqrt (π a) * (-Q a b) / Real.sqrt (π b)
  let hH := symmetrized_isHermitian Q π A hπpos hdb
  let U := hH.eigenvectorUnitary
  let f (i j k : A) := Real.sqrt (π i) * U i k * Real.exp (-t * hH.eigenvalues k) *
    U j k * Real.sqrt (π j)
  calc
    _ = ∑ i : A, ∑ j : A, Real.sqrt (π i) * ctmcTransition H (-t) i j * Real.sqrt (π j) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun j _ => killed_transition_similarity Q π A hπpos t i j))
    _ = ∑ i : A, ∑ j : A, ∑ k : A, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hermitian_transition H hH, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by
        change Real.sqrt (π i) * (U i k * Real.exp (-t * hH.eigenvalues k) * U j k) *
          Real.sqrt (π j) = f i j k
        dsimp only [f]
        ring
    _ = ∑ i : A, ∑ k : A, ∑ j : A, f i j k :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k : A, ∑ i : A, ∑ j : A, f i j k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have he : (∑ i : A, ∑ j : A, f i j k) =
          (∑ i : A, Real.sqrt (π i) * U i k) *
            (∑ j : A, Real.sqrt (π j) * U j k) * Real.exp (-t * hH.eigenvalues k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
          (fun j _ => by dsimp only [f]; ring))
      rw [he]
      change (∑ i : A, Real.sqrt (π i) * U i k) *
        (∑ i : A, Real.sqrt (π i) * U i k) * Real.exp (-t * hH.eigenvalues k) =
        (∑ i : A, Real.sqrt (π i) * U i k) ^ 2 * Real.exp (-hH.eigenvalues k * t)
      have ht : -t * hH.eigenvalues k = -hH.eigenvalues k * t := by ring
      rw [ht, pow_two]

private theorem correlation_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hstationary : π ᵥ* Q = 0) (hflux : 0 < entryFlux Q π A) (t : ℝ) :
    HasDerivAt (fun s => ∑ i : A, π i * ∑ j : A,
      ctmcTransition (Q.submatrix Subtype.val Subtype.val) s i j)
      (-entryFlux Q π A * dwellSurvival Q π A t) t := by
  let K : Matrix A A ℝ := Q.submatrix Subtype.val Subtype.val
  have hc (i : A) : ∑ k : A, π k * Q k i =
      -(entryDistribution Q π A i * entryFlux Q π A) := by
    have hs : ∑ k, π k * Q k i = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hstationary i
    rw [← Finset.sum_add_sum_compl A,
      Finset.sum_subtype (F := inferInstance) A (fun _ => Iff.rfl)] at hs
    unfold entryDistribution
    rw [div_mul_cancel₀ _ (ne_of_gt hflux)]
    linarith
  have hb (i j : A) : HasDerivAt (fun s => ctmcTransition K s i j)
      ((K * ctmcTransition K t) i j) t := by
    rw [(commute_ctmcTransition K t).eq]
    exact transition_entry_hasDerivAt K t i j
  have hd : HasDerivAt (fun s => ∑ i : A, π i * ∑ j : A, ctmcTransition K s i j)
      (∑ i : A, π i * ∑ j : A, (K * ctmcTransition K t) i j) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    exact HasDerivAt.fun_sum (fun j _ => hb i j)
  convert hd using 1
  symm
  calc
    _ = ∑ i : A, ∑ j : A, ∑ k : A, π i * Q i k * ctmcTransition K t k j := by
      simp only [Matrix.mul_apply, K, Matrix.submatrix_apply]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun j _ => Finset.sum_congr rfl (fun k _ => by ring)))
    _ = ∑ i : A, ∑ k : A, ∑ j : A, π i * Q i k * ctmcTransition K t k j :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k : A, ∑ i : A, ∑ j : A, π i * Q i k * ctmcTransition K t k j := Finset.sum_comm
    _ = ∑ k : A, (∑ i : A, π i * Q i k) * ∑ j : A, ctmcTransition K t k j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = -entryFlux Q π A * dwellSurvival Q π A t := by
      simp_rw [hc]
      unfold dwellSurvival
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by dsimp [K]; ring)

private theorem equilibrium_survival_mixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hstationary : π ᵥ* Q = 0)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hdb : IsDetailedBalance π Q) :
    ∃ (w μ : A → ℝ), (∀ k, 0 ≤ w k ∧ 0 < μ k) ∧ (∑ k, w k = 1) ∧
      ∀ t : ℝ, dwellSurvival Q π A t = ∑ k, w k * Real.exp (-μ k * t) := by
  let hH := symmetrized_isHermitian Q π A hπpos hdb
  let μ := hH.eigenvalues
  let a (k : A) := (∑ i : A, Real.sqrt (π i) * hH.eigenvectorUnitary i k) ^ 2
  let w (k : A) := μ k * a k / entryFlux Q π A
  let G (t : ℝ) := ∑ i : A, π i * ∑ j : A,
    ctmcTransition (Q.submatrix Subtype.val Subtype.val) t i j
  have hflux := entryFlux_pos Q π A hQ hirr hπpos hA hAc
  have hμ (k : A) : 0 < μ k :=
    (symmetrized_posDef Q π A hQ hirr hπpos hstationary hAc hdb).eigenvalues_pos k
  have hG : G = fun t => ∑ k : A, a k * Real.exp (-μ k * t) :=
    funext (equilibrium_correlation Q π A hπpos hdb)
  have hS (t : ℝ) : dwellSurvival Q π A t = ∑ k, w k * Real.exp (-μ k * t) := by
    have hdG : HasDerivAt G (-entryFlux Q π A * ∑ k, w k * Real.exp (-μ k * t)) t := by
      rw [hG]
      convert HasDerivAt.fun_sum (fun k (_ : k ∈ univ) =>
        (((hasDerivAt_id t).const_mul (-μ k)).exp).const_mul (a k)) using 1
      · rfl
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by dsimp [w]; field_simp [ne_of_gt hflux])
    exact mul_left_cancel₀ (neg_ne_zero.mpr (ne_of_gt hflux))
      ((correlation_hasDerivAt Q π A hstationary hflux t).unique hdG)
  refine ⟨w, μ, fun k => ⟨div_nonneg (mul_nonneg (hμ k).le (sq_nonneg _)) hflux.le, hμ k⟩,
    ?_, hS⟩
  have hzero := hS 0
  have hnorm := (entryDistribution_properties Q π A hQ hπpos hflux).2
  simpa [dwellSurvival_zero Q π A hnorm] using hzero.symm

private theorem equilibrium_density_mixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hstationary : π ᵥ* Q = 0)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hdb : IsDetailedBalance π Q) :
    ∃ (n : ℕ) (c μ : Fin n → ℝ),
      (∀ k, 0 ≤ c k ∧ 0 < μ k) ∧ (∑ k, c k / μ k = 1) ∧
      ∀ t : ℝ, dwellDensity Q π A t = ∑ k, c k * Real.exp (-μ k * t) := by
  obtain ⟨w, μ, hcoeff, hnorm, hS⟩ :=
    equilibrium_survival_mixture Q π A hQ hirr hπpos hstationary hA hAc hdb
  have hf (t : ℝ) : dwellDensity Q π A t = ∑ k : A, (w k * μ k) * Real.exp (-μ k * t) := by
    have hd : HasDerivAt (dwellSurvival Q π A)
        (-∑ k : A, (w k * μ k) * Real.exp (-μ k * t)) t := by
      rw [funext hS]
      convert HasDerivAt.fun_sum (fun k (_ : k ∈ univ) =>
        (((hasDerivAt_id t).const_mul (-μ k)).exp).const_mul (w k)) using 1
      · rfl
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => by simp only [id_eq]; ring)
    simpa [dwellDensity] using congrArg Neg.neg hd.deriv
  let e := Fintype.equivFin A
  refine ⟨Fintype.card A, (fun k => w (e.symm k) * μ (e.symm k)),
    (fun k => μ (e.symm k)), fun k => ⟨mul_nonneg (hcoeff _).1 (hcoeff _).2.le, (hcoeff _).2⟩,
    ?_, fun t => ?_⟩
  · simp_rw [mul_div_cancel_right₀ _ (ne_of_gt (hcoeff _).2)]
    rw [e.symm.sum_comp]
    exact hnorm
  · change dwellDensity Q π A t =
      ∑ k, (fun i : A => w i * μ i * Real.exp (-μ i * t)) (e.symm k)
    exact (hf t).trans (e.symm.sum_comp (fun i : A => w i * μ i * Real.exp (-μ i * t))).symm

private theorem dwellSurvival_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1) (hstationary : π ᵥ* Q = 0)
    (hflux : 0 < entryFlux Q π A) : Tendsto (dwellSurvival Q π A) atTop (𝓝 0) := by
  let S := dwellSurvival Q π A
  let G (t : ℝ) := ∑ i : A, π i * ∑ j : A,
    ctmcTransition (Q.submatrix Subtype.val Subtype.val) t i j
  have hentry := (entryDistribution_properties Q π A hQ hπpos hflux).1
  have hP (t : ℝ) (ht : 0 ≤ t) (i j : A) :
      0 ≤ ctmcTransition (Q.submatrix Subtype.val Subtype.val) t i j := by
    apply ctmcTransition_nonneg_of_offDiag_nonneg _ ht
    intro a b hab
    exact hQ.nonneg_of_ne (fun h => hab (Subtype.ext h))
  have hSnn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ S t := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hentry i)
      (Finset.sum_nonneg fun j _ => hP t ht i j)
  have hGnn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hπpos i).le
      (Finset.sum_nonneg fun j _ => hP t ht i j)
  have hG0 : G 0 ≤ 1 := by
    calc
      _ = ∑ i : A, π i := by simp [G, Matrix.one_apply]
      _ = ∑ i ∈ A, π i := (Finset.sum_subtype A (fun _ => Iff.rfl) π).symm
      _ ≤ ∑ i, π i := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun i _ _ => (hπpos i).le)
      _ = 1 := hπsum
  have hs := dwellSurvival_contDiff Q π A
  have hanti : AntitoneOn S (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hs.continuous.continuousOn
      (hs.differentiable (by simp)).differentiableOn (fun t ht => by
        have hn := dwellDensity_nonneg Q π A hQ hentry t (interior_subset ht)
        simpa only [dwellDensity, neg_nonneg] using hn)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ T : ℝ, ∀ t ≥ T, S t < ε := by
    by_contra hn
    push Not at hn
    have hlower (t : ℝ) (ht : 0 ≤ t) : ε ≤ S t := by
      obtain ⟨u, hu, hεu⟩ := hn t
      exact hεu.trans (hanti ht (ht.trans hu) hu)
    let F (t : ℝ) := G t + (entryFlux Q π A * ε) * t
    have hd (t : ℝ) : HasDerivAt F
        (-entryFlux Q π A * S t + entryFlux Q π A * ε) t := by
      have hi : HasDerivAt (fun s : ℝ => (entryFlux Q π A * ε) * s)
          (entryFlux Q π A * ε) t := by
        simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul (entryFlux Q π A * ε)
      exact (correlation_hasDerivAt Q π A hstationary hflux t).add hi
    have hFant : AntitoneOn F (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
          rw [(hd t).deriv]
          have h := hlower t (interior_subset ht)
          nlinarith)
    let T := 1 / (entryFlux Q π A * ε) + 1
    have hT : 0 ≤ T := by
      exact add_nonneg (div_nonneg zero_le_one (mul_pos hflux hε).le) zero_le_one
    have hb := hFant (le_refl 0) hT hT
    have hc : (entryFlux Q π A * ε) * T = 1 + entryFlux Q π A * ε := by
      dsimp [T]
      field_simp [ne_of_gt hflux, ne_of_gt hε]
    have hgn := hGnn T hT
    dsimp only [F] at hb
    rw [hc] at hb
    nlinarith [mul_pos hflux hε]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := hsmall ε hε
  refine ⟨max T 0, fun t ht => ?_⟩
  have ht0 := (le_max_right T 0).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hSnn t ht0)]
  exact hT t ((le_max_left T 0).trans ht)

private theorem equilibrium_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (hQ : IsRateMatrix Q)
    (hirr : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hstationary : π ᵥ* Q = 0)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hdb : IsDetailedBalance π Q) :
    (∃ (n : ℕ) (c μ : Fin n → ℝ),
      (∀ k, 0 ≤ c k ∧ 0 < μ k) ∧ (∑ k, c k / μ k = 1) ∧
      ∀ t : ℝ, 0 ≤ t → dwellDensity Q π A t = ∑ k, c k * Real.exp (-μ k * t)) ∧
    ContDiff ℝ ⊤ (dwellDensity Q π A) ∧
    (∀ (m : ℕ) (t : ℝ), 0 ≤ t →
      0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (dwellDensity Q π A) t) ∧
    AntitoneOn (dwellDensity Q π A) (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → dwellDensity Q π A t ≤ dwellDensity Q π A 0) ∧
    ConvexOn ℝ (Set.Ici 0) (dwellSurvival Q π A) := by
  obtain ⟨n, c, μ, hcoeff, hnorm, hrepr⟩ :=
    equilibrium_density_mixture Q π A hQ hirr hπpos hstationary hA hAc hdb
  obtain ⟨hcm, hanti, hmax, hconvex⟩ := mixture_consequences Q π A n c μ hcoeff hrepr
  exact ⟨⟨n, c, μ, hcoeff, hnorm, fun t _ => hrepr t⟩,
    dwellDensity_contDiff Q π A, hcm, hanti, hmax, hconvex⟩

/-- **Monotone dwell-time densities under detailed balance.** For a finite irreducible
continuous-time Markov chain with stationary probability vector `π`, sample a visit to a
mesostate `A` at a stationary jump from its complement. Require `A` and its complement to be
nonempty, so entry flux is positive and a visit ends almost surely. Strict positivity of `π`
is the standard finite irreducible stationary-law condition. Irreducibility is imposed on the
matrix of off-diagonal jump rates, allowing missing edges.

Under detailed balance, the density is a finite sum `∑ₖ cₖ exp(-μₖ t)` with `cₖ ≥ 0` and
`μₖ > 0`, normalized by `∑ₖ cₖ / μₖ = 1`. It is smooth and completely monotone on `t ≥ 0`,
hence non-increasing with its maximum at zero; the survival is convex. A non-monotone density,
a peak above its value at zero, or a survival curve with a strictly concave portion rules out
detailed balance and entails positive stationary entropy production. The concavity test
`S''(t) < 0` is the curvature obstruction supplied by a sigmoidal survival curve. These are
forms of the equilibrium (Hopfield) barrier. A singleton mesostate has exponential survival
and density with rate equal to its total exit rate, without a detailed-balance assumption.

Sources: R. Shelansky, S. Abrahamsson, C. R. Brown, M. Doody, T. L. Lenstra, D. R. Larson and
H. Boeger, "Single gene analysis in yeast suggests nonequilibrium regulatory dynamics for
transcription", Nature Communications 15 (2024), 6226, Results (Figs. 2–3) and Supplementary
Information (Corollary 1, Theorem 4), https://doi.org/10.1038/s41467-024-50419-5;
Y. Tu, "The nonequilibrium mechanism for ultrasensitivity in a biological switch: sensing by
Maxwell's demons", PNAS 105 (2008), 11737–11741, https://doi.org/10.1073/pnas.0804641105. -/
public theorem dwellDensity_completelyMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hQ : IsRateMatrix Q)
    (hirreducible : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hstationary : π ᵥ* Q = 0) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    let S := dwellSurvival Q π A
    let f := dwellDensity Q π A
    0 < entryFlux Q π A ∧
    (∀ i : A, 0 ≤ entryDistribution Q π A i) ∧
    (∑ i : A, entryDistribution Q π A i = 1) ∧
    S 0 = 1 ∧ Tendsto S atTop (𝓝 0) ∧ ContDiff ℝ ⊤ S ∧
    (∀ t : ℝ, HasDerivAt S (-f t) t) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧
    (IsDetailedBalance π Q →
      (∃ (n : ℕ) (c μ : Fin n → ℝ),
        (∀ k, 0 ≤ c k ∧ 0 < μ k) ∧ (∑ k, c k / μ k = 1) ∧
        ∀ t : ℝ, 0 ≤ t → f t = ∑ k, c k * Real.exp (-μ k * t)) ∧
      ContDiff ℝ ⊤ f ∧
      (∀ (m : ℕ) (t : ℝ), 0 ≤ t → 0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m f t) ∧
      AntitoneOn f (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → f t ≤ f 0) ∧
      ConvexOn ℝ (Set.Ici 0) S) ∧
    ((¬AntitoneOn f (Set.Ici 0) ∨ f 0 < sSup (f '' Set.Ici 0) ∨
        ∃ t : ℝ, 0 ≤ t ∧ iteratedDeriv 2 S t < 0) →
      ¬IsDetailedBalance π Q ∧ 0 < entropyProduction Q π) ∧
    (∀ i : ι, A = {i} →
      let r := ∑ j ∈ univ.erase i, Q i j
      0 < r ∧ ∀ t : ℝ, 0 ≤ t →
        S t = Real.exp (-r * t) ∧ f t = r * Real.exp (-r * t))
    := by
  dsimp only
  have hflux := entryFlux_pos Q π A hQ hirreducible hπpos hA hAc
  obtain ⟨hentry, hnorm⟩ := entryDistribution_properties Q π A hQ hπpos hflux
  have heq := equilibrium_properties Q π A hQ hirreducible hπpos hstationary hA hAc
  refine ⟨hflux, hentry, hnorm, dwellSurvival_zero Q π A hnorm,
    dwellSurvival_tendsto Q π A hQ hπpos hπsum hstationary hflux, dwellSurvival_contDiff Q π A,
    dwellSurvival_hasDerivAt Q π A, dwellDensity_nonneg Q π A hQ hentry, heq, ?_, ?_⟩
  · intro ho
    have hnot : ¬IsDetailedBalance π Q := by
      intro hdb
      obtain ⟨_, _, hcm, hanti, hmax, _⟩ := heq hdb
      rcases ho with hanti' | hpeak | ⟨t, ht, hcurv⟩
      · exact hanti' hanti
      · have hsup : sSup (dwellDensity Q π A '' Set.Ici 0) ≤ dwellDensity Q π A 0 := by
          apply csSup_le (s := dwellDensity Q π A '' Set.Ici 0)
            ⟨dwellDensity Q π A 0, ⟨0, le_refl _, rfl⟩⟩
          rintro y ⟨t, ht, rfl⟩
          exact hmax t ht
        exact (not_lt_of_ge hsup) hpeak
      · have hn := hcm 1 t ht
        rw [curvature_identity] at hcurv
        simp only [pow_one, iteratedDeriv_one, neg_one_mul] at hn
        linarith
    exact ⟨hnot, entropyProduction_pos_of_not_detailedBalance Q π hQ hπpos hnot⟩
  · intro i hAi
    subst A
    exact singleton_formulas Q π hQ hirreducible hπpos i hAc


end WantedExt.Biology.MonotoneDwellTimeWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import all MathlibExt.LinearAlgebra.Matrix.PrincipalMinorTuring
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix

/-!
# An unstable principal subsystem with a wrong-sign determinant gives a steady Turing instability

Let $A$ be the Jacobian of the kinetics of an $n$-species reaction–diffusion system
$\partial_t u_i = D_i \partial_x^2 u_i + f_i(u)$ at a spatially uniform steady state, with
diffusion coefficients $D_1, \dots, D_n$. A Fourier mode of wavenumber $k$ evolves under
$C = A - k^2 \operatorname{diag}(D_1, \dots, D_n)$. If $A$ is Hurwitz and the principal
submatrix $A_J$ on all the species but one, $J = \{1, \dots, n\} \setminus \{j\}$, has a
determinant of the wrong sign, $(-1)^n \det A_J > 0$, then the subsystem on $J$ is unstable,
and for every $k \ne 0$ and every small enough common diffusion coefficient $\varepsilon > 0$
of the species in $J$ there is a value $\delta_c > 0$ of the diffusion coefficient $D_j$ of the
remaining species at which $C$ has the eigenvalue $0$, and $C$ has a positive real eigenvalue
for every larger $D_j$: a steady Turing instability.

## Main results

* `Matrix.IsHurwitz.exists_steady_turing_of_wrong_sign_minor`: for a Hurwitz real matrix $A$
  and an index $j$ with $(-1)^n \det A_J > 0$, the matrix $A_J$ has a positive real
  eigenvalue, and for every real $k \ne 0$ there is $\varepsilon_0 > 0$ such that for every
  $0 < \varepsilon < \varepsilon_0$ there is $\delta_c > 0$ with: $0$ is an eigenvalue of
  $A - k^2 \operatorname{diag}(D)$ for $D_i = \varepsilon$ ($i \ne j$) and $D_j = \delta_c$, and
  $A - k^2 \operatorname{diag}(D)$ has a positive real eigenvalue for $D_i = \varepsilon$
  ($i \ne j$) and every $D_j > \delta_c$.

## Implementation notes

* Eigenvalues are the complex eigenvalues of the real matrices, as in `Matrix.IsHurwitz`.
* The determinant of $A - k^2 \operatorname{diag}(D)$ is affine in $D_j$, with slope
  $-k^2$ times the determinant of its principal submatrix on $J$; at $\varepsilon = 0$ its
  value and slope have the signs of $(-1)^n$ and $(-1)^{n+1}$, by the stability of $A$ (the
  private `signed_det_pos` of `MathlibExt.LinearAlgebra.Matrix.PrincipalMinorTuring`) and the
  hypothesis on $A_J$, and they keep these signs for small $\varepsilon$ by continuity. A
  negative value at $0$ of the monic characteristic polynomial gives a positive real root.
* The converse direction, that nonnegative signed proper principal minors of a Hurwitz matrix
  exclude a zero eigenvalue of $A - \mu \operatorname{diag}(D)$ for all $\mu > 0$ and
  $D \ge 0$, is
  `WantedExt.Biology.PrincipalMinorTuringWanted.neg_one_pow_mul_det_sub_smul_diagonal_pos`.
* Not stated here: that for $n \ge 4$ the sign condition on all principal minors allows an
  unstable pair of nonreal eigenvalues; the classification of Turing bifurcations by the
  order of the smallest principal minor of the wrong sign.

## References

* R. A. Satnoianu, M. Menzinger and P. K. Maini, "Turing instabilities in general systems",
  J. Math. Biol. 41 (2000), 493–512, https://doi.org/10.1007/s002850000056 (not read).
* A. Anma, K. Sakamoto and T. Yoneda, "Unstable subsystems cause Turing instability",
  Kodai Math. J. 35 (2012), 215–247, https://doi.org/10.2996/kmj/1341401049, read on J-STAGE:
  Section 1.
-/

@[expose] public section

open Polynomial Filter Topology

namespace Matrix

open WantedExt.Biology.PrincipalMinorTuringWanted (signed_det_pos)

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real root of the characteristic polynomial of a real matrix is a complex eigenvalue. -/
private theorem ofReal_mem_spectrum_of_eval_charpoly {M : Matrix ι ι ℝ} {t : ℝ}
    (h : M.charpoly.eval t = 0) : (t : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_isRoot_charpoly]
  change (M.map (algebraMap ℝ ℂ)).charpoly.eval (t : ℂ) = 0
  rw [charpoly_map, Polynomial.eval_map]
  simpa only [Complex.coe_algebraMap, h, map_zero] using
    Polynomial.eval₂_at_apply (p := M.charpoly) (algebraMap ℝ ℂ) t

/-- A monic real polynomial that is negative at `0` has a positive root. -/
private theorem exists_pos_root_of_monic {p : ℝ[X]} (hp : p.Monic) (h0 : p.eval 0 < 0) :
    ∃ r : ℝ, 0 < r ∧ p.eval r = 0 := by
  have hdeg : 0 < p.degree := by
    by_contra h
    have hp1 : p = 1 :=
      eq_one_of_monic_natDegree_zero hp (natDegree_eq_zero_iff_degree_le_zero.mpr (not_lt.mp h))
    rw [hp1, eval_one] at h0
    linarith
  have htop : Tendsto (fun x => p.eval x) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [hp.leadingCoeff]; norm_num)
  obtain ⟨T, hT, hTv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htop.eventually (eventually_gt_atTop (0 : ℝ)))).exists
  obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc hT.le p.continuous.continuousOn
    ⟨h0.le, hTv.le⟩
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hrv⟩
  rintro rfl
  linarith

/-- The value of the characteristic polynomial at `0` is `det (-M)`. -/
private theorem eval_zero_charpoly (M : Matrix ι ι ℝ) : M.charpoly.eval 0 = (-M).det := by
  rw [eval_charpoly]
  simp

/-- A real square matrix `M` with `det (-M) < 0` has a positive real eigenvalue. -/
private theorem exists_pos_mem_spectrum_of_det_neg_lt {M : Matrix ι ι ℝ} (h : (-M).det < 0) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  obtain ⟨r, hr, hroot⟩ :=
    exists_pos_root_of_monic M.charpoly_monic (by rwa [eval_zero_charpoly])
  exact ⟨r, hr, ofReal_mem_spectrum_of_eval_charpoly hroot⟩

/-- A real square matrix `M` with `det (-M) = 0` has the eigenvalue `0`. -/
private theorem zero_mem_spectrum_of_det_neg_eq {M : Matrix ι ι ℝ} (h : (-M).det = 0) :
    (0 : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  have := ofReal_mem_spectrum_of_eval_charpoly (M := M) (t := 0)
    (by rw [eval_zero_charpoly, h])
  simpa using this

end Helpers

section Perturbation

variable {n : ℕ}

/-- The determinant of `A - c • diagonal d` is affine in the entry `d j`: replacing `d j` by `δ`
subtracts `c δ` times the principal minor on the other indices of the matrix with `d j = 0`. -/
private theorem det_sub_smul_diagonal_update (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (d : Fin n → ℝ) (j : Fin n) (δ : ℝ) :
    (A - c • diagonal (Function.update d j δ)).det =
      (A - c • diagonal (Function.update d j 0)).det - c * δ *
        ((A - c • diagonal (Function.update d j 0)).submatrix
          (Subtype.val : ({j}ᶜ : Finset (Fin n)) → Fin n) Subtype.val).det := by
  set N := A - c • diagonal (Function.update d j 0) with hN
  have hrow : A - c • diagonal (Function.update d j δ) =
      N.updateRow j (N j + (-(c * δ)) • Pi.single j 1) := by
    ext i l
    by_cases hi : i = j
    · subst hi
      by_cases hl : l = i
      · subst hl
        simp [hN, updateRow_apply]
        ring
      · simp [hN, updateRow_apply, Ne.symm hl, hl]
    · simp [hN, updateRow_apply, hi, diagonal_apply]
  have hcof : (N.updateRow j (Pi.single j 1)).det =
      (N.submatrix (Subtype.val : ({j}ᶜ : Finset (Fin n)) → Fin n) Subtype.val).det := by
    rw [← det_piecewise_one_eq_submatrix_det]
    congr 1
    ext i l
    by_cases hi : i = j
    · subst hi
      simp [updateRow_apply, Finset.piecewise, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [updateRow_apply, Finset.piecewise, hi]
  rw [hrow, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hcof]
  ring

end Perturbation

/-- **An unstable principal subsystem with a wrong-sign determinant gives a steady Turing
instability.** Let $n \ge 1$, let $A$ be a real $n \times n$ matrix that is Hurwitz (every
complex eigenvalue has negative real part), let $j$ be an index, and let $A_J$ be the principal
submatrix of $A$ on $J = \{1, \dots, n\} \setminus \{j\}$. Assume that $\det A_J$ has the
sign $(-1)^n$: $(-1)^n \det A_J > 0$ (for $n = 1$, $A_J$ is the empty matrix, of determinant
$1$, and the assumption fails; for $n = 2$ it says that the diagonal entry $a_{ii}$ of the other
index $i \ne j$ is positive). For real $\varepsilon$ and $\delta$ let $D(\varepsilon, \delta)$ be
the diagonal matrix with entries $D_i = \varepsilon$ for $i \ne j$ and $D_j = \delta$. Then

* $A_J$ has a positive real eigenvalue;
* for every real $k \ne 0$ there is $\varepsilon_0 > 0$ such that for every real
  $0 < \varepsilon < \varepsilon_0$ there is $\delta_c > 0$ with: $0$ is an eigenvalue of
  $A - k^2 D(\varepsilon, \delta_c)$, and for every real $\delta > \delta_c$ the matrix
  $A - k^2 D(\varepsilon, \delta)$ has a positive real eigenvalue.

Eigenvalues are complex eigenvalues of the real matrices.

Source: derived here. A. Anma, K. Sakamoto and T. Yoneda, "Unstable subsystems cause Turing
instability", Kodai Math. J. 35 (2012), 215–247, Section 1, describe Theorem 3 of
R. A. Satnoianu, M. Menzinger and P. K. Maini, "Turing instabilities in general systems",
J. Math. Biol. 41 (2000), 493–512 (not read), as a sufficient condition for Turing
instability. -/
theorem IsHurwitz.exists_steady_turing_of_wrong_sign_minor {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitz) (j : Fin n)
    (hJ : 0 < (-1) ^ n *
      (A.submatrix (Subtype.val : ({j}ᶜ : Finset (Fin n)) → Fin n) Subtype.val).det) :
    (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ
      ((A.submatrix (Subtype.val : ({j}ᶜ : Finset (Fin n)) → Fin n)
        (Subtype.val : ({j}ᶜ : Finset (Fin n)) → Fin n)).map (algebraMap ℝ ℂ))) ∧
      ∀ k : ℝ, k ≠ 0 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ δc : ℝ, 0 < δc ∧
        (0 : ℂ) ∈ spectrum ℂ ((A - k ^ 2 • diagonal (Function.update (fun _ => ε) j δc)).map
          (algebraMap ℝ ℂ)) ∧
        ∀ δ : ℝ, δc < δ → ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ
          ((A - k ^ 2 • diagonal (Function.update (fun _ => ε) j δ)).map (algebraMap ℝ ℂ)) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact j.elim0
  have hcardJ : Fintype.card ({j}ᶜ : Finset (Fin n)) = n - 1 := by
    simp
  have hsign : (-1 : ℝ) ^ n = -(-1) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ]
  refine ⟨?_, ?_⟩
  · -- the subsystem on `J` is unstable
    apply exists_pos_mem_spectrum_of_det_neg_lt
    rw [det_neg, hcardJ]
    rw [hsign, neg_mul] at hJ
    linarith
  · intro k hk
    have hk2 : 0 < k ^ 2 := by positivity
    -- the matrix with `D_j = 0`, as a function of the common coefficient `ε` of the others
    set N : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun ε => A - k ^ 2 • diagonal (Function.update (fun _ => ε) j 0) with hNdef
    have hNcont : Continuous N := by
      refine continuous_pi fun i => continuous_pi fun l => ?_
      by_cases hil : i = l
      · subst hil
        by_cases hi : i = j
        · subst hi
          simpa [hNdef] using continuous_const
        · simp only [hNdef]
          fun_prop
      · simpa [hNdef, hil] using continuous_const
    set a : ℝ → ℝ := fun ε => (-1) ^ n * (N ε).det with ha_def
    set b : ℝ → ℝ := fun ε => (-1) ^ n *
      ((N ε).submatrix (Subtype.val : ({j}ᶜ : Finset (Fin n)) → Fin n) Subtype.val).det
      with hb_def
    have ha : Continuous a := continuous_const.mul hNcont.matrix_det
    have hb : Continuous b := continuous_const.mul (hNcont.matrix_submatrix _ _).matrix_det
    have hN0 : N 0 = A := by
      simp [hNdef]
    have ha0 : 0 < a 0 := by
      simp only [ha_def, hN0]
      exact signed_det_pos A hA
    have hb0 : 0 < b 0 := by
      simp only [hb_def, hN0]
      exact hJ
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp
      (((ha.tendsto 0).eventually (lt_mem_nhds ha0)).and
        ((hb.tendsto 0).eventually (lt_mem_nhds hb0)))
    refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
    obtain ⟨haε, hbε⟩ := hball (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε])
    -- the signed determinant is affine in `D_j = δ`
    have hdet : ∀ δ : ℝ, (-1) ^ n *
        (A - k ^ 2 • diagonal (Function.update (fun _ => ε) j δ)).det = a ε - k ^ 2 * δ * b ε := by
      intro δ
      rw [det_sub_smul_diagonal_update A (k ^ 2) (fun _ => ε) j δ]
      simp only [ha_def, hb_def, hNdef]
      ring
    have hneg : ∀ M : Matrix (Fin n) (Fin n) ℝ, (-M).det = (-1) ^ n * M.det := fun M => by
      rw [det_neg, Fintype.card_fin]
    have hkb : 0 < k ^ 2 * b ε := mul_pos hk2 hbε
    set δc := a ε / (k ^ 2 * b ε) with hδc
    have haδ : a ε = k ^ 2 * δc * b ε := by
      rw [hδc]
      field_simp
    refine ⟨δc, div_pos haε hkb, ?_, fun δ hδ => ?_⟩
    · apply zero_mem_spectrum_of_det_neg_eq
      rw [hneg, hdet, haδ]
      ring
    · apply exists_pos_mem_spectrum_of_det_neg_lt
      rw [hneg, hdet, haδ]
      nlinarith

end Matrix

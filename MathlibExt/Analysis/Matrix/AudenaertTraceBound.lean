/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant

/-!
# The Audenaert trace inequality for positive semidefinite matrices

The two matrices need not commute or have trace one. Besides the real-power form, the endpoint
bounds are given with projection onto the support in place of the zeroth power.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Matrix
namespace ChernoffTrace

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- Both exponents are nonnegative. Multiplication in the functional calculus therefore works
-- even at the zero eigenvalue without an invertibility assumption.
private lemma complement {n : ℕ} (A : Sq n) (hA : 0 ≤ A) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    A ^ s * A ^ (1 - s) = A := by
  calc A ^ s * A ^ (1 - s) = cfc (fun x : ℝ≥0 ↦ x ^ s * x ^ (1 - s)) A := by
         rw [CFC.rpow_def, CFC.rpow_def, cfc_mul ..]
       _ = cfc (fun x : ℝ≥0 ↦ x) A := by
         apply cfc_congr
         intro x _
         change x ^ s * x ^ (1 - s) = x
         rw [← NNReal.rpow_add_of_nonneg _ hs.1 (sub_nonneg.mpr hs.2)]
         simp
       _ = A := cfc_id' ℝ≥0 A hA

private lemma trpos {n : ℕ} {X Y : Sq n} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ (X * Y).trace.re :=
  (nonneg_iff_posSemidef.mp hx).trace_mul_nonneg_re (nonneg_iff_posSemidef.mp hy)

private lemma jordan {n : ℕ} {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A + B - CFC.abs (A - B)).trace.re = 2 * (A.trace.re - (A - B)⁺.trace.re) := by
  have hh : IsSelfAdjoint (A - B) := ha.isHermitian.sub hb.isHermitian
  have hsum := CFC.posPart_add_negPart (A - B) hh
  have hdiff := CFC.posPart_sub_negPart (A - B) hh
  apply_fun (fun W : Sq n ↦ W.trace.re) at hsum hdiff
  simp only [trace_add, trace_sub, Complex.add_re, Complex.sub_re] at hsum hdiff ⊢
  linarith only [hsum, hdiff]

-- XY need not be Hermitian, but its trace is real when both factors are Hermitian.
private lemma trace_order {n : ℕ} {A B X Y : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : (A + B - CFC.abs (A - B)).trace.re ≤ 2 * (X * Y).trace.re) :
    (A + B - CFC.abs (A - B)).trace ≤ 2 * (X * Y).trace := by
  have hab : (CFC.abs (A - B)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)).isHermitian
  have hself := (ha.isHermitian.add hb.isHermitian).sub hab
  have hi : (A + B - CFC.abs (A - B)).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star _ = _
    rw [← trace_conjTranspose, hself.eq]
  have hxy : (X * Y).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star _ = _
    rw [← trace_conjTranspose, conjTranspose_mul, hx.eq, hy.eq, trace_mul_comm]
  apply Complex.le_def.mpr
  constructor
  · simpa [Complex.mul_re] using h
  · rw [hi]
    simp [Complex.mul_im, hxy]

-- At an endpoint avoid any appeal to continuity of t ↦ A^t at zero. A positive
-- contraction fixing A suffices in place of its support projection.
private lemma contraction_bound {n : ℕ} {A B P : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : 0 ≤ P) (h₁ : P ≤ 1) (hfix : P * A = A) :
    (A + B - CFC.abs (A - B)).trace.re ≤ 2 * (P * B).trace.re := by
  let X := A - B
  have hh : IsSelfAdjoint X := ha.isHermitian.sub hb.isHermitian
  have hJ : X⁺ - X⁻ = X := CFC.posPart_sub_negPart X hh
  have hp₁ := trpos (sub_nonneg.mpr h₁) (CFC.posPart_nonneg X)
  have hp₂ := trpos hp (CFC.negPart_nonneg X)
  have ht := congrArg (fun Y : Sq n ↦ (P * Y).trace.re) hJ
  change (P * (X⁺ - X⁻)).trace.re = (P * (A - B)).trace.re at ht
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, Complex.sub_re, hfix]
    at hp₁ ht
  rw [jordan ha hb]
  change 2 * (A.trace.re - X⁺.trace.re) ≤ _
  linarith only [hp₁, hp₂, ht]

private noncomputable def support {n : ℕ} (A : Sq n) :=
  cfc (fun x : ℝ ↦ if x = 0 then 0 else 1) A

private lemma support_props {n : ℕ} {A : Sq n} (ha : A.PosSemidef) :
    0 ≤ support A ∧ support A ≤ 1 ∧ support A * A = A := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hc : ContinuousOn f (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  refine ⟨cfc_nonneg (fun x _ ↦ by split <;> norm_num),
    cfc_le_one _ _ (fun x _ ↦ by split <;> norm_num), ?_⟩
  change cfc f A * A = A
  calc cfc f A * A = cfc f A * cfc (fun x : ℝ ↦ x) A := by
         rw [cfc_id' ℝ A ha.isHermitian.isSelfAdjoint]
       _ = cfc (fun x : ℝ ↦ f x * x) A := by rw [cfc_mul _ _ _ hc]
       _ = cfc (fun x : ℝ ↦ x) A := by
         apply cfc_congr
         intro x _
         by_cases h : x = 0 <;> simp [f, h]
       _ = A := cfc_id' ℝ A ha.isHermitian.isSelfAdjoint

end ChernoffTrace

open ChernoffTrace in
/-- **Audenaert trace bound for fractional powers of positive semidefinite matrices.**
For complex positive semidefinite matrices $A,B$ of the same size and $0\le s\le1$,
$\operatorname{tr}(A+B-|A-B|)\le2\operatorname{tr}(A^sB^{1-s})$, where $|X|=\sqrt{X^*X}$.
Both traces are real even when $A$ and $B$ do not commute. Here the unital real power gives
$A^0=I$ on the entire space, including the kernel of a singular $A$; likewise for $B^0$.

Source: K. M. R. Audenaert et al., *Discriminating States: The Quantum Chernoff Bound*, Physical
Review Letters 98 (2007), 160501 (https://doi.org/10.1103/PhysRevLett.98.160501), read in
arXiv:quant-ph/0610027v1, Theorem 1, (4), p. 2 (https://arxiv.org/pdf/quant-ph/0610027v1#page=2).
The interior is (4). The endpoint formulation with the full identity rather than the support
projection is derived here; these conventions agree for an invertible base. -/
theorem PosSemidef.audenaert_trace_bound {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (A + B - CFC.abs (A - B)).trace ≤ 2 * (A ^ s * B ^ (1 - s)).trace := by
  apply trace_order ha hb (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
    (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  let C := (A - B)⁺ + B
  have hAC : A ≤ C := sub_le_iff_le_add.mp (CFC.le_posPart (ha.isHermitian.sub hb.isHermitian))
  have hBC : B ≤ C := le_add_of_nonneg_left (CFC.posPart_nonneg _)
  have hC := hb.nonneg.trans hBC
  have ht : 1 - s ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have diff {p : ℝ} (hx : p ∈ Set.Icc 0 1) : 0 ≤ C ^ p - A ^ p :=
    sub_nonneg.mpr (CFC.rpow_le_rpow hx hAC)
  have diff' {p : ℝ} (hx : p ∈ Set.Icc 0 1) : 0 ≤ C ^ p - B ^ p :=
    sub_nonneg.mpr (CFC.rpow_le_rpow hx hBC)
  have h₁ := trpos (CFC.rpow_nonneg (a := A) (y := s)) (diff ht)
  have h₂ := trpos (diff hs) (diff' ht)
  have h₃ := trpos (diff' hs) (CFC.rpow_nonneg (a := B) (y := 1 - s))
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, complement _ ha.nonneg hs,
    complement _ hb.nonneg hs, complement _ hC hs] at h₁ h₂ h₃
  have htr : C.trace.re = (A - B)⁺.trace.re + B.trace.re := by simp [C]
  rw [jordan ha hb]
  linarith only [h₁, h₂, h₃, htr]

open ChernoffTrace in
/-- **Audenaert trace bound at the support-projection endpoints.**
Let $A,B$ be complex positive semidefinite matrices and let $P_A,P_B$ be their spectral
projections onto the nonzero eigenspaces. The trace $\operatorname{tr}(A+B-|A-B|)$ is at
most both $2\operatorname{tr}(P_A B)$ and $2\operatorname{tr}(A P_B)$. Thus the endpoint
bounds hold also when exponent zero acts by zero on the kernel, rather than by the identity.

Source: K. M. R. Audenaert et al., *Discriminating States: The Quantum Chernoff Bound*, Physical
Review Letters 98 (2007), 160501 (https://doi.org/10.1103/PhysRevLett.98.160501), read in
arXiv:quant-ph/0610027v1, Theorem 1, (4), p. 2 (https://arxiv.org/pdf/quant-ph/0610027v1#page=2).
The pure-state discussion on pp. 3–4 evaluates exponent zero on the support. The two endpoint
inequalities are written here with those projections explicitly. -/
theorem PosSemidef.audenaert_trace_support_endpoints {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let p := fun x : ℝ ↦ if x = 0 then 0 else (1 : ℝ)
    (A + B - CFC.abs (A - B)).trace ≤ 2 * (cfc p A * B).trace ∧
      (A + B - CFC.abs (A - B)).trace ≤ 2 * (A * cfc p B).trace := by
  intro p
  obtain ⟨pa, pa₁, hpa⟩ := support_props ha
  obtain ⟨pb, pb₁, hpb⟩ := support_props hb
  constructor
  · apply trace_order ha hb (nonneg_iff_posSemidef.mp pa).isHermitian hb.isHermitian
    exact contraction_bound ha hb pa pa₁ hpa
  · apply trace_order ha hb ha.isHermitian (nonneg_iff_posSemidef.mp pb).isHermitian
    rw [add_comm A B, ← CFC.abs_neg (A - B), neg_sub, trace_mul_comm A (support B)]
    exact contraction_bound hb ha pb pb₁ hpb

end Matrix

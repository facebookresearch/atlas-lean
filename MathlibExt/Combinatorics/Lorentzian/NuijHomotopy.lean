/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.MConvexShift
public import MathlibExt.Combinatorics.Lorentzian.QuadraticSignature

/-!
# Lorentzian polynomials are limits of strictly Lorentzian ones

Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Lemma 2.12 and
Theorem 2.13: every Lorentzian polynomial in `n > 0` variables is a limit of strictly Lorentzian
polynomials. The operators `1 + θ wᵢ ∂ⱼ` preserving Lorentzian polynomials (Proposition 2.7) are
a hypothesis here.

The proof avoids the paper's Theorem 2.10. Write `T(θ, -) = ∏_{i ≠ m} (1 + θ wᵢ ∂ₘ)^d` and
`C(θ, -) = ∏_{j ≠ m} (1 + θ wₘ ∂ⱼ)^d`, and let `g ≠ 0` be Lorentzian of degree `d`.

* For `θ > 0`, `T(θ, C(θ, g))` has positive coefficients: `C` moves every unit of a monomial of
  `g` onto `wₘ` and `T` spreads them out again, and no cancellation occurs since all
  coefficients involved are nonnegative.
* **Lemma 2.12**: for `θ > 0`, `T(θ, -)` maps Lorentzian polynomials with positive coefficients
  to strictly Lorentzian ones. The quadratic forms `∂^α f` are handled through the matrices
  `(∂ⱼ ∂ₖ ∂^α f)(0)`, which are scaled coefficients of `f`; "two distinct real zeros on the
  line `x eₘ - v`" becomes a negative value of the quadratic form on that line, and the claims
  (I), (II), (III) of the paper become identities between these matrices.
* `T(θ, T(θ, C(θ, g)))` is therefore strictly Lorentzian for `θ > 0` and tends to `g` as
  `θ → 0`; the zero polynomial is the limit of `T(1, T(1, C(1, c wₘ^d)))` as `c → 0`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open Finsupp MvPolynomial Topology Filter
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

namespace NuijHomotopy

variable {σ : Type*} [Fintype σ]

/-- The product `β! = ∏ₗ (β l)!` of the factorials of the entries of `β`. -/
noncomputable def facProd (β : σ →₀ ℕ) : ℝ := ∏ l, ((β l).factorial : ℝ)

theorem facProd_pos (β : σ →₀ ℕ) : 0 < facProd β :=
  Finset.prod_pos fun l _ => by positivity

theorem facProd_zero : facProd (0 : σ →₀ ℕ) = 1 := by simp [facProd]

theorem facProd_add_single (β : σ →₀ ℕ) (i : σ) :
    facProd (β + single i 1) = (β i + 1) * facProd β := by
  classical
  unfold facProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun l => ((β l).factorial : ℝ)) (Finset.mem_univ i),
    Finset.prod_congr rfl (g := fun l => ((β l).factorial : ℝ)) (fun l hl => by
      rw [Finset.mem_erase] at hl; simp [Ne.symm hl.1])]
  simp [Nat.factorial_succ]
  ring

/-- The scaled coefficient `β! · [w^β] F`, the value at the origin of `∂^β F`. -/
noncomputable def scoeff (F : MvPolynomial σ ℝ) (β : σ →₀ ℕ) : ℝ := facProd β * F.coeff β

theorem scoeff_add (F G : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    scoeff (F + G) β = scoeff F β + scoeff G β := by
  simp [scoeff, mul_add]

theorem scoeff_smul (c : ℝ) (F : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    scoeff (c • F) β = c * scoeff F β := by
  simp [scoeff]; ring

theorem scoeff_pderiv (F : MvPolynomial σ ℝ) (i : σ) (β : σ →₀ ℕ) :
    scoeff (pderiv i F) β = scoeff F (β + single i 1) := by
  rw [scoeff, scoeff, coeff_pderiv, facProd_add_single]; ring

theorem scoeff_X_mul_pderiv (F : MvPolynomial σ ℝ) (i j : σ) (β : σ →₀ ℕ) :
    scoeff (X i * pderiv j F) β = (β i : ℝ) * scoeff F (β - single i 1 + single j 1) := by
  classical
  rw [scoeff, coeff_X_mul']
  split_ifs with h
  · obtain ⟨δ, rfl⟩ : ∃ δ, β = δ + single i 1 := ⟨β - single i 1, (tsub_add_cancel_of_le
      (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 h)))).symm⟩
    have := scoeff_pderiv F j δ
    rw [scoeff, scoeff] at this
    rw [add_tsub_cancel_right, facProd_add_single, scoeff, ← this]
    simp; ring
  · simp [Finsupp.notMem_support_iff.1 h]

theorem scoeff_shiftOp (θ : ℝ) (F : MvPolynomial σ ℝ) (i j : σ) (β : σ →₀ ℕ) :
    scoeff (shiftOp θ i j F) β = scoeff F β + θ * β i * scoeff F (β - single i 1 + single j 1) := by
  rw [shiftOp, scoeff_add, scoeff_smul, scoeff_X_mul_pderiv]; ring

theorem scoeff_pos_iff (F : MvPolynomial σ ℝ) (β : σ →₀ ℕ) : 0 < scoeff F β ↔ 0 < F.coeff β := by
  rw [scoeff]
  exact ⟨fun h => pos_of_mul_pos_right h (facProd_pos β).le, mul_pos (facProd_pos β)⟩

theorem scoeff_nonneg_iff (F : MvPolynomial σ ℝ) (β : σ →₀ ℕ) : 0 ≤ scoeff F β ↔ 0 ≤ F.coeff β := by
  rw [scoeff]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h (facProd_pos β), mul_nonneg (facProd_pos β).le⟩

/-- The matrix `(∂ⱼ ∂ₖ ∂^α F)(0)`; for `|α| = deg F - 2` this is the Hessian of the quadratic
form `∂^α F`. -/
noncomputable def coeffMatrix (α : σ →₀ ℕ) (F : MvPolynomial σ ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun j k => scoeff F (α + single j 1 + single k 1)

theorem coeffMatrix_apply (α : σ →₀ ℕ) (F : MvPolynomial σ ℝ) (j k : σ) :
    coeffMatrix α F j k = scoeff F (α + single j 1 + single k 1) := rfl

theorem coeffMatrix_isSymm (α : σ →₀ ℕ) (F : MvPolynomial σ ℝ) : (coeffMatrix α F).IsSymm := by
  ext j k; simp [coeffMatrix, add_right_comm]

theorem coeffMatrix_pderiv (α : σ →₀ ℕ) (F : MvPolynomial σ ℝ) (i : σ) :
    coeffMatrix α (pderiv i F) = coeffMatrix (α + single i 1) F := by
  ext j k; simp only [coeffMatrix, Matrix.of_apply, scoeff_pderiv]; congr 1; abel

theorem hessian_eq_coeffMatrix {n : ℕ} (f : H n 2) : f.hessian = coeffMatrix 0 f.1 := by
  have h1 : ∀ j : Fin n, facProd (single j 1) = 1 := fun j => by
    simpa [facProd_zero] using facProd_add_single (0 : Fin n →₀ ℕ) j
  ext j k
  simp only [H.hessian, coeffMatrix, Matrix.of_apply, zero_add, scoeff, facProd_add_single, h1]
  split_ifs with h
  · subst h; rw [← Finsupp.single_add]; norm_num
  · simp [h]

theorem bform_eq_sum (A : Matrix σ σ ℝ) (x y : σ → ℝ) :
    bform A x y = ∑ j, ∑ k, x j * A j k * y k := by
  simp [bform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem bform_piSingle_left [DecidableEq σ] (A : Matrix σ σ ℝ) (m : σ) (y : σ → ℝ) :
    bform A (Pi.single m 1) y = ∑ k, A m k * y k := by
  simp [bform_eq_sum, Pi.single_apply]

theorem bform_piSingle_right [DecidableEq σ] (A : Matrix σ σ ℝ) (m : σ) (x : σ → ℝ) :
    bform A x (Pi.single m 1) = ∑ j, x j * A j m := by
  simp [bform_eq_sum, Pi.single_apply]

theorem scoeff_shiftOp_add_single_add_single [DecidableEq σ] (θ : ℝ) (F : MvPolynomial σ ℝ)
    {i m : σ} (him : i ≠ m) (α : σ →₀ ℕ) (j k : σ) :
    scoeff (shiftOp θ i m F) (α + single j 1 + single k 1) =
      scoeff F (α + single j 1 + single k 1) +
      θ * ((α i : ℝ) * scoeff F (α - single i 1 + single m 1 + single j 1 + single k 1) +
        (if j = i then scoeff F (α + single m 1 + single k 1) else 0) +
        (if k = i then scoeff F (α + single j 1 + single m 1) else 0)) := by
  rw [scoeff_shiftOp]
  have hβ : ((((α + single j 1 + single k 1 : σ →₀ ℕ) i : ℕ)) : ℝ) =
      α i + (if j = i then 1 else 0) + (if k = i then 1 else 0) := by
    simp only [coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> simp
  rw [hβ]
  have e1 : (α i : ℝ) * scoeff F (α + single j 1 + single k 1 - single i 1 + single m 1) =
      α i * scoeff F (α - single i 1 + single m 1 + single j 1 + single k 1) := by
    rcases Nat.eq_zero_or_pos (α i) with h | h
    · simp [h]
    · congr 2; ext l
      simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
  have e2 : (if j = i then (1:ℝ) else 0) * scoeff F (α + single j 1 + single k 1 - single i 1 +
      single m 1) = if j = i then scoeff F (α + single m 1 + single k 1) else 0 := by
    split_ifs with h
    · subst h; rw [one_mul]; congr 1; ext l
      simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    · simp
  have e3 : (if k = i then (1:ℝ) else 0) * scoeff F (α + single j 1 + single k 1 - single i 1 +
      single m 1) = if k = i then scoeff F (α + single j 1 + single m 1) else 0 := by
    split_ifs with h
    · subst h; rw [one_mul]; congr 1; ext l
      simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    · simp
  linear_combination θ * e1 + θ * e2 + θ * e3

theorem bform_coeffMatrix_shiftOp [DecidableEq σ] (θ : ℝ) (F : MvPolynomial σ ℝ) {i m : σ}
    (him : i ≠ m) (α : σ →₀ ℕ) (x y : σ → ℝ) :
    bform (coeffMatrix α (shiftOp θ i m F)) x y = bform (coeffMatrix α F) x y +
      θ * ((α i : ℝ) * bform (coeffMatrix (α - single i 1 + single m 1) F) x y +
        x i * bform (coeffMatrix α F) (Pi.single m 1) y +
        y i * bform (coeffMatrix α F) x (Pi.single m 1)) := by
  have h3 : ∀ c : σ → ℝ, ∑ j, ∑ k, x j * (if j = i then c k else 0) * y k =
      x i * ∑ k, c k * y k := fun c => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [Finset.mul_sum, mul_assoc]
  have h4 : ∀ c : σ → ℝ, ∑ j, ∑ k, x j * (if k = i then c j else 0) * y k =
      y i * ∑ j, x j * c j := fun c => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp; ring
  rw [bform_piSingle_left, bform_piSingle_right, bform_eq_sum, bform_eq_sum, bform_eq_sum]
  simp only [coeffMatrix_apply, scoeff_shiftOp_add_single_add_single θ F him]
  have e : ∀ j k, x j * (scoeff F (α + single j 1 + single k 1) +
      θ * ((α i : ℝ) * scoeff F (α - single i 1 + single m 1 + single j 1 + single k 1) +
        (if j = i then scoeff F (α + single m 1 + single k 1) else 0) +
        (if k = i then scoeff F (α + single j 1 + single m 1) else 0))) * y k =
      x j * scoeff F (α + single j 1 + single k 1) * y k +
      θ * ((α i : ℝ) *
        (x j * scoeff F (α - single i 1 + single m 1 + single j 1 + single k 1) * y k))
      + θ * (x j * (if j = i then scoeff F (α + single m 1 + single k 1) else 0) * y k)
      + θ * (x j * (if k = i then scoeff F (α + single j 1 + single m 1) else 0) * y k) := by
    intro j k; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3, h4]
  ring

theorem eq_zero_of_forall_mul_add_sq_nonneg {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * c) :
    b = 0 := by
  by_contra hb
  have hs : 0 < |c| + 1 := by positivity
  have h1 := h (-b / (|c| + 1))
  have hc : c ≤ |c| := le_abs_self c
  have hb2 : 0 < b ^ 2 := by positivity
  have key : -b / (|c| + 1) * b + (-b / (|c| + 1)) ^ 2 * c =
      b ^ 2 * (c - (|c| + 1)) / (|c| + 1) ^ 2 := by field_simp; ring
  rw [key] at h1
  have : b ^ 2 * (c - (|c| + 1)) / (|c| + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb2 (by linarith)) (by positivity)
  linarith

variable {Q : Matrix σ σ ℝ}

theorem bform_add_smul_self (hQ : Q.IsSymm) (u e : σ → ℝ) (t : ℝ) :
    bform Q (u + t • e) (u + t • e) =
      bform Q u u + t * (2 * bform Q e u) + t ^ 2 * bform Q e e := by
  simp only [bform_add_left, bform_add_right, bform_smul_left, bform_smul_right, bform_comm hQ u e]
  ring

theorem nonpos_of_atMostOnePos (h : AtMostOnePos Q) {p w : σ → ℝ} (hp : 0 < bform Q p p)
    (hpw : bform Q p w = 0) : bform Q w w ≤ 0 := by
  have := h p w hp
  rw [hpw] at this
  by_contra hw
  have := mul_pos hp (lt_of_not_ge hw)
  linarith

theorem bform_eq_zero_of_atMostOnePos (hQ : Q.IsSymm) (h : AtMostOnePos Q) {p u : σ → ℝ}
    (hp : 0 < bform Q p p) (hpu : bform Q p u = 0) (huu : bform Q u u = 0) (w : σ → ℝ) :
    bform Q w u = 0 := by
  set s := bform Q p w / bform Q p p
  set z := w - s • p
  have hpz : bform Q p z = 0 := by
    simp only [z, bform_sub_right, bform_smul_right, s]; field_simp; ring
  have hz : bform Q u z = 0 := by
    have : ∀ t : ℝ, 0 ≤ t * (-(2 * bform Q z u)) + t ^ 2 * (-bform Q z z) := fun t => by
      have h1 : bform Q p (u + t • z) = 0 := by
        rw [bform_add_right, bform_smul_right, hpu, hpz]; ring
      have h2 := nonpos_of_atMostOnePos h hp h1
      rw [bform_add_smul_self hQ, huu] at h2
      linarith
    have := eq_zero_of_forall_mul_add_sq_nonneg this
    rw [bform_comm hQ]; linarith
  have hw : w = z + s • p := by simp [z]
  rw [bform_comm hQ, hw, bform_add_right, bform_smul_right, hz, bform_comm hQ u p, hpu]; ring

/-- Some point of the line `x e - v` has negative value. -/
def NegLine (Q : Matrix σ σ ℝ) (e v : σ → ℝ) : Prop :=
  ∃ x : ℝ, bform Q (x • e - v) (x • e - v) < 0

/-- The point of the line `x e - v` that is `Q`-orthogonal to `e`. -/
noncomputable def minPt (Q : Matrix σ σ ℝ) (e v : σ → ℝ) : σ → ℝ :=
  (bform Q e v / bform Q e e) • e - v

theorem bform_minPt {e : σ → ℝ} (v : σ → ℝ) (he : bform Q e e ≠ 0) :
    bform Q e (minPt Q e v) = 0 := by
  rw [minPt, bform_sub_right, bform_smul_right]; field_simp; ring

theorem bform_line (hQ : Q.IsSymm) {e : σ → ℝ} (v : σ → ℝ) (he : bform Q e e ≠ 0) (x : ℝ) :
    bform Q (x • e - v) (x • e - v) = bform Q (minPt Q e v) (minPt Q e v) +
      (x - bform Q e v / bform Q e e) ^ 2 * bform Q e e := by
  have : x • e - v = minPt Q e v + (x - bform Q e v / bform Q e e) • e := by
    simp only [minPt, sub_smul]; abel
  rw [this, bform_add_smul_self hQ, bform_minPt v he]; ring

theorem negLine_iff (hQ : Q.IsSymm) {e : σ → ℝ} (v : σ → ℝ) (he : 0 < bform Q e e) :
    NegLine Q e v ↔ bform Q (minPt Q e v) (minPt Q e v) < 0 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [bform_line hQ v he.ne'] at hx
    nlinarith [sq_nonneg (x - bform Q e v / bform Q e e)]
  · intro h
    exact ⟨_, h⟩

theorem bform_piSingle_piSingle [DecidableEq σ] (A : Matrix σ σ ℝ) (a b : σ) :
    bform A (Pi.single a 1) (Pi.single b 1) = A a b := by
  simp [bform_piSingle_left, Pi.single_apply]

theorem coeffMatrix_row {α : σ →₀ ℕ} {i m : σ} (hα : α i ≠ 0) (F : MvPolynomial σ ℝ) (k : σ) :
    coeffMatrix (α - single i 1 + single m 1) F i k = coeffMatrix α F m k := by
  classical
  simp only [coeffMatrix_apply]
  congr 1; ext l
  simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

omit [Fintype σ] in
theorem shift_apply_single {i m : σ} (him : i ≠ m) {α : σ →₀ ℕ} :
    (α - single i 1 + single m 1 : σ →₀ ℕ) i = α i - 1 := by
  classical
  simp [him]

theorem alpha_term_nonpos [DecidableEq σ] {α : σ →₀ ℕ} {i m : σ} (F : MvPolynomial σ ℝ)
    (h' : α i ≠ 0 → AtMostOnePos (coeffMatrix (α - single i 1 + single m 1) F) ∧
      0 < coeffMatrix (α - single i 1 + single m 1) F i i)
    {u : σ → ℝ} (heu : bform (coeffMatrix α F) (Pi.single m 1) u = 0) :
    (α i : ℝ) * bform (coeffMatrix (α - single i 1 + single m 1) F) u u ≤ 0 := by
  by_cases hα : α i = 0
  · simp [hα]
  obtain ⟨h1, h2⟩ := h' hα
  have hrow : bform (coeffMatrix (α - single i 1 + single m 1) F) (Pi.single i 1) u = 0 := by
    rw [bform_piSingle_left, ← heu, bform_piSingle_left]
    exact Finset.sum_congr rfl fun k _ => by rw [coeffMatrix_row hα]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (nonpos_of_atMostOnePos h1 (by rwa [bform_piSingle_piSingle]) hrow)

/-- Claim (I) in the proof of Brändén–Huh, Lemma 2.12. -/
theorem negLine_shift [DecidableEq σ] {θ : ℝ} (hθ : 0 ≤ θ) (F : MvPolynomial σ ℝ) {i m : σ}
    (him : i ≠ m) {α : σ →₀ ℕ} (hpos : 0 < coeffMatrix α F m m)
    (h' : α i ≠ 0 → AtMostOnePos (coeffMatrix (α - single i 1 + single m 1) F) ∧
      0 < coeffMatrix (α - single i 1 + single m 1) F i i)
    {v : σ → ℝ} (h : NegLine (coeffMatrix α F) (Pi.single m 1) v) :
    NegLine (coeffMatrix α (shiftOp θ i m F)) (Pi.single m 1) v := by
  have he : 0 < bform (coeffMatrix α F) (Pi.single m 1) (Pi.single m 1) := by
    rwa [bform_piSingle_piSingle]
  rw [negLine_iff (coeffMatrix_isSymm _ _) v he] at h
  have heu := bform_minPt (Q := coeffMatrix α F) v he.ne'
  refine ⟨bform (coeffMatrix α F) (Pi.single m 1) v /
    bform (coeffMatrix α F) (Pi.single m 1) (Pi.single m 1), ?_⟩
  change bform _ (minPt (coeffMatrix α F) (Pi.single m 1) v)
    (minPt (coeffMatrix α F) (Pi.single m 1) v) < 0
  rw [bform_coeffMatrix_shiftOp θ F him, bform_comm (coeffMatrix_isSymm α F) _ (Pi.single m 1), heu]
  have := alpha_term_nonpos F h' heu
  nlinarith

section Iterate

variable [DecidableEq σ] {Fs : ℕ → MvPolynomial σ ℝ} {θ : ℝ} {i m : σ} {A : Set (σ →₀ ℕ)}

theorem iterate_kernel (hθ : 0 < θ) (him : i ≠ m)
    (hFs : ∀ k, Fs (k + 1) = shiftOp θ i m (Fs k))
    (hA : ∀ α ∈ A, α i ≠ 0 → α - single i 1 + single m 1 ∈ A)
    (hamop : ∀ k, ∀ α ∈ A, AtMostOnePos (coeffMatrix α (Fs k)))
    (hdiag : ∀ k, ∀ α ∈ A, ∀ j, 0 < coeffMatrix α (Fs k) j j) (u : σ → ℝ) :
    ∀ (s : ℕ) (α : σ →₀ ℕ) (K : ℕ), α i = s → α ∈ A → s + 1 ≤ K →
      (∀ k ≤ K, bform (coeffMatrix α (Fs k)) (Pi.single m 1) u = 0 ∧
        bform (coeffMatrix α (Fs k)) u u = 0) →
      u i = 0 := by
  intro s
  induction s with
  | zero =>
    intro α K hs hα hK h
    have h0 := h 0 (by omega)
    have h1 := h 1 hK
    have := bform_coeffMatrix_shiftOp θ (Fs 0) him α (Pi.single m 1) u
    rw [← hFs, h1.1, h0.1, hs, bform_piSingle_piSingle] at this
    have hd := hdiag 0 α hα m
    simp only [CharP.cast_eq_zero, zero_mul, ne_eq, him, not_false_eq_true, Pi.single_eq_of_ne,
      mul_zero, add_zero, zero_add, zero_eq_mul, mul_eq_zero] at this
    rcases this with h | h | h
    · exact absurd h hθ.ne'
    · exact h
    · exact absurd h hd.ne'
  | succ s ih =>
    intro α K hs hα hK h
    have hαi : α i ≠ 0 := by omega
    have hA' := hA α hα hαi
    refine ih (α - single i 1 + single m 1) (K - 1) (by rw [shift_apply_single him]; omega) hA'
      (by omega) fun k hk => ?_
    have hk0 := h k (by omega)
    have hk1 := h (k + 1) (by omega)
    have e1 := bform_coeffMatrix_shiftOp θ (Fs k) him α u u
    rw [← hFs, hk1.2, hk0.2, bform_comm (coeffMatrix_isSymm α (Fs k)) u, hk0.1, hs] at e1
    have huu : bform (coeffMatrix (α - single i 1 + single m 1) (Fs k)) u u = 0 := by
      push_cast at e1
      have : θ * ((s + 1 : ℝ) *
          bform (coeffMatrix (α - single i 1 + single m 1) (Fs k)) u u) = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hθ.ne'
      · rcases mul_eq_zero.1 h with h | h
        · linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
        · exact h
    have hrow : bform (coeffMatrix (α - single i 1 + single m 1) (Fs k)) (Pi.single i 1) u = 0 := by
      rw [bform_piSingle_left, ← hk0.1, bform_piSingle_left]
      exact Finset.sum_congr rfl fun j _ => by rw [coeffMatrix_row hαi]
    exact ⟨bform_eq_zero_of_atMostOnePos (coeffMatrix_isSymm _ _) (hamop k _ hA')
      (by rw [bform_piSingle_piSingle]; exact hdiag k _ hA' i) hrow huu _, huu⟩

/-- Claim (II) in the proof of Brändén–Huh, Lemma 2.12. -/
theorem negLine_iterate (hθ : 0 < θ) (him : i ≠ m)
    (hFs : ∀ k, Fs (k + 1) = shiftOp θ i m (Fs k))
    (hA : ∀ α ∈ A, α i ≠ 0 → α - single i 1 + single m 1 ∈ A)
    (hamop : ∀ k, ∀ α ∈ A, AtMostOnePos (coeffMatrix α (Fs k)))
    (hdiag : ∀ k, ∀ α ∈ A, ∀ j, 0 < coeffMatrix α (Fs k) j j) {α : σ →₀ ℕ} (hα : α ∈ A) {K : ℕ}
    (hK : α i + 2 ≤ K) {v : σ → ℝ} (hv : v i ≠ 0) :
    NegLine (coeffMatrix α (Fs K)) (Pi.single m 1) v := by
  by_contra hneg
  have hI : ∀ k, NegLine (coeffMatrix α (Fs k)) (Pi.single m 1) v →
      NegLine (coeffMatrix α (Fs (k + 1))) (Pi.single m 1) v := fun k h => by
    rw [hFs]
    exact negLine_shift hθ.le _ him (hdiag k α hα m)
      (fun h => ⟨hamop k _ (hA α hα h), hdiag k _ (hA α hα h) i⟩) h
  have hnot : ∀ k ≤ K, ¬ NegLine (coeffMatrix α (Fs k)) (Pi.single m 1) v := by
    intro k hk hk'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hneg (Nat.rec hk' (fun j ih => hI _ ih) j)
  have he0 : 0 < bform (coeffMatrix α (Fs 0)) (Pi.single m 1) (Pi.single m 1) := by
    rw [bform_piSingle_piSingle]; exact hdiag 0 α hα m
  set c := bform (coeffMatrix α (Fs 0)) (Pi.single m 1) v /
    bform (coeffMatrix α (Fs 0)) (Pi.single m 1) (Pi.single m 1)
  set u := minPt (coeffMatrix α (Fs 0)) (Pi.single m 1) v with hu
  have hz : ∀ k ≤ K, bform (coeffMatrix α (Fs k)) (Pi.single m 1) u = 0 ∧
      bform (coeffMatrix α (Fs k)) u u = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨bform_minPt v he0.ne', le_antisymm (nonpos_of_atMostOnePos (hamop 0 α hα) he0
        (bform_minPt v he0.ne')) ?_⟩
      have := hnot 0 (Nat.zero_le _)
      rw [negLine_iff (coeffMatrix_isSymm _ _) v he0] at this
      exact not_lt.1 this
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hnk := hnot (k + 1) hk
      simp only [NegLine, not_exists, not_lt] at hnk
      have huu : bform (coeffMatrix α (Fs (k + 1))) u u = 0 := by
        refine le_antisymm ?_ (hnk c)
        rw [hFs, bform_coeffMatrix_shiftOp θ _ him,
          bform_comm (coeffMatrix_isSymm α (Fs k)) u (Pi.single m 1), h1, h2]
        have := alpha_term_nonpos (Fs k)
          (fun h => ⟨hamop k _ (hA α hα h), hdiag k _ (hA α hα h) i⟩) h1
        nlinarith
      refine ⟨?_, huu⟩
      have := eq_zero_of_forall_mul_add_sq_nonneg
        (b := 2 * bform (coeffMatrix α (Fs (k + 1))) (Pi.single m 1) u)
        (c := bform (coeffMatrix α (Fs (k + 1))) (Pi.single m 1) (Pi.single m 1)) fun t => by
          have h3 := hnk (c + t)
          have hrw : (c + t) • (Pi.single m 1 : σ → ℝ) - v = u + t • Pi.single m 1 := by
            rw [hu, minPt, add_smul]; abel
          rw [hrw, bform_add_smul_self (coeffMatrix_isSymm _ _), huu] at h3
          linarith
      linarith
  have hui := iterate_kernel hθ him hFs hA hamop hdiag u (α i) α K rfl hα (by omega) hz
  have : u i = - v i := by simp [u, minPt, him]
  exact hv (by linarith)

end Iterate

theorem weight_one_eq_degree {σ : Type*} (α : σ →₀ ℕ) : weight 1 α = degree α := by
  rw [degree_eq_weight_one]; rfl

variable {n d : ℕ}

theorem weight_sub_single_add {α : Fin n →₀ ℕ} {i : Fin n} {t : ℕ} (h : t ≤ α i) :
    weight 1 (α - single i t) + t = weight 1 α := by
  conv_rhs => rw [← tsub_add_cancel_of_le (single_le_iff.2 h : single i t ≤ α)]
  simp [weight_one_eq_degree]

theorem weight_shift {α : Fin n →₀ ℕ} {i m : Fin n} {t : ℕ} (h : t ≤ α i) :
    (weight 1 (α - single i t + single m t) : ℕ) = weight 1 α := by
  have := weight_sub_single_add (i := i) h
  simp only [weight_one_eq_degree] at *
  rw [map_add, degree_single]; omega

theorem le_weight (α : Fin n →₀ ℕ) (j : Fin n) : α j ≤ weight 1 α := by
  rw [weight_one_eq_degree]; exact le_degree j α

theorem atMostOnePos_coeffMatrix_of_mem_L : ∀ (k : ℕ) (f : H n (k + 2)), f ∈ L n (k + 2) →
    ∀ α : Fin n →₀ ℕ, weight 1 α = k → AtMostOnePos (coeffMatrix α f.1)
  | 0, f, hf, α, hα => by
    rw [weight_one_eq_degree, degree_eq_zero_iff] at hα
    subst hα
    rw [← hessian_eq_coeffMatrix]; exact ((mem_L_two_iff f).1 hf).2
  | k + 1, f, hf, α, hα => by
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra h; simp only [ne_eq, not_exists, not_not] at h
      have : α = 0 := Finsupp.ext h
      subst this; simp at hα
    have h1 : 1 ≤ α i := Nat.one_le_iff_ne_zero.2 hi
    have h := atMostOnePos_coeffMatrix_of_mem_L k ⟨pderiv i f.1, f.2.pderiv⟩ (hf.2 i)
      (α - single i 1)
      (by have := weight_sub_single_add h1; omega)
    rwa [coeffMatrix_pderiv, tsub_add_cancel_of_le (single_le_iff.2 h1)] at h

theorem pderiv_mem_P {k : ℕ} (f : H n (k + 1)) (hf : f ∈ P n (k + 1)) (i : Fin n) :
    (⟨pderiv i f.1, f.2.pderiv⟩ : H n k) ∈ P n k := fun β hβ => by
  change 0 < (pderiv i f.1).coeff β
  rw [coeff_pderiv]
  exact mul_pos (hf _ (by simp [weight_one_eq_degree] at hβ ⊢; omega)) (by positivity)

theorem mem_strict_of_coeffMatrix (u : Fin n → ℝ) : ∀ (k : ℕ) (f : H n (k + 2)), f ∈ P n (k + 2) →
    (∀ α : Fin n →₀ ℕ, weight 1 α = k → StrictLorAt (coeffMatrix α f.1) u) → f ∈ Ŀ n (k + 2)
  | 0, f, hP, h =>
    (mem_strict_two_iff f).2 ⟨hP, u, by rw [hessian_eq_coeffMatrix]; exact h 0 (by simp)⟩
  | k + 1, f, hP, h =>
    ⟨hP, fun i => mem_strict_of_coeffMatrix u k _ (pderiv_mem_P f hP i) fun α hα => by
      rw [coeffMatrix_pderiv]; exact h _ (by simp [weight_one_eq_degree] at hα ⊢; omega)⟩

theorem coeff_nonneg_of_mem_L {d : ℕ} {f : H n d} (hf : f ∈ L n d) (m : Fin n →₀ ℕ) :
    0 ≤ f.1.coeff m := by
  rcases d with _ | _ | _ | d
  exacts [hf.2 m, hf.2 m, hf.2 m, hf.1.2 m]

theorem iterate_shiftOpH_val {d : ℕ} (θ : ℝ) (i j : Fin n) (k : ℕ) (f : H n d) :
    ((shiftOpH θ i j)^[k] f).1 = (shiftOp θ i j)^[k] f.1 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

section Positivity

variable {σ : Type*} [Fintype σ] {θ : ℝ} {F : MvPolynomial σ ℝ}

theorem scoeff_le_scoeff_shiftOp (hθ : 0 ≤ θ) (hF : ∀ β, 0 ≤ scoeff F β) (i j : σ) (β : σ →₀ ℕ) :
    scoeff F β ≤ scoeff (shiftOp θ i j F) β := by
  rw [scoeff_shiftOp]
  have := mul_nonneg (mul_nonneg hθ (Nat.cast_nonneg (β i))) (hF (β - single i 1 + single j 1))
  linarith

theorem scoeff_iterate_nonneg (hθ : 0 ≤ θ) (hF : ∀ β, 0 ≤ scoeff F β) (i j : σ) (k : ℕ)
    (β : σ →₀ ℕ) :
    0 ≤ scoeff ((shiftOp θ i j)^[k] F) β := by
  induction k generalizing β with
  | zero => exact hF β
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih β).trans (scoeff_le_scoeff_shiftOp hθ ih i j β)

theorem scoeff_le_scoeff_iterate (hθ : 0 ≤ θ) (hF : ∀ β, 0 ≤ scoeff F β) (i j : σ) (k : ℕ)
    (β : σ →₀ ℕ) :
    scoeff F β ≤ scoeff ((shiftOp θ i j)^[k] F) β := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (scoeff_le_scoeff_shiftOp hθ (scoeff_iterate_nonneg hθ hF i j k) i j β)

/-- One unit moves from `j` to `i` under `1 + θ wᵢ ∂ⱼ`. -/
theorem scoeff_shiftOp_move_pos (hθ : 0 < θ) (hF : ∀ β, 0 ≤ scoeff F β) {i j : σ} (hij : i ≠ j)
    {γ : σ →₀ ℕ} (hγ : γ j ≠ 0) (hpos : 0 < scoeff F γ) :
    0 < scoeff (shiftOp θ i j F) (γ - single j 1 + single i 1) := by
  classical
  rw [scoeff_shiftOp]
  have e : γ - single j 1 + single i 1 - single i 1 + single j 1 = γ := by
    ext l; simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> subst_vars <;> omega
  have hi : (1 : ℝ) ≤ ((γ - single j 1 + single i 1 : σ →₀ ℕ) i : ℕ) := by
    simp [hij]
  rw [e]
  have := hF (γ - single j 1 + single i 1)
  have := mul_pos (mul_pos hθ (lt_of_lt_of_le one_pos hi)) hpos
  linarith

theorem scoeff_iterate_move_pos (hθ : 0 < θ) (hF : ∀ β, 0 ≤ scoeff F β) {i j : σ} (hij : i ≠ j) :
    ∀ (k t : ℕ) (γ : σ →₀ ℕ), t ≤ k → t ≤ γ j → 0 < scoeff F γ →
      0 < scoeff ((shiftOp θ i j)^[k] F) (γ - single j t + single i t) := by
  classical
  intro k
  induction k with
  | zero => intro t γ ht _ hpos; obtain rfl : t = 0 := by omega
            simpa using hpos
  | succ k ih =>
    intro t γ ht htγ hpos
    rw [Function.iterate_succ_apply']
    rcases t with _ | t
    · exact lt_of_lt_of_le (by simpa using ih 0 γ (Nat.zero_le _) (Nat.zero_le _) hpos)
        (scoeff_le_scoeff_shiftOp hθ.le (scoeff_iterate_nonneg hθ.le hF i j k) i j _)
    · have h1 := ih t γ (by omega) (by omega) hpos
      have hne : (γ - single j t + single i t) j ≠ 0 := by
        simp [Ne.symm hij]; omega
      have := scoeff_shiftOp_move_pos hθ (scoeff_iterate_nonneg hθ.le hF i j k) hij hne h1
      convert this using 2
      ext l; simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega

end Positivity

/-- The indices other than `m`. -/
def others (m : Fin n) : List (Fin n) := (List.finRange n).filter (· ≠ m)

theorem mem_others {m i : Fin n} : i ∈ others m ↔ i ≠ m := by simp [others]

/-- `∏_{j ∈ ls} (1 + θ w_m ∂_j)^d`: concentrates the monomials of `g` on `w_m`. -/
noncomputable def concOp (θ : ℝ) (m : Fin n) (ls : List (Fin n)) (g : H n d) : H n d :=
  ls.foldr (fun j h => (shiftOpH θ m j)^[d] h) g

/-- `∏_{i ∈ ls} (1 + θ w_i ∂_m)^d`: the operator `T_n(θ, -)` of Brändén and Huh. -/
noncomputable def nuijOp (θ : ℝ) (m : Fin n) (ls : List (Fin n)) (g : H n d) : H n d :=
  ls.foldr (fun i h => (shiftOpH θ i m)^[d] h) g

theorem concOp_cons (θ : ℝ) (m j : Fin n) (ls : List (Fin n)) (g : H n d) :
    (concOp θ m (j :: ls) g).1 = (shiftOp θ m j)^[d] (concOp θ m ls g).1 := by
  rw [concOp, List.foldr_cons, iterate_shiftOpH_val]; rfl

theorem nuijOp_cons (θ : ℝ) (m i : Fin n) (ls : List (Fin n)) (g : H n d) :
    (nuijOp θ m (i :: ls) g).1 = (shiftOp θ i m)^[d] (nuijOp θ m ls g).1 := by
  rw [nuijOp, List.foldr_cons, iterate_shiftOpH_val]; rfl

theorem eq_single_of_eq_zero {γ : Fin n →₀ ℕ} {m : Fin n} (hw : weight 1 γ = d)
    (hz : ∀ j, j ≠ m → γ j = 0) : γ = single m d := by
  have : γ = single m (γ m) := by
    ext l
    by_cases h : l = m
    · subst h; simp
    · simp [Ne.symm h, hz l h]
  rw [this] at hw ⊢
  simp only [weight_one_eq_degree, degree_single] at hw
  rw [hw]

theorem concOp_pos {θ : ℝ} (hθ : 0 < θ) (m : Fin n) {g : H n d} (hg0 : ∀ β, 0 ≤ scoeff g.1 β)
    {α : Fin n →₀ ℕ} (hα : weight 1 α = d) (hpos : 0 < scoeff g.1 α) :
    ∀ ls : List (Fin n), m ∉ ls → (∀ β, 0 ≤ scoeff (concOp θ m ls g).1 β) ∧
      ∃ γ, weight 1 γ = d ∧ 0 < scoeff (concOp θ m ls g).1 γ ∧ ∀ j ∈ ls, γ j = 0 := by
  intro ls
  induction ls with
  | nil => exact fun _ => ⟨hg0, α, hα, hpos, by simp⟩
  | cons j ls ih =>
    intro hm
    have hmj : m ≠ j := fun h => hm (h ▸ List.mem_cons_self)
    obtain ⟨h0, γ, hγw, hγp, hγz⟩ := ih (fun h => hm (List.mem_cons_of_mem _ h))
    rw [concOp_cons]
    refine ⟨scoeff_iterate_nonneg hθ.le h0 m j d, γ - single j (γ j) + single m (γ j),
      by rw [weight_shift le_rfl, hγw], scoeff_iterate_move_pos hθ h0 hmj d (γ j) γ
        (hγw ▸ le_weight γ j) le_rfl hγp, fun l hl => ?_⟩
    have hlm : l ≠ m := fun h => hm (h ▸ hl)
    rcases List.mem_cons.1 hl with rfl | hl
    · simp [hmj]
    · simp [Finsupp.single_apply, Ne.symm hlm, hγz l hl]

theorem nuijOp_pos {θ : ℝ} (hθ : 0 < θ) (m : Fin n) {G : H n d} (hG0 : ∀ β, 0 ≤ scoeff G.1 β)
    (hGp : 0 < scoeff G.1 (single m d)) :
    ∀ ls : List (Fin n), m ∉ ls → (∀ β, 0 ≤ scoeff (nuijOp θ m ls G).1 β) ∧
      ∀ β : Fin n →₀ ℕ, weight 1 β = d → (∀ l, l ∉ ls → l ≠ m → β l = 0) →
        0 < scoeff (nuijOp θ m ls G).1 β := by
  intro ls
  induction ls with
  | nil =>
    refine fun _ => ⟨hG0, fun β hβ hz => ?_⟩
    rw [eq_single_of_eq_zero hβ fun l hl => hz l List.not_mem_nil hl]
    exact hGp
  | cons i ls ih =>
    intro hm
    have him : i ≠ m := fun h => hm (h ▸ List.mem_cons_self)
    obtain ⟨h0, hp⟩ := ih (fun h => hm (List.mem_cons_of_mem _ h))
    rw [nuijOp_cons]
    refine ⟨scoeff_iterate_nonneg hθ.le h0 i m d, fun β hβ hz => ?_⟩
    have hβ' := hp (β - single i (β i) + single m (β i)) (by rw [weight_shift le_rfl, hβ])
      (fun l hl hlm => by
        by_cases hli : l = i
        · subst hli; simp [him]
        · have := hz l (by simp [hli, hl]) hlm
          simp [Ne.symm hli, Ne.symm hlm, this])
    have := scoeff_iterate_move_pos hθ h0 him d (β i) _ (hβ ▸ le_weight β i)
      (by simp [him]) hβ'
    convert this using 2
    ext l; simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> subst_vars <;> omega

section Shift

variable (hshift : ∀ (f : H n d), f ∈ L n d → ∀ θ : ℝ, 0 ≤ θ → ∀ i j : Fin n,
  shiftOpH θ i j f ∈ L n d)
include hshift

theorem iterate_mem_L {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin n) (k : ℕ) {f : H n d}
    (hf : f ∈ L n d) : (shiftOpH θ i j)^[k] f ∈ L n d := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact hshift _ ih θ hθ i j

theorem concOp_mem_L {θ : ℝ} (hθ : 0 ≤ θ) (m : Fin n) (ls : List (Fin n)) {f : H n d}
    (hf : f ∈ L n d) : concOp θ m ls f ∈ L n d := by
  induction ls with
  | nil => exact hf
  | cons j ls ih => exact iterate_mem_L hshift hθ m j d ih

theorem nuijOp_mem_L {θ : ℝ} (hθ : 0 ≤ θ) (m : Fin n) (ls : List (Fin n)) {f : H n d}
    (hf : f ∈ L n d) : nuijOp θ m ls f ∈ L n d := by
  induction ls with
  | nil => exact hf
  | cons j ls ih => exact iterate_mem_L hshift hθ j m d ih

end Shift

theorem mem_P_iff_scoeff (f : H n d) : f ∈ P n d ↔ ∀ β, weight 1 β = d → 0 < scoeff f.1 β := by
  simp only [Set.mem_ofPred_eq, scoeff_pos_iff]

theorem scoeff_nonneg_of_mem_L {f : H n d} (hf : f ∈ L n d) (β : Fin n →₀ ℕ) : 0 ≤ scoeff f.1 β :=
  (scoeff_nonneg_iff _ _).2 (coeff_nonneg_of_mem_L hf β)

theorem iterate_mem_P {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin n) (k : ℕ) {f : H n d}
    (hf0 : ∀ β, 0 ≤ scoeff f.1 β) (hf : f ∈ P n d) : (shiftOpH θ i j)^[k] f ∈ P n d := by
  rw [mem_P_iff_scoeff] at hf ⊢
  intro β hβ
  rw [iterate_shiftOpH_val]
  exact lt_of_lt_of_le (hf β hβ) (scoeff_le_scoeff_iterate hθ hf0 i j k β)

theorem nuijOp_mem_P {θ : ℝ} (hθ : 0 ≤ θ) (m : Fin n) (ls : List (Fin n)) {f : H n d}
    (hf : f ∈ L n d) (hshift : ∀ (f : H n d), f ∈ L n d → ∀ θ : ℝ, 0 ≤ θ → ∀ i j : Fin n,
      shiftOpH θ i j f ∈ L n d) (hP : f ∈ P n d) : nuijOp θ m ls f ∈ P n d := by
  induction ls with
  | nil => exact hP
  | cons j ls ih =>
    exact iterate_mem_P hθ j m d (scoeff_nonneg_of_mem_L (nuijOp_mem_L hshift hθ m ls hf)) ih

section Nuij

variable {k : ℕ} (hshift : ∀ (f : H n (k + 2)), f ∈ L n (k + 2) → ∀ θ : ℝ, 0 ≤ θ →
  ∀ i j : Fin n, shiftOpH θ i j f ∈ L n (k + 2))
include hshift

theorem nuijOp_negLine {θ : ℝ} (hθ : 0 < θ) (m : Fin n) :
    ∀ ls : List (Fin n), (∀ i ∈ ls, i ≠ m) → ∀ g : H n (k + 2), g ∈ L n (k + 2) →
      g ∈ P n (k + 2) → ∀ α : Fin n →₀ ℕ, weight 1 α = k → ∀ v : Fin n → ℝ,
        (∃ i ∈ ls, v i ≠ 0) → NegLine (coeffMatrix α (nuijOp θ m ls g).1) (Pi.single m 1) v := by
  intro ls
  induction ls with
  | nil => intro _ _ _ _ _ _ _ h; simp at h
  | cons i ls ih =>
    intro hls g hgL hgP α hα v hv
    have him : i ≠ m := hls i List.mem_cons_self
    set F := nuijOp θ m ls g
    have hFL : F ∈ L n (k + 2) := nuijOp_mem_L hshift hθ.le m ls hgL
    have hFP : F ∈ P n (k + 2) := nuijOp_mem_P hθ.le m ls hgL hshift hgP
    set Fs : ℕ → MvPolynomial (Fin n) ℝ := fun k' => ((shiftOpH θ i m)^[k'] F).1
    have hFs : ∀ k', Fs (k' + 1) = shiftOp θ i m (Fs k') := fun k' => by
      simp only [Fs, Function.iterate_succ_apply']; rfl
    have hA : ∀ β ∈ {β : Fin n →₀ ℕ | weight 1 β = k}, β i ≠ 0 →
        β - single i 1 + single m 1 ∈ {β : Fin n →₀ ℕ | weight 1 β = k} := fun β hβ hβi => by
      simp only [Set.mem_ofPred_eq] at hβ ⊢
      rw [weight_shift (Nat.one_le_iff_ne_zero.2 hβi), hβ]
    have hamop : ∀ k', ∀ β ∈ {β : Fin n →₀ ℕ | weight 1 β = k},
        AtMostOnePos (coeffMatrix β (Fs k')) := fun k' β hβ =>
      atMostOnePos_coeffMatrix_of_mem_L k _ (iterate_mem_L hshift hθ.le i m k' hFL) β hβ
    have hdiag : ∀ k', ∀ β ∈ {β : Fin n →₀ ℕ | weight 1 β = k}, ∀ j,
        0 < coeffMatrix β (Fs k') j j :=
      fun k' β hβ j => (mem_P_iff_scoeff _).1
        (iterate_mem_P hθ.le i m k' (scoeff_nonneg_of_mem_L hFL) hFP) _ (by
          simp only [Set.mem_ofPred_eq] at hβ
          simp [weight_one_eq_degree] at hβ ⊢; omega)
    have hval : (nuijOp θ m (i :: ls) g).1 = Fs (k + 2) := by
      rw [nuijOp_cons, ← iterate_shiftOpH_val]
    rw [hval]
    by_cases hvi : v i ≠ 0
    · exact negLine_iterate hθ him hFs hA hamop hdiag hα
        (by have := le_weight α i; omega) hvi
    · obtain ⟨j, hj, hvj⟩ := hv
      have hj' : j ∈ ls := by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd hvj hvi
        · exact hj
      have h0 : NegLine (coeffMatrix α (Fs 0)) (Pi.single m 1) v :=
        ih (fun l hl => hls l (List.mem_cons_of_mem _ hl)) g hgL hgP α hα v ⟨j, hj', hvj⟩
      have : ∀ k', NegLine (coeffMatrix α (Fs k')) (Pi.single m 1) v := by
        intro k'
        induction k' with
        | zero => exact h0
        | succ k' ihk =>
          rw [hFs]
          exact negLine_shift hθ.le _ him (hdiag k' α hα m)
            (fun h => ⟨hamop k' _ (hA α hα h), hdiag k' _ (hA α hα h) i⟩) ihk
      exact this _

/-- **Brändén–Huh, Lemma 2.12** (Nuij homotopy). -/
theorem nuijOp_mem_strict {θ : ℝ} (hθ : 0 < θ) (m : Fin n) {g : H n (k + 2)}
    (hgL : g ∈ L n (k + 2)) (hgP : g ∈ P n (k + 2)) :
    nuijOp θ m (others m) g ∈ Ŀ n (k + 2) := by
  have hP := nuijOp_mem_P hθ.le m (others m) hgL hshift hgP
  refine mem_strict_of_coeffMatrix (Pi.single m 1) k _ hP fun α hα => ?_
  set Q := coeffMatrix α (nuijOp θ m (others m) g).1
  have hQ : Q.IsSymm := coeffMatrix_isSymm _ _
  have he : 0 < bform Q (Pi.single m 1) (Pi.single m 1) := by
    rw [bform_piSingle_piSingle]
    exact (mem_P_iff_scoeff _).1 hP _ (by simp [weight_one_eq_degree] at hα ⊢; omega)
  refine ⟨he, fun v hv0 hev => ?_⟩
  by_cases hall : ∀ i, i ≠ m → v i = 0
  · have hv : v = v m • Pi.single m 1 := by
      funext l
      by_cases hl : l = m
      · subst hl; simp
      · simp [hall l hl, hl]
    rw [hv, bform_smul_right] at hev
    have : v m = 0 := (mul_eq_zero.1 hev).resolve_right he.ne'
    exact absurd (by rw [hv, this, zero_smul]) hv0
  · simp only [not_forall] at hall
    obtain ⟨i, him, hvi⟩ := hall
    have hneg := nuijOp_negLine hshift hθ m (others m) (fun i hi => mem_others.1 hi) g hgL hgP
      α hα v ⟨i, mem_others.2 him, hvi⟩
    rw [negLine_iff hQ v he] at hneg
    have hmin : minPt Q (Pi.single m 1) v = (-1 : ℝ) • v := by
      simp [minPt, hev]
    rw [hmin, bform_smul_left, bform_smul_right] at hneg
    linarith

end Nuij

section Cont

theorem shiftOpH_eq (θ : ℝ) (i j : Fin n) (g : H n d) :
    shiftOpH θ i j g = g + θ • (shiftOpH 1 i j g - g) := by
  apply Subtype.ext
  change shiftOp θ i j g.1 = g.1 + θ • (shiftOp 1 i j g.1 - g.1)
  simp [shiftOp]

theorem continuous_shiftOpH (i j : Fin n) :
    Continuous fun p : ℝ × H n d => shiftOpH p.1 i j p.2 := by
  have : IsModuleTopology ℝ (H n d) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℝ (H n d)
  have := IsModuleTopology.isTopologicalAddGroup ℝ (H n d)
  have e : (fun p : ℝ × H n d => shiftOpH p.1 i j p.2) =
      fun p => p.2 + p.1 • (shiftOpH 1 i j p.2 - p.2) := funext fun p => shiftOpH_eq _ _ _ _
  rw [e]
  exact continuous_snd.add (continuous_fst.smul
    (((IsModuleTopology.continuous_of_linearMap (shiftOpH 1 i j)).comp continuous_snd).sub
      continuous_snd))

theorem continuous_iterate_param {E : Type*} [TopologicalSpace E] {Φ : ℝ → E → E}
    (hΦ : Continuous fun p : ℝ × E => Φ p.1 p.2) (k : ℕ) :
    Continuous fun p : ℝ × E => (Φ p.1)^[k] p.2 := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact hΦ.comp (continuous_fst.prodMk ih)

theorem continuous_foldr_param {ι E : Type*} [TopologicalSpace E] {Φ : ι → ℝ → E → E}
    (hΦ : ∀ i, Continuous fun p : ℝ × E => Φ i p.1 p.2) (ls : List ι) :
    Continuous fun p : ℝ × E => ls.foldr (fun i h => Φ i p.1 h) p.2 := by
  induction ls with
  | nil => exact continuous_snd
  | cons i ls ih => exact (hΦ i).comp (continuous_fst.prodMk ih)

end Cont

/-- The approximation `T(θ, T(θ, C(θ, g)))` of `g`, which tends to `g` as `θ → 0`. -/
noncomputable def approxOp (θ : ℝ) (m : Fin n) (g : H n d) : H n d :=
  nuijOp θ m (others m) (nuijOp θ m (others m) (concOp θ m (others m) g))

theorem continuous_approxOp (m : Fin n) :
    Continuous fun p : ℝ × H n d => approxOp p.1 m p.2 := by
  have hC : Continuous fun p : ℝ × H n d => concOp p.1 m (others m) p.2 :=
    continuous_foldr_param (Φ := fun j θ h => (shiftOpH θ m j)^[d] h)
      (fun j => continuous_iterate_param (Φ := fun θ h => shiftOpH θ m j h)
        (continuous_shiftOpH m j) d) _
  have hT : Continuous fun p : ℝ × H n d => nuijOp p.1 m (others m) p.2 :=
    continuous_foldr_param (Φ := fun i θ h => (shiftOpH θ i m)^[d] h)
      (fun i => continuous_iterate_param (Φ := fun θ h => shiftOpH θ i m h)
        (continuous_shiftOpH i m) d) _
  exact hT.comp (continuous_fst.prodMk (hT.comp (continuous_fst.prodMk hC)))

theorem iterate_shiftOpH_zero (i j : Fin n) (k : ℕ) (g : H n d) :
    (shiftOpH 0 i j)^[k] g = g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Subtype.ext (by simp [shiftOp])

theorem iterate_shiftOpH_map_zero (θ : ℝ) (i j : Fin n) (k : ℕ) :
    (shiftOpH θ i j)^[k] (0 : H n d) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem approxOp_zero_left (m : Fin n) (g : H n d) : approxOp 0 m g = g := by
  have h1 : ∀ ls : List (Fin n), ∀ g : H n d, concOp 0 m ls g = g := fun ls g => by
    induction ls with
    | nil => rfl
    | cons j ls ih => exact (iterate_shiftOpH_zero m j d _).trans ih
  have h2 : ∀ ls : List (Fin n), ∀ g : H n d, nuijOp 0 m ls g = g := fun ls g => by
    induction ls with
    | nil => rfl
    | cons j ls ih => exact (iterate_shiftOpH_zero j m d _).trans ih
  simp [approxOp, h1, h2]

theorem approxOp_zero_right (θ : ℝ) (m : Fin n) : approxOp θ m (0 : H n d) = 0 := by
  have h1 : ∀ ls : List (Fin n), concOp θ m ls (0 : H n d) = 0 := fun ls => by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      change (shiftOpH θ m j)^[d] (concOp θ m ls 0) = 0
      rw [ih, iterate_shiftOpH_map_zero]
  have h2 : ∀ ls : List (Fin n), nuijOp θ m ls (0 : H n d) = 0 := fun ls => by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      change (shiftOpH θ j m)^[d] (nuijOp θ m ls 0) = 0
      rw [ih, iterate_shiftOpH_map_zero]
  simp [approxOp, h1, h2]

/-- For `g ≠ 0` with nonnegative coefficients and `θ > 0`, `T(θ, C(θ, g))` has positive
coefficients. -/
theorem inner_pos {θ : ℝ} (hθ : 0 < θ) (m : Fin n) {g : H n d}
    (hg0 : ∀ β, 0 ≤ g.1.coeff β) (hg : g ≠ 0) :
    (∀ β, 0 ≤ scoeff (nuijOp θ m (others m) (concOp θ m (others m) g)).1 β) ∧
      nuijOp θ m (others m) (concOp θ m (others m) g) ∈ P n d := by
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 (fun h => hg (Subtype.ext h))
  have hαw : weight 1 α = d := g.2 hα
  have hg0' : ∀ β, 0 ≤ scoeff g.1 β := fun β => (scoeff_nonneg_iff _ _).2 (hg0 β)
  have hpos : 0 < scoeff g.1 α := (scoeff_pos_iff _ _).2 (lt_of_le_of_ne (hg0 α) (Ne.symm hα))
  have hm : m ∉ others m := fun h => mem_others.1 h rfl
  obtain ⟨h0, γ, hγw, hγp, hγz⟩ := concOp_pos hθ m hg0' hαw hpos (others m) hm
  rw [eq_single_of_eq_zero hγw fun j hj => hγz j (mem_others.2 hj)] at hγp
  obtain ⟨h0', hp⟩ := nuijOp_pos hθ m h0 hγp (others m) hm
  exact ⟨h0', (mem_P_iff_scoeff _).2 fun β hβ => hp β hβ fun l hl hlm =>
    absurd (mem_others.2 hlm) hl⟩

theorem approxOp_mem_P {θ : ℝ} (hθ : 0 < θ) (m : Fin n) {g : H n d}
    (hg0 : ∀ β, 0 ≤ g.1.coeff β) (hg : g ≠ 0) : approxOp θ m g ∈ P n d := by
  obtain ⟨h0, hP⟩ := inner_pos hθ m hg0 hg
  have hm : m ∉ others m := fun h => mem_others.1 h rfl
  obtain ⟨_, hp⟩ := nuijOp_pos hθ m h0
    ((mem_P_iff_scoeff _).1 hP _ (by simp [weight_one_eq_degree]))
    (others m) hm
  exact (mem_P_iff_scoeff _).2 fun β hβ => hp β hβ fun l hl hlm => absurd (mem_others.2 hlm) hl

theorem approxOp_mem_strict {k : ℕ}
    (hshift : ∀ (f : H n (k + 2)), f ∈ L n (k + 2) → ∀ θ : ℝ, 0 ≤ θ → ∀ i j : Fin n,
      shiftOpH θ i j f ∈ L n (k + 2))
    {θ : ℝ} (hθ : 0 < θ) (m : Fin n) {g : H n (k + 2)} (hgL : g ∈ L n (k + 2)) (hg : g ≠ 0) :
    approxOp θ m g ∈ Ŀ n (k + 2) :=
  nuijOp_mem_strict hshift hθ m
    (nuijOp_mem_L hshift hθ.le m _ (concOp_mem_L hshift hθ.le m _ hgL))
    (inner_pos hθ m (coeff_nonneg_of_mem_L hgL) hg).2

theorem mem_closure_of_continuous {X : Type*} [TopologicalSpace X] {S : Set X} {φ : ℝ → X}
    (hφ : Continuous φ) (hS : ∀ θ : ℝ, 0 < θ → φ θ ∈ S) : φ 0 ∈ closure S :=
  mem_closure_of_tendsto ((hφ.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun θ (hθ : 0 < θ) => hS θ hθ)

/-- The monomial `w_m ^ d` as an element of `H n d`. -/
noncomputable def xpow (m : Fin n) (d : ℕ) : H n d :=
  ⟨X m ^ d, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X_pow m d)⟩

theorem coeff_smul_xpow (c : ℝ) (m : Fin n) (β : Fin n →₀ ℕ) :
    (c • xpow m d).1.coeff β = if single m d = β then c else 0 := by
  change (c • X m ^ d : MvPolynomial (Fin n) ℝ).coeff β = _
  simp [coeff_X_pow]

theorem pderiv_smul_xpow (c : ℝ) (m i : Fin n) (k : ℕ) :
    pderiv i (c • xpow m (k + 1)).1 =
      (c * ((k + 1 : ℝ) * if i = m then 1 else 0)) • (xpow m k).1 := by
  change pderiv i (c • X m ^ (k + 1) : MvPolynomial (Fin n) ℝ) = _ • X m ^ k
  rw [Derivation.map_smul, Derivation.leibniz_pow, pderiv_X]
  by_cases h : i = m
  · subst h
    rw [mul_smul, mul_smul]
    simp [nsmul_eq_mul, smul_eq_C_mul]
  · simp [Ne.symm h, h]

theorem smul_xpow_mem_L (m : Fin n) : ∀ (k : ℕ) (c : ℝ), 0 ≤ c →
    c • xpow m (k + 2) ∈ L n (k + 2)
  | 0, c, hc => by
    refine (mem_L_two_iff _).2 ⟨fun β => by rw [coeff_smul_xpow]; split_ifs <;> simp [hc],
      atMostOnePos_of_nonpos_on_ker (hessian_isSymm _) (Pi.single m 1) fun v hv => ?_⟩
    rw [bform_hessian_self]
    change 2 * eval v (c • X m ^ 2 : MvPolynomial (Fin n) ℝ) ≤ 0
    have : v m = 0 := by simpa using hv
    simp [this]
  | k + 1, c, hc => by
    refine ⟨⟨fun α hα β hβ i hi => ?_, fun β => by rw [coeff_smul_xpow]; split_ifs <;> simp [hc]⟩,
      fun i => ?_⟩
    · have h1 : single m (k + 3) = α := by
        by_contra h
        exact MvPolynomial.mem_support_iff.1 (Finset.mem_coe.1 hα)
          (by rw [coeff_smul_xpow, ite_eq_right_iff.2 fun h' => absurd h' h])
      have h2 : single m (k + 3) = β := by
        by_contra h
        exact MvPolynomial.mem_support_iff.1 (Finset.mem_coe.1 hβ)
          (by rw [coeff_smul_xpow, ite_eq_right_iff.2 fun h' => absurd h' h])
      subst h1; rw [← h2] at hi; exact absurd hi (lt_irrefl _)
    · convert smul_xpow_mem_L m k (c * ((k + 2 + 1 : ℝ) * if i = m then 1 else 0))
        (by split_ifs <;> positivity) using 1
      refine Iff.of_eq (congrArg (· ∈ L n (k + 2)) (Subtype.ext ?_))
      change pderiv i (c • xpow m (k + 2 + 1)).1 = _
      rw [pderiv_smul_xpow]
      congr 3
      push_cast; ring

theorem continuous_approxOp_comp {Y : Type*} [TopologicalSpace Y] (m : Fin n) {f : Y → ℝ}
    {g : Y → H n d} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => approxOp (f x) m (g x) := by
  have h1 := continuous_approxOp (d := d) m
  have h2 : Continuous fun x => (f x, g x) := hf.prodMk hg
  exact Continuous.comp (g := fun p : ℝ × H n d => approxOp p.1 m p.2) (f := fun x => (f x, g x))
    h1 h2

end NuijHomotopy

open NuijHomotopy in
/-- **Brändén–Huh, Theorem 2.13**, with Proposition 2.7 as the hypothesis `hshift`: the
closure of the strictly Lorentzian polynomials contains the Lorentzian polynomials. -/
theorem mem_closure_strict_of_mem_L {n d : ℕ} (hn : 0 < n)
    (hshift : ∀ (f : H n d), f ∈ L n d → ∀ θ : ℝ, 0 ≤ θ → ∀ i j : Fin n,
      shiftOpH θ i j f ∈ L n d)
    {f : H n d} (hf : f ∈ L n d) : f ∈ closure (Ŀ n d) := by
  obtain ⟨m⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ g : H n d, (∀ β, 0 ≤ g.1.coeff β) → g ≠ 0 → (∀ k, d = k + 2 → g ∈ L n d) →
      ∀ θ : ℝ, 0 < θ → approxOp θ m g ∈ Ŀ n d := by
    intro g hg0 hg hgL θ hθ
    rcases d with _ | _ | k
    · exact approxOp_mem_P hθ m hg0 hg
    · exact approxOp_mem_P hθ m hg0 hg
    · exact approxOp_mem_strict hshift hθ m (hgL k rfl) hg
  have : IsModuleTopology ℝ (H n d) := ⟨rfl⟩
  by_cases hf0 : f = 0
  · subst hf0
    have := mem_closure_of_continuous (φ := fun c : ℝ => approxOp 1 m (c • xpow m d))
      (continuous_approxOp_comp m continuous_const (continuous_id.smul continuous_const))
      fun c hc => key _ (fun β => by rw [coeff_smul_xpow]; split_ifs <;> simp [hc.le])
        (fun h => by
          have := congrArg (fun g : H n d => g.1.coeff (single m d)) h
          simp only [coeff_smul_xpow, ite_true] at this
          exact hc.ne' this)
        (fun k hk => by subst hk; exact smul_xpow_mem_L m k c hc.le) 1 one_pos
    simp only [zero_smul, approxOp_zero_right] at this
    exact this
  · have := mem_closure_of_continuous (φ := fun θ : ℝ => approxOp θ m f)
      (continuous_approxOp_comp m continuous_id continuous_const)
      fun θ hθ => key f (coeff_nonneg_of_mem_L hf) hf0 (fun _ _ => hf) θ hθ
    simp only [approxOp_zero_left] at this
    exact this

end MathlibExt.Combinatorics.Lorentzian

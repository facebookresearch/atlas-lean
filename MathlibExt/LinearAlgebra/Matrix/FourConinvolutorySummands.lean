/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four coninvolutory summands in dimension two

A coninvolutory matrix represents a conjugate-linear involution. Choosing a basis for the
conjugate-linear map associated to a two-by-two matrix reduces the construction of four
summands to elementary diagonal and off-diagonal matrices.
-/

open scoped ComplexConjugate

namespace Matrix.Coninvolutory

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private abbrev V := Fin 2 → ℂ

private abbrev bar : M →+* M := (starRingEnd ℂ).mapMatrix

private abbrev mk (a b c d : ℂ) : M := !![a, b; c, d]

private def ok (X : M) := bar X * X = 1

private def pair (A : M) := ∃ X Y, ok X ∧ ok Y ∧ X + Y = A

private def four (A : M) := ∃ X Y Z W, ok X ∧ ok Y ∧ ok Z ∧ ok W ∧ X + Y + Z + W = A

private lemma pairs {U V : M} (hU : pair U) (hV : pair V) : four (U + V) := by
  obtain ⟨X, Y, hx, hy, rfl⟩ := hU
  obtain ⟨Z, W, hz, hw, rfl⟩ := hV
  exact ⟨X, Y, Z, W, hx, hy, hz, hw, add_assoc ..⟩

private lemma bar_bar (P : M) : bar (bar P) = P := by ext i j; exact Complex.conj_conj _

private lemma transport {A D : M} (P : M) (hP : P.det ≠ 0)
    (h : A * bar P = P * D) (hd : four D) : four A := by
  let f := fun X : M ↦ P * X * bar P⁻¹
  have h₁ := P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP)
  have h₂ := P.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hP)
  have h₃ : bar P * bar P⁻¹ = 1 := by rw [← map_mul, h₂, map_one]
  have hf (X : M) (hx : ok X) : ok (f X) := by
    change bar (P * X * bar P⁻¹) * (P * X * bar P⁻¹) = 1
    rw [map_mul, map_mul, bar_bar]
    calc _ = bar P * ((bar X * (P⁻¹ * P)) * X) * bar P⁻¹ := by simp only [mul_assoc]
         _ = 1 := by rw [h₁, mul_one, hx, mul_one, h₃]
  have he : f D = A := by change (P * D) * bar P⁻¹ = A; rw [← h, mul_assoc, h₃, mul_one]
  obtain ⟨X, Y, Z, W, hx, hy, hz, hw, rfl⟩ := hd
  exact ⟨f X, f Y, f Z, f W, hf _ hx, hf _ hy, hf _ hz, hf _ hw, by
    simpa only [f, mul_add, add_mul] using he⟩

private lemma bar_mk (a b c d : ℂ) :
    bar (mk a b c d) = mk (conj a) (conj b) (conj c) (conj d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma check {a b c d : ℂ} (h₁ : conj a * a + conj b * c = 1)
    (h₂ : conj a * b + conj b * d = 0)
    (h₃ : conj c * a + conj d * c = 0) (h₄ : conj c * b + conj d * d = 1) : ok (mk a b c d) := by
  change bar _ * _ = _; rw [bar_mk, mul_fin_two, h₁, h₂, h₃, h₄]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma madd (a b c d e f g h : ℂ) :
    mk a b c d + mk e f g h = mk (a + e) (b + f) (c + g) (d + h) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma scalar_pair (r : ℝ) : pair (mk (2 * r) 0 0 (2 * r)) := by
  let c := (r : ℂ)
  let k := (1 - c ^ 2) * Complex.I
  refine ⟨mk c Complex.I k c, mk c (-Complex.I) (-k) c, ?_, ?_, ?_⟩
  · apply check <;> apply Complex.ext <;>
      norm_num [c, k, Complex.mul_re, Complex.mul_im, pow_two]; ring
  · apply check <;> apply Complex.ext <;>
      norm_num [c, k, Complex.mul_re, Complex.mul_im, pow_two]; ring
  · rw [madd]; dsimp only [c]; congr 1 <;> ring

private lemma opposite_pair (r : ℝ) : pair (mk (2 * r) 0 0 (-(2 * r))) := by
  let c := (r : ℂ)
  let k := 1 - c ^ 2
  refine ⟨mk c 1 k (-c), mk c (-1) (-k) (-c), ?_, ?_, ?_⟩
  · apply check <;> simp [c, k] <;> ring
  · apply check <;> simp [c, k] <;> ring
  · rw [madd]; dsimp only [c]; congr 1 <;> ring

private lemma upper_pair (z : ℂ) : pair (mk 0 z 0 0) := by
  let u := if z = 0 then 1 else z / conj z
  have hu : conj u * u = 1 := by by_cases hz : z = 0 <;> simp [u, hz, mul_comm]
  have hz : conj z * u = z := by
    by_cases he : z = 0
    · simp [u, he]
    · have hc : conj z ≠ 0 := by simpa using he
      simp only [u, ite_eq_right he]; field_simp
  refine ⟨mk 1 z 0 (-u), mk (-1) 0 0 u, ?_, ?_, ?_⟩
  · apply check <;> simp [hz, hu]
  · apply check <;> simp [hu]
  · rw [madd]; simp

private lemma lower_pair (z : ℂ) : pair (mk 0 0 z 0) := by
  obtain ⟨X, Y, hx, hy, e⟩ := upper_pair z
  let P := mk 0 1 1 0
  have hp : P * P = 1 := by
    rw [show P = mk 0 1 1 0 from rfl, mul_fin_two]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have bp : bar P = P := by dsimp only [P]; rw [bar_mk]; simp
  have h (X : M) (hx : ok X) : ok (P * X * P) := by
    change bar _ * _ = _; rw [map_mul, map_mul, bp]
    calc _ = P * (bar X * (P * P) * X) * P := by simp only [mul_assoc]
         _ = _ := by rw [hp, mul_one, hx, mul_one, hp]
  exact ⟨_, _, h _ hx, h _ hy, by
    rw [← add_mul, ← mul_add, e]; dsimp only [P]; rw [mul_fin_two, mul_fin_two]; simp⟩

private lemma diag_four (a d : ℝ) : four (mk (a : ℂ) 0 0 (d : ℂ)) := by
  have h := pairs (scalar_pair ((a + d) / 4)) (opposite_pair ((a - d) / 4))
  rw [madd] at h; convert h using 2 <;> push_cast <;> ring

private lemma off_four (z : ℂ) : four (mk 0 z 1 0) := by
  simpa only [madd, zero_add, add_zero] using pairs (upper_pair z) (lower_pair 1)

private lemma real_upper (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (b : ℂ) :
    four (mk (a : ℂ) b 0 (d : ℂ)) := by
  by_cases eq : a = d
  · subst d
    have h := pairs (scalar_pair (a / 2)) (upper_pair b)
    rw [madd] at h; convert h using 2 <;> push_cast <;> ring
  · have hm : a - d ≠ 0 := sub_ne_zero.mpr eq
    have hp : a + d ≠ 0 := by intro he; apply eq; linarith
    -- This shear removes the upper-right entry even when it is nonreal.
    let w : ℂ := ⟨-b.re / (a - d), b.im / (a + d)⟩
    have hw : (a : ℂ) * conj w + b = w * (d : ℂ) := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im] <;> field_simp <;> ring
    apply transport (mk 1 w 0 1) (by simp [det_fin_two, mk]) _ (diag_four a d)
    rw [bar_mk, mul_fin_two, mul_fin_two]; simp [hw]

private lemma phase (z : ℂ) : ∃ p : ℂ, p ≠ 0 ∧ ∃ a : ℝ, 0 ≤ a ∧ z * conj p = p * (a : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, one_ne_zero, 0, le_rfl, by simp [hz]⟩
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  refine ⟨p, fun he ↦ hz (by simp [← hp, he]), Complex.normSq p, Complex.normSq_nonneg _, ?_⟩
  rw [← Complex.mul_conj, ← hp, pow_two, mul_assoc]

private lemma upper (a b d : ℂ) : four (mk a b 0 d) := by
  obtain ⟨p, hp, r, hr, ep⟩ := phase a
  obtain ⟨q, hq, s, hs, eq⟩ := phase d
  apply transport (mk p 0 0 q) (by simpa [mk, det_fin_two] using mul_ne_zero hp hq) _
    (real_upper r s hr hs (b * conj q / p))
  rw [bar_mk, mul_fin_two, mul_fin_two]; simp [ep, eq, hp, mul_div_cancel₀]

private abbrev cols (v w : V) : M := mk (v 0) (w 0) (v 1) (w 1)

private lemma cols_entry (v w : V) (i : Fin 2) : cols v w i 0 = v i ∧ cols v w i 1 = w i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private def anti (A : M) (v : V) : V := A *ᵥ fun i ↦ conj (v i)

private lemma twice (A : M) (v : V) : anti A (anti A v) = (A * bar A) *ᵥ v := by
  unfold anti; rw [← Matrix.mulVec_mulVec]; congr 1
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bar]

private lemma leftCols (A : M) (v w : V) :
    A * bar (cols v w) = cols (anti A v) (anti A w) := by
  ext i j; fin_cases j <;>
    simp [anti, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
      (cols_entry _ _ _).1, (cols_entry _ _ _).2, bar]

private lemma rightCols (P : M) (x y : V) :
    P * cols x y = cols (P *ᵥ x) (P *ᵥ y) := by
  ext i j; fin_cases j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    (cols_entry _ _ _).1, (cols_entry _ _ _).2]

private lemma mix (v w u : V) : cols v w *ᵥ u = u 0 • v + u 1 • w := by
  ext i; fin_cases i <;>
    simp [cols, mk, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma dep {v w : V} (hv : v ≠ 0) (h : (cols v w).det = 0) : ∃ a : ℂ, w = a • v := by
  change (mk _ _ _ _).det = 0 at h
  simp only [mk, det_fin_two_of] at h
  by_cases he : v 0 = 0
  · have hn : v 1 ≠ 0 := fun hz ↦ hv (by ext i; fin_cases i <;> simp [he, hz])
    have hw : w 0 = 0 := by simpa [he, hn] using h
    refine ⟨w 1 / v 1, ?_⟩; ext i; fin_cases i <;> simp [he, hn, hw]
  · refine ⟨w 0 / v 0, ?_⟩; ext i; fin_cases i <;> simp [he]; field_simp; linear_combination h

private lemma complete {v : V} (hv : v ≠ 0) : ∃ w : V, (cols v w).det ≠ 0 := by
  by_cases he : v 0 = 0
  · have hn : v 1 ≠ 0 := fun hz ↦ hv (by ext i; fin_cases i <;> simp [he, hz])
    exact ⟨![1, 0], by simpa [cols, mk, det_fin_two]⟩
  · exact ⟨![0, 1], by simpa [cols, mk, det_fin_two]⟩

private theorem decompose (A : M) : four A := by
  -- T is conjugate-linear, but its square is linear and has an eigenvector.
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (A * bar A).mulVecLin
  obtain ⟨v, he, hv⟩ := hz.exists_hasEigenvector
  have heig : anti A (anti A v) = z • v :=
    (twice A v).trans (Module.End.mem_eigenspace_iff.mp he)
  by_cases hi : (cols v (anti A v)).det ≠ 0
  · apply transport (cols v (anti A v)) hi _ (off_four z)
    rw [leftCols, heig]; change _ = cols v (anti A v) * cols ![0, 1] ![z, 0]
    rw [rightCols, mix, mix]; simp
  · obtain ⟨a, ha⟩ := dep hv (not_ne_iff.mp hi)
    obtain ⟨w, hw⟩ := complete hv
    -- Extend the invariant line; the second column is read in that basis.
    let P := cols v w
    let y := P⁻¹ *ᵥ anti A w
    have hy : P *ᵥ y = anti A w := by
      dsimp only [y]
      rw [mulVec_mulVec, P.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hw), one_mulVec]
    apply transport P hw _ (upper a (y 0) (y 1))
    change A * bar (cols v w) = P * cols ![a, 0] y
    rw [leftCols, ha, rightCols, hy]; change _ = cols (cols v w *ᵥ ![a, 0]) _
    rw [mix]; simp

/-- **Every complex two-by-two matrix is a sum of four coninvolutory matrices.**

For every $A\in M_2(\mathbb C)$ there are four matrices $X,Y,Z,W$ with $A=X+Y+Z+W$
and $\overline{C}C=I$ for each $C\in\{X,Y,Z,W\}$. The bar denotes entrywise complex
conjugation, not conjugate transpose. No invertibility assumption is made on $A$, and four
is an upper bound, not a claim about the minimum number of summands.

Source: Ma. Nerissa M. Abara, D. I. Merino, V. I. Rabanovich, V. V. Sergeichuk and
J. P. Sta. Maria, *Each $n$-by-$n$ matrix with $n>1$ is a sum of 5 coninvolutory matrices*,
Linear Algebra and its Applications 508 (2016), 246–254,
[DOI](https://doi.org/10.1016/j.laa.2016.07.011), read in
[arXiv:1608.02503v1](https://arxiv.org/pdf/1608.02503v1#page=5), Theorem 3, Case 1,
pp. 5–6, in particular (6)–(7). -/
public theorem exists_four_summands (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let ci := fun C : Matrix (Fin 2) (Fin 2) ℂ ↦ C.map (starRingEnd ℂ) * C = 1
    ∃ X Y Z W, ci X ∧ ci Y ∧ ci Z ∧ ci W ∧ X + Y + Z + W = A := by
  exact decompose A

end Matrix.Coninvolutory

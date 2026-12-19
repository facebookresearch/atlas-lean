/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Cayley hyperdeterminant and degeneracy of a trilinear form -/

public section
namespace Matrix

/-- **Cayley's hyperdeterminant for two-by-two-by-two arrays.** For two complex $2\times2$
slices $A,B$, write $\det(sA+tB)=a s^2+b st+c t^2$. The hyperdeterminant is $b^2-4ac$,
where $a=\det A$, $c=\det B$ and $b=\det(A+B)-a-c$.

Source: G. Ottaviani, *Introduction to the hyperdeterminant and to the rank of multidimensional
matrices*, expository preprint, read in
[arXiv:1301.0472v1](https://arxiv.org/pdf/1301.0472v1), §5, Proposition 5.2(i),
p. 12, and Example 5.6, pp. 14–15, which identifies the slice discriminant with Cayley's
formula. -/
@[expose] noncomputable def cayleyHyperdeterminant (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  discrim A.det ((A + B).det - A.det - B.det) B.det

namespace CayleyCube
private abbrev V := Fin 2 → ℂ
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable abbrev mixed (A B : Mat) := (A + B).det - A.det - B.det
private noncomputable abbrev pencil (A B : Mat) (x : V) := x 0 • A + x 1 • B
private abbrev pair (A : Mat) (y z : V) := y ⬝ᵥ (A *ᵥ z)
private noncomputable abbrev perp (v : V) : V := ![-v 1, v 0]

private lemma coeff (A B : Mat) (s t : ℂ) : (s • A + t • B).det =
    A.det * s ^ 2 + mixed A B * s * t + B.det * t ^ 2 := by
  simp [det_fin_two, mixed]; ring

private lemma mixedA (A B : Mat) (x : V) :
    mixed (pencil A B x) A = 2 * A.det * x 0 + mixed A B * x 1 := by
  simp [mixed, pencil, det_fin_two]; ring

private lemma mixedB (A B : Mat) (x : V) :
    mixed (pencil A B x) B = mixed A B * x 0 + 2 * B.det * x 1 := by
  simp [mixed, pencil, det_fin_two]; ring

private noncomputable abbrev polar (A B : Mat) : Mat :=
  !![2 * A.det, mixed A B; mixed A B, 2 * B.det]

private lemma gradient (A B : Mat) (x : V) :
    polar A B *ᵥ x = 0 ↔ mixed (pencil A B x) A = 0 ∧ mixed (pencil A B x) B = 0 := by
  rw [mixedA, mixedB, funext_iff, Fin.forall_fin_two]
  simp [polar, mulVec, dotProduct, Fin.sum_univ_two]

-- For a nonzero matrix entry, the perpendiculars to its row and column detect the
-- mixed coefficient. The correction term disappears at a singular matrix.
private lemma mixed_at_entry (M D : Mat) (i j : Fin 2) :
    pair D (perp (M.col j)) (perp (M i)) = M i j * mixed M D - M.det * D i j := by
  fin_cases i <;> fin_cases j <;> simp [pair, mixed, perp, col, dotProduct, mulVec,
    Fin.sum_univ_two, det_fin_two] <;> ring

private lemma perp_ne {v : V} (hv : v ≠ 0) : perp v ≠ 0 := by
  intro h; apply hv; ext i; fin_cases i
  · simpa [perp] using congrFun h 1
  · simpa [perp] using congrFun h 0

private lemma self_perp (v : V) : perp v ⬝ᵥ v = 0 := by
  simp [perp, dotProduct, Fin.sum_univ_two]; ring

private lemma perp_multiple {u v : V} (hv : v ≠ 0) (h : u ⬝ᵥ v = 0) : ∃ a : ℂ, perp u = a • v := by
  have hh : u 0 * v 0 + u 1 * v 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using h
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by intro e; apply hv; ext i; fin_cases i <;> assumption
    have u1 : u 1 = 0 := by simpa [h0, h1] using hh
    refine ⟨u 0 / v 1, ?_⟩; ext i; fin_cases i <;> simp [perp, h0, u1, h1]
  · refine ⟨-u 1 / v 0, ?_⟩; ext i; fin_cases i
    · simp [perp, h0]
    · change u 0 = (-u 1 / v 0) * v 1; field_simp; linear_combination hh

private lemma annihilator {M : Mat} (hm : M.det = 0) (i j : Fin 2) :
    M *ᵥ perp (M i) = 0 ∧ perp (M.col j) ᵥ* M = 0 := by
  rw [det_fin_two] at hm
  constructor
  · ext k; simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
    change M k 0 * (-M i 1) + M k 1 * M i 0 = 0
    fin_cases k <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> first
      | ring1 | linear_combination (norm := ring1) hm | linear_combination (norm := ring1) -hm
  · ext k; simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
    change (-M 1 j) * M 0 k + M 0 j * M 1 k = 0
    fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> first
      | ring1 | linear_combination (norm := ring1) hm | linear_combination (norm := ring1) -hm

private lemma exists_entry {M : Mat} (ne : M ≠ 0) : ∃ i j, M i j ≠ 0 := by
  by_contra! h; exact ne (Matrix.ext h)

private lemma test_mixed {M : Mat} {y z : V} (hy : y ≠ 0) (hz : z ≠ 0)
    (left : y ᵥ* M = 0) (right : M *ᵥ z = 0) {D : Mat} (hd : pair D y z = 0) :
    mixed M D = 0 := by
  by_cases ne : M = 0
  · simp [mixed, ne]
  obtain ⟨i, j, hij⟩ := exists_entry ne
  obtain ⟨a, ha⟩ := perp_multiple hy (show M.col j ⬝ᵥ y = 0 by
    rw [dotProduct_comm]; exact congrFun left j)
  obtain ⟨b, hb⟩ := perp_multiple hz (show M i ⬝ᵥ z = 0 from congrFun right i)
  have detz : M.det = 0 := exists_mulVec_eq_zero_iff.mp ⟨z, hz, right⟩
  have e := mixed_at_entry M D i j
  rw [ha, hb, detz, zero_mul, sub_zero] at e
  simpa [pair, mulVec_smul, smul_dotProduct, dotProduct_smul, show y ⬝ᵥ (D *ᵥ z) = 0 from hd,
    hij] using e.symm

private lemma zero_slice (A B : Mat) {x : V} (hx : x ≠ 0) (zero : pencil A B x = 0) :
    ∃ y z : V, y ≠ 0 ∧ z ≠ 0 ∧ pair A y z = 0 ∧ pair B y z = 0 := by
  let z : V := ![1, 0]
  have nz : z ≠ 0 := by intro e; simpa [z] using congrFun e 0
  have orth (D : Mat) : ∃ y : V, y ≠ 0 ∧ pair D y z = 0 := by
    by_cases az : D *ᵥ z = 0
    · exact ⟨z, nz, by simp [pair, az]⟩
    · exact ⟨perp (D *ᵥ z), perp_ne az, self_perp _⟩
  have relation (y : V) : x 0 * pair A y z + x 1 * pair B y z = 0 := by
    have h : pair (pencil A B x) y z = 0 := by simp [zero, pair]
    simpa [pair, pencil, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] using h
  by_cases a : x 0 = 0
  · have nb : x 1 ≠ 0 := by intro e; apply hx; ext i; fin_cases i <;> assumption
    obtain ⟨y, ny, ay⟩ := orth A
    exact ⟨y, z, ny, nz, ay, by simpa [a, nb] using relation y⟩
  · obtain ⟨y, ny, byz⟩ := orth B
    exact ⟨y, z, ny, nz, by simpa [byz, a] using relation y, byz⟩

end CayleyCube

open CayleyCube in
/-- **A singular triple is equivalent to vanishing of Cayley's hyperdeterminant.** Let $A,B$
be the two complex $2\times2$ slices of a trilinear form $T(x,y,z)=y^T(x_0A+x_1B)z$.
Its hyperdeterminant vanishes exactly when there are three individually nonzero vectors
$x,y,z\in\mathbb C^2$ such that varying any one argument gives the zero linear form.
Equivalently, for $M=x_0A+x_1B$, the four conditions are $Mz=0$, $y^TM=0$,
$y^TAz=0$ and $y^TBz=0$. The products are bilinear, without complex conjugation, and the
determinant pencil is allowed to be identically zero.

Source: G. Ottaviani, *Introduction to the hyperdeterminant and to the rank of multidimensional
matrices*, expository preprint, read in
[arXiv:1301.0472v1](https://arxiv.org/pdf/1301.0472v1), §4, Definition 4.1 (4)
and Proposition 4.2(ii), p. 9, for degeneracy and vanishing; §5, Proposition 5.2(i), p. 12,
and Example 5.6, pp. 14–15, for the discriminant in this format. -/
theorem cayleyHyperdeterminant_eq_zero_iff_singular (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cayleyHyperdeterminant A B = 0 ↔ ∃ x y z : Fin 2 → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      let M := x 0 • A + x 1 • B
      M *ᵥ z = 0 ∧ y ᵥ* M = 0 ∧ y ⬝ᵥ (A *ᵥ z) = 0 ∧ y ⬝ᵥ (B *ᵥ z) = 0 := by
  have pd : (polar A B).det = -cayleyHyperdeterminant A B := by
    simp only [polar, det_fin_two_of, cayleyHyperdeterminant, discrim, mixed]; ring
  constructor
  · intro zero
    have dh : (polar A B).det = 0 := by simp [pd, zero]
    obtain ⟨x, hx, dx⟩ := exists_mulVec_eq_zero_iff.mpr dh
    obtain ⟨a, b⟩ := (gradient A B x).mp dx
    let M := pencil A B x
    have detz : M.det = 0 := by
      rw [mixedA] at a; rw [mixedB] at b
      change (x 0 • A + x 1 • B).det = 0; rw [coeff]
      linear_combination (x 0 / 2) * a + (x 1 / 2) * b
    by_cases zm : M = 0
    · obtain ⟨y, z, hy, hz, ay, bz⟩ := zero_slice A B hx zm
      exact ⟨x, y, z, hx, hy, hz, by change M *ᵥ z = 0; simp [zm],
        by change y ᵥ* M = 0; simp [zm], ay, bz⟩
    obtain ⟨i, j, ij⟩ := exists_entry zm
    let y := perp (M.col j)
    let z := perp (M i)
    have contract (D : Mat) (c : mixed M D = 0) : pair D y z = 0 := by
      rw [show pair D y z = _ from mixed_at_entry M D i j, c, detz]; ring
    refine ⟨x, y, z, hx, perp_ne (fun h ↦ ij (congrFun h i)), perp_ne (fun h ↦ ij (congrFun h j)),
      (annihilator detz i j).1, (annihilator detz i j).2, contract A a, contract B b⟩
  · rintro ⟨x, y, z, hx, hy, hz, right, left, a, b⟩
    have dx := (gradient A B x).mpr ⟨test_mixed hy hz left right a, test_mixed hy hz left right b⟩
    have h := exists_mulVec_eq_zero_iff.mp ⟨x, hx, dx⟩; rwa [pd, neg_eq_zero] at h

end Matrix

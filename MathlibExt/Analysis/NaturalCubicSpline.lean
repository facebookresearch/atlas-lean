/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Interpolation.NaturalCubicSpline
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Existence and uniqueness of the natural cubic spline

For strictly increasing real knots and real data, the natural cubic spline exists
and is unique on the outer knot interval. The curvature system has trivial kernel
by strict diagonal dominance, hence is surjective in finite dimension. Its solution
determines cubic pieces, which are glued on the closed knot intervals.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
  Mathematics, University of Maryland, January 4, 2021, §3.10.1: the derivation of the
  pieces from (3.55), the system (3.56) with the natural end conditions (3.57), and the
  remark that its matrix is strictly diagonally dominant and therefore invertible.
  https://www.math.umd.edu/~dlevy/resources/notes.pdf
-/

@[expose] public section

namespace MathlibExt.Interpolation

open Polynomial

private noncomputable def curvatureMap {n : ℕ} (t : Fin (n + 2) → ℝ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun z := Fin.cases (z 0) (fun j =>
    Fin.lastCases (z (Fin.last (n + 1))) (fun i : Fin n =>
      (t i.succ.castSucc - t i.castSucc.castSucc) * z i.castSucc.castSucc +
      2 * (t i.succ.succ - t i.castSucc.castSucc) * z i.succ.castSucc +
      (t i.succ.succ - t i.succ.castSucc) * z i.succ.succ) j)
  map_add' u v := by
    ext j
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j
    · simp
    · simp only [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last, Pi.add_apply]
    · simp only [Pi.add_apply, Fin.lastCases_castSucc, Fin.cases_succ]
      ring
  map_smul' c u := by
    ext j
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j
    · simp
    · simp only [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.lastCases_castSucc,
        Fin.cases_succ]
      ring

private lemma curvatureMap_injective {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht : StrictMono t) : Function.Injective (curvatureMap t) := by
  classical
  let A := LinearMap.toMatrix' (curvatureMap t)
  have hdet : A.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag (by
    intro j
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j
    · simp [A, curvatureMap, Pi.single_apply, apply_ite abs]
    · simp [A, curvatureMap, Pi.single_apply, ← Fin.succ_last, apply_ite abs]
    · let a := t i.succ.castSucc - t i.castSucc.castSucc
      let b := t i.succ.succ - t i.succ.castSucc
      have ha : 0 < a := sub_pos.mpr (ht (by simp [Fin.lt_def]))
      have hb : 0 < b := sub_pos.mpr (ht (by simp [Fin.lt_def]))
      have hl : i.castSucc.castSucc ≠ i.succ.castSucc := by simp [Fin.ext_iff]
      have hr : i.succ.succ ≠ i.succ.castSucc := by simp [Fin.ext_iff]
      have hrow (k : Fin (n + 2)) : A i.succ.castSucc k =
          (if i.castSucc.castSucc = k then a else 0) +
          (if i.succ.castSucc = k then 2 * (a + b) else 0) +
          (if i.succ.succ = k then b else 0) := by
        simp only [A, LinearMap.toMatrix'_apply, curvatureMap, LinearMap.coe_mk,
          AddHom.coe_mk, ← Fin.succ_castSucc, Fin.cases_succ, Fin.lastCases_castSucc,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        have hd : t i.succ.succ - t i.castSucc.castSucc = a + b := by dsimp [a, b]; ring
        simp only [Fin.succ_castSucc, hd]
        rfl
      have hsum : ∑ k ∈ Finset.univ.erase i.succ.castSucc, ‖A i.succ.castSucc k‖ ≤ a + b := by
        calc
          _ ≤ ∑ k ∈ Finset.univ.erase i.succ.castSucc,
              ((if i.castSucc.castSucc = k then a else 0) +
                (if i.succ.succ = k then b else 0)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' := (Finset.mem_erase.mp hk).1
            rw [hrow]
            simp only [Ne.symm hk', ite_false, add_zero]
            exact (norm_add_le _ _).trans_eq (by
              simp [Real.norm_eq_abs, apply_ite abs, abs_of_pos ha, abs_of_pos hb])
          _ = a + b := by
            rw [Finset.sum_add_distrib]
            rw [Finset.sum_ite_eq_of_mem _ _ (fun _ => a)
                (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩),
              Finset.sum_ite_eq_of_mem _ _ (fun _ => b)
                (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩)]
      have hdiag : ‖A i.succ.castSucc i.succ.castSucc‖ = 2 * (a + b) := by
        rw [hrow]
        simp only [hl, hr, ite_false, ite_true, zero_add, add_zero,
          Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * (a + b))]
      simpa only [Fin.succ_castSucc] using
        hsum.trans_lt (by rw [hdiag]; linarith : a + b < ‖A i.succ.castSucc i.succ.castSucc‖))
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro u v h
  apply hinj
  simpa only [A, LinearMap.toMatrix'_mulVec] using h

private noncomputable def curvatureData {n : ℕ} (t y : Fin (n + 2) → ℝ) :
    Fin (n + 2) → ℝ :=
  Fin.cases 0 (fun j => Fin.lastCases 0 (fun i : Fin n =>
    6 * ((y i.succ.succ - y i.succ.castSucc) / (t i.succ.succ - t i.succ.castSucc) -
      (y i.succ.castSucc - y i.castSucc.castSucc) /
        (t i.succ.castSucc - t i.castSucc.castSucc))) j)

private noncomputable def cubicPiece (a b u v z w : ℝ) : ℝ[X] :=
  C u + C ((v - u) / (b - a) - (b - a) * (2 * z + w) / 6) * (X - C a) +
    C (z / 2) * (X - C a) ^ 2 + C ((w - z) / (6 * (b - a))) * (X - C a) ^ 3

private lemma cubicPiece_degree (a b u v z w : ℝ) :
    (cubicPiece a b u v z w).natDegree ≤ 3 := by
  have h : (X - C a).natDegree ≤ 1 := by simp
  unfold cubicPiece
  apply natDegree_add_le_of_le (m := 3) (n := 3)
  · apply natDegree_add_le_of_le (m := 3) (n := 3)
    · apply natDegree_add_le_of_le (m := 3) (n := 3) (by simp)
      exact (natDegree_mul_le_of_le (by simp) h).trans (by decide : 0 + 1 ≤ 3)
    · exact (natDegree_mul_le_of_le (by simp) (natDegree_pow_le_of_le 2 h)).trans
        (by decide : 0 + 2 ≤ 3)
  · exact natDegree_mul_le_of_le (by simp) (natDegree_pow_le_of_le 3 h)

private lemma cubicPiece_jets {a b : ℝ} (hab : a < b) (u v z w : ℝ) :
    (cubicPiece a b u v z w).eval a = u ∧
    (cubicPiece a b u v z w).eval b = v ∧
    (cubicPiece a b u v z w).derivative.eval a =
      (v - u) / (b - a) - (b - a) * (2 * z + w) / 6 ∧
    (cubicPiece a b u v z w).derivative.eval b =
      (v - u) / (b - a) + (b - a) * (z + 2 * w) / 6 ∧
    (cubicPiece a b u v z w).derivative.derivative.eval a = z ∧
    (cubicPiece a b u v z w).derivative.derivative.eval b = w := by
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [cubicPiece, derivative_add, derivative_mul, derivative_pow,
      derivative_sub, derivative_X, derivative_C, derivative_zero, derivative_one,
      eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_zero, eval_one] <;>
    field_simp <;> ring

private lemma cubicPiece_unique {a b : ℝ} (hab : a < b) {q : ℝ[X]}
    (hq : q.natDegree ≤ 3) {u v z w : ℝ}
    (hu : q.eval a = u) (hv : q.eval b = v)
    (hz : q.derivative.derivative.eval a = z)
    (hw : q.derivative.derivative.eval b = w) : q = cubicPiece a b u v z w := by
  let r := q - cubicPiece a b u v z w
  have hd : r.natDegree < 4 :=
    lt_of_le_of_lt (natDegree_sub_le_of_le hq (cubicPiece_degree a b u v z w)) (by decide)
  have he := r.as_sum_range_C_mul_X_pow' hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    mul_one, pow_one] at he
  have hj := cubicPiece_jets hab u v z w
  have h0 : r.eval a = 0 := by simp [r, hu, hj.1]
  have h1 : r.eval b = 0 := by simp [r, hv, hj.2.1]
  have h2 : r.derivative.derivative.eval a = 0 := by
    simp [r, derivative_sub, hz, hj.2.2.2.2.1]
  have h3 : r.derivative.derivative.eval b = 0 := by
    simp [r, derivative_sub, hw, hj.2.2.2.2.2]
  rw [he] at h0 h1 h2 h3
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C, derivative_zero, derivative_one, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_zero, eval_one] at h0 h1 h2 h3
  norm_num at h2 h3
  have hc3 : r.coeff 3 = 0 := by nlinarith [hab]
  have hc2 : r.coeff 2 = 0 := by nlinarith [h2]
  have hc1 : r.coeff 1 = 0 := by simp only [hc3, hc2, zero_mul, add_zero] at h0 h1; nlinarith
  have hc0 : r.coeff 0 = 0 := by simpa [hc1, hc2, hc3] using h0
  have hr : r = 0 := by rw [he]; simp [hc0, hc1, hc2, hc3]
  exact sub_eq_zero.mp hr

private lemma interval_cover {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht : StrictMono t) {x : ℝ} (hx : x ∈ Set.Icc (t 0) (t (Fin.last (n + 1)))) :
    ∃ i : Fin (n + 1), x ∈ Set.Icc (t i.castSucc) (t i.succ) := by
  classical
  let s := Finset.univ.filter (fun j => t j ≤ x)
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image id hs
  have hjx : t j ≤ x := (Finset.mem_filter.mp hj).2
  by_cases hlast : j = Fin.last (n + 1)
  · refine ⟨Fin.last n, ?_, ?_⟩
    · exact (ht.monotone (Fin.le_last _)).trans (by simpa [hlast] using hjx)
    · simpa only [Fin.succ_last] using hx.2
  · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨i, hjx, ?_⟩
    by_contra h
    have hsuc : i.succ ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (lt_of_not_ge h).le⟩
    exact (not_le_of_gt (Fin.castSucc_lt_succ (i := i))) (hmax _ hsuc)

private lemma pieces_overlap {n : ℕ} {t y : Fin (n + 2) → ℝ}
    (ht : StrictMono t) (p : Fin (n + 1) → ℝ[X])
    (hy : ∀ i, (p i).eval (t i.castSucc) = y i.castSucc ∧
      (p i).eval (t i.succ) = y i.succ) {i j : Fin (n + 1)} {x : ℝ}
    (hi : x ∈ Set.Icc (t i.castSucc) (t i.succ))
    (hj : x ∈ Set.Icc (t j.castSucc) (t j.succ)) : (p i).eval x = (p j).eval x := by
  have hordered (i j : Fin (n + 1)) (hij : i < j)
      (hi : x ∈ Set.Icc (t i.castSucc) (t i.succ))
      (hj : x ∈ Set.Icc (t j.castSucc) (t j.succ)) : (p i).eval x = (p j).eval x := by
    have hidx : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
    have hknots : i.succ = j.castSucc := ht.injective
      (le_antisymm (ht.monotone hidx) (hj.1.trans hi.2))
    have hxi : x = t i.succ := le_antisymm hi.2 ((ht.monotone hidx).trans hj.1)
    have hxj : x = t j.castSucc := hxi.trans (congr_arg t hknots)
    rw [hxi, (hy i).2, hknots, ← (hy j).1, ← hxj]
  rcases lt_trichotomy i j with h | h | h
  · exact hordered i j h hi hj
  · rw [h]
  · exact (hordered j i h hj hi).symm

private lemma glue_pieces {n : ℕ} {t y : Fin (n + 2) → ℝ}
    (ht : StrictMono t) (p : Fin (n + 1) → ℝ[X])
    (hd : ∀ i, (p i).natDegree ≤ 3)
    (hy : ∀ i, (p i).eval (t i.castSucc) = y i.castSucc ∧
      (p i).eval (t i.succ) = y i.succ)
    (hj : ∀ i : Fin n, (p i.castSucc).derivative.eval (t i.succ.castSucc) =
      (p i.succ).derivative.eval (t i.succ.castSucc) ∧
      (p i.castSucc).derivative.derivative.eval (t i.succ.castSucc) =
        (p i.succ).derivative.derivative.eval (t i.succ.castSucc))
    (hl : (p 0).derivative.derivative.eval (t 0) = 0)
    (hr : (p (Fin.last n)).derivative.derivative.eval (t (Fin.last (n + 1))) = 0) :
    ∃ s : ℝ → ℝ, IsNaturalCubicSpline t y s := by
  classical
  let s : ℝ → ℝ := fun x =>
    if h : ∃ i : Fin (n + 1), x ∈ Set.Icc (t i.castSucc) (t i.succ)
    then (p h.choose).eval x else 0
  refine ⟨s, isNaturalCubicSpline_iff.mpr ⟨ht, p, ?_, hy, hj, hl, hr⟩⟩
  intro i
  refine ⟨hd i, ?_⟩
  intro x hx
  have hex : ∃ i : Fin (n + 1), x ∈ Set.Icc (t i.castSucc) (t i.succ) := ⟨i, hx⟩
  dsimp [s]
  rw [dite_eq_left hex]
  exact pieces_overlap ht p hy hex.choose_spec hx

private lemma pieces_from_curvatures {n : ℕ} {t y : Fin (n + 2) → ℝ}
    (ht : StrictMono t) {z : Fin (n + 2) → ℝ}
    (hz : curvatureMap t z = curvatureData t y) :
    ∃ s : ℝ → ℝ, IsNaturalCubicSpline t y s := by
  let p : Fin (n + 1) → ℝ[X] := fun i =>
    cubicPiece (t i.castSucc) (t i.succ) (y i.castSucc) (y i.succ) (z i.castSucc) (z i.succ)
  have hjets (i : Fin (n + 1)) := cubicPiece_jets (ht (Fin.castSucc_lt_succ (i := i)))
    (y i.castSucc) (y i.succ) (z i.castSucc) (z i.succ)
  apply glue_pieces ht p (fun i => cubicPiece_degree _ _ _ _ _ _)
    (fun i => ⟨(hjets i).1, (hjets i).2.1⟩)
  · intro i
    constructor
    · have hrow := congr_fun hz i.succ.castSucc
      simp only [curvatureMap, curvatureData, LinearMap.coe_mk, AddHom.coe_mk,
        ← Fin.succ_castSucc, Fin.cases_succ, Fin.lastCases_castSucc] at hrow
      have hleft := (hjets i.castSucc).2.2.2.1
      have hright := (hjets i.succ).2.2.1
      dsimp [p]
      simp only [Fin.succ_castSucc] at hleft hright hrow ⊢
      rw [hleft, hright]
      linear_combination hrow / 6
    · simpa only [p, Fin.succ_castSucc] using
        (hjets i.castSucc).2.2.2.2.2.trans (hjets i.succ).2.2.2.2.1.symm
  · have hzero : z 0 = 0 := by
      simpa [curvatureMap, curvatureData] using congr_fun hz 0
    simpa only [p, Fin.castSucc_zero] using (hjets 0).2.2.2.2.1.trans hzero
  · have hlast : z (Fin.last (n + 1)) = 0 := by
      simpa only [curvatureMap, curvatureData, LinearMap.coe_mk, AddHom.coe_mk,
        ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last] using
        congr_fun hz (Fin.last (n + 1))
    simpa only [p, Fin.succ_last] using (hjets (Fin.last n)).2.2.2.2.2.trans hlast

private lemma curvatures_from_pieces {n : ℕ} {t y : Fin (n + 2) → ℝ}
    (ht : StrictMono t) (p : Fin (n + 1) → ℝ[X])
    (hd : ∀ i, (p i).natDegree ≤ 3)
    (hy : ∀ i, (p i).eval (t i.castSucc) = y i.castSucc ∧
      (p i).eval (t i.succ) = y i.succ)
    (hj : ∀ i : Fin n, (p i.castSucc).derivative.eval (t i.succ.castSucc) =
      (p i.succ).derivative.eval (t i.succ.castSucc) ∧
      (p i.castSucc).derivative.derivative.eval (t i.succ.castSucc) =
        (p i.succ).derivative.derivative.eval (t i.succ.castSucc))
    (hl : (p 0).derivative.derivative.eval (t 0) = 0)
    (hr : (p (Fin.last n)).derivative.derivative.eval (t (Fin.last (n + 1))) = 0) :
    ∃ z : Fin (n + 2) → ℝ, curvatureMap t z = curvatureData t y ∧
      ∀ i, p i = cubicPiece (t i.castSucc) (t i.succ) (y i.castSucc) (y i.succ)
        (z i.castSucc) (z i.succ) := by
  let z : Fin (n + 2) → ℝ := Fin.cases ((p 0).derivative.derivative.eval (t 0))
    (fun i => (p i).derivative.derivative.eval (t i.succ))
  have hzright (i : Fin (n + 1)) : (p i).derivative.derivative.eval (t i.succ) = z i.succ := by
    simp only [z, Fin.cases_succ]
  have hzleft (i : Fin (n + 1)) :
      (p i).derivative.derivative.eval (t i.castSucc) = z i.castSucc := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa only [z, ← Fin.succ_castSucc, Fin.cases_succ] using (hj j).2.symm
  have hp (i : Fin (n + 1)) := cubicPiece_unique (ht (Fin.castSucc_lt_succ (i := i)))
    (hd i) (hy i).1 (hy i).2 (hzleft i) (hzright i)
  refine ⟨z, ?_, hp⟩
  ext j
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j
  · simpa [curvatureMap, curvatureData, z] using hl
  · simpa only [curvatureMap, curvatureData, z, LinearMap.coe_mk, AddHom.coe_mk,
      ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last] using hr
  · have hjoin := (hj i).1
    rw [hp i.castSucc, hp i.succ] at hjoin
    have hleft := (cubicPiece_jets (ht (Fin.castSucc_lt_succ (i := i.castSucc)))
      (y i.castSucc.castSucc) (y i.castSucc.succ)
      (z i.castSucc.castSucc) (z i.castSucc.succ)).2.2.2.1
    have hright := (cubicPiece_jets (ht (Fin.castSucc_lt_succ (i := i.succ)))
      (y i.succ.castSucc) (y i.succ.succ) (z i.succ.castSucc) (z i.succ.succ)).2.2.1
    simp only [Fin.succ_castSucc] at hleft hright hjoin
    rw [hleft, hright] at hjoin
    simp only [curvatureMap, curvatureData, LinearMap.coe_mk, AddHom.coe_mk,
      ← Fin.succ_castSucc, Fin.cases_succ, Fin.lastCases_castSucc]
    simp only [Fin.succ_castSucc]
    linear_combination 6 * hjoin

/-- **Existence and uniqueness of the natural cubic spline.** For `n + 2` strictly increasing
real knots `t` and real data `y`, there is a natural cubic spline `s` with knots `t` that takes
the value `y j` at each knot `t j`, and any two such splines agree on the outer knot interval
`[t 0, t (Fin.last (n + 1))]`. Off that interval nothing is required of a spline, so nothing
more can be unique.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.1: the
derivation of the pieces from (3.55), the system (3.56) with the natural end conditions
(3.57), and the remark that its matrix is strictly diagonally dominant and therefore
invertible, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem exists_isNaturalCubicSpline_and_eqOn {n : ℕ} {t y : Fin (n + 2) → ℝ}
    (ht : StrictMono t) :
    (∃ s : ℝ → ℝ, IsNaturalCubicSpline t y s) ∧
      ∀ s₁ s₂ : ℝ → ℝ, IsNaturalCubicSpline t y s₁ → IsNaturalCubicSpline t y s₂ →
        Set.EqOn s₁ s₂ (Set.Icc (t 0) (t (Fin.last (n + 1)))) := by
  constructor
  · obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (curvatureMap_injective ht)
      (curvatureData t y)
    exact pieces_from_curvatures ht hz
  · intro s₁ s₂ hs₁ hs₂
    obtain ⟨_, p₁, hp₁, hy₁, hj₁, hl₁, hr₁⟩ := isNaturalCubicSpline_iff.mp hs₁
    obtain ⟨_, p₂, hp₂, hy₂, hj₂, hl₂, hr₂⟩ := isNaturalCubicSpline_iff.mp hs₂
    obtain ⟨z₁, hz₁, he₁⟩ :=
      curvatures_from_pieces ht p₁ (fun i => (hp₁ i).1) hy₁ hj₁ hl₁ hr₁
    obtain ⟨z₂, hz₂, he₂⟩ :=
      curvatures_from_pieces ht p₂ (fun i => (hp₂ i).1) hy₂ hj₂ hl₂ hr₂
    have hz : z₁ = z₂ := curvatureMap_injective ht (hz₁.trans hz₂.symm)
    have hp (i : Fin (n + 1)) : p₁ i = p₂ i := by rw [he₁ i, he₂ i, hz]
    intro x hx
    obtain ⟨i, hi⟩ := interval_cover ht hx
    exact ((hp₁ i).2 hi).trans ((congr_arg (fun p : ℝ[X] => p.eval x) (hp i)).trans
      ((hp₂ i).2 hi).symm)

end MathlibExt.Interpolation

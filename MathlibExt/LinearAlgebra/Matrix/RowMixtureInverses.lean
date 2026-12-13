/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Inverses of matrices with independently mixed rows

Over a linearly ordered field, choose each row of a finite square matrix independently from the
convex hull of a finite family of rows. All such matrices are nonsingular exactly when the
determinants of the pure selections have the same strict sign.
In that case the inverse of each mixture lies in the convex hull of the pure inverses, with
the product weights reweighted by the pure determinants.
-/

public section

open Matrix Set

namespace RowMixtureInverses

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- **Independent mixtures of matrix rows.**
Given a finite list of possibilities $A_{i,k}$ for each row and scalars $w_{i,k}$, form the
matrix with row $i$ equal to $\sum_k w_{i,k} A_{i,k}$.

Source: defined here. -/
@[expose] noncomputable def mix {R : Type*} [Semiring R] (A : (i : ι) → κ i → ι → R)
    (w : (i : ι) → κ i → R) : Matrix ι ι R := of fun i => ∑ k, w i k • A i k

/-- **Pure row selections.**
Given row lists $A_{i,k}$ and a selection $v$, form the matrix with row $i$ equal to $A_{i,v_i}$.

Source: defined here. -/
@[expose] def pick {R : Type*} (A : (i : ι) → κ i → ι → R) (v : ∀ i, κ i) : Matrix ι ι R :=
  of fun i => A i (v i)

variable [DecidableEq ι]

/-- **Determinants and adjugates of independent row mixtures.**
Over a commutative ring, let row $i$ of a matrix be a linear combination of a finite list of
rows with coefficients summing to one. Its determinant and adjugate are the sums of the
corresponding pure-selection determinants and adjugates, with each selection weighted by the
product of its row coefficients.

Source: proved here. -/
theorem det_adjugate {R : Type*} [CommRing R] (A : (i : ι) → κ i → ι → R)
    (w : (i : ι) → κ i → R) (hw : ∀ i, ∑ k, w i k = 1) :
    (mix A w).det = ∑ v, (∏ i, w i (v i)) * (pick A v).det ∧
    (mix A w).adjugate = ∑ v, (∏ i, w i (v i)) • (pick A v).adjugate := by
  classical
  have hd (B : (i : ι) → κ i → ι → R) :
      (mix B w).det = ∑ v, (∏ i, w i (v i)) * (pick B v).det := by
    let f := (detRowAlternating (n := ι) (R := R)).toMultilinearMap
    change (f fun i => ∑ k, w i k • B i k) = _
    rw [f.map_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    change _ = (∏ i, w i (v i)) * f (fun i => B i (v i))
    simpa only [RingHom.id_apply, smul_eq_mul] using f.map_smul_univ (fun i => w i (v i))
      (fun i => B i (v i))
  refine ⟨hd A, ?_⟩; ext i j
  let B (m : ι) (k : κ m) : ι → R := if m = j then Pi.single i 1 else A m k
  have hm : mix B w = (mix A w).updateRow j (Pi.single i 1) := by
    ext a b; by_cases ha : a = j
    · subst a; simp [mix, B, Matrix.updateRow_apply, ← Finset.sum_smul, hw]
    · simp [mix, B, Matrix.updateRow_apply, ha]
  have hp (v : ∀ i, κ i) : pick B v = (pick A v).updateRow j (Pi.single i 1) := by
    ext a b; by_cases ha : a = j <;> simp [pick, B, Matrix.updateRow_apply, ha]
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply, ← hm,
    ← hp] using hd B

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (A : (i : ι) → κ i → ι → K)

private theorem common_sign {w : (i : ι) → κ i → K} (hw : ∀ i, ∑ k, w i k = 1)
    (hn : ∀ i k, 0 ≤ w i k) {s : K} (hs : ∀ v, 0 < s * (pick A v).det) :
    0 < s * (mix A w).det := by
  classical
  let q (v : ∀ i, κ i) := ∏ i, w i (v i)
  have hq v : 0 ≤ q v := Finset.prod_nonneg fun i _ => hn i _
  have hsum : ∑ v, q v = 1 := by simp [q, ← Fintype.prod_sum, hw]
  obtain ⟨v, hv, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hq v)).mp
    (show 0 < ∑ v, q v by rw [hsum]; norm_num)
  have hexp : s * (mix A w).det = ∑ v, q v * (s * (pick A v).det) := by
    rw [(det_adjugate A w hw).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_left_comm ..
  rw [hexp]
  exact (Finset.sum_pos_iff_of_nonneg (fun v _ => mul_nonneg (hq v) (hs v).le)).mpr
    ⟨v, hv, mul_pos hpos (hs v)⟩

/-- **A finite sign test for nonsingularity of every row mixture.**
For a square matrix over a linearly ordered field, let each row vary independently over the
convex hull of finitely many specified rows. Every mixture is nonsingular if and only if the
pure-selection determinants are all strictly positive or all strictly negative.

Source: proved here. -/
theorem regular_iff :
    (∀ w : (i : ι) → κ i → K, (∀ i k, 0 ≤ w i k) → (∀ i, ∑ k, w i k = 1) →
      (mix A w).det ≠ 0) ↔ (∀ v, 0 < (pick A v).det) ∨ (∀ v, (pick A v).det < 0) := by
  classical
  constructor
  · intro h
    let e (v : ∀ i, κ i) (i : ι) (k : κ i) : K := if k = v i then 1 else 0
    have ep (v : ∀ i, κ i) : mix A (e v) = pick A v := by ext i j; simp [mix, pick, e, ite_smul]
    have ne (v : ∀ i, κ i) : (pick A v).det ≠ 0 := by
      rw [← ep]; exact h _ (fun i k => by dsimp [e]; split <;> positivity) (by simp [e])
    by_cases hex : ∃ v, 0 < (pick A v).det
    · obtain ⟨v, hv⟩ := hex; left; intro u
      have step (p : ∀ i, κ i) (hp : 0 < (pick A p).det) (j : ι) (k : κ j) :
          0 < (pick A (Function.update p j k)).det := by
        let q := Function.update p j k
        let d := (pick A p).det
        let f := (pick A q).det
        by_contra! hf
        have hdf : 0 < d - f := sub_pos.mpr (lt_of_le_of_lt hf hp)
        let a := -f / (d - f)
        let b := d / (d - f)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
        let w (i : ι) (k : κ i) := a * e p i k + b * e q i k
        have hn : ∀ i k, 0 ≤ w i k := by
          intro i k
          have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hf) hdf.le
          have hb : 0 ≤ b := div_nonneg hp.le hdf.le
          dsimp only [w, e]; positivity
        have hs : ∀ i, ∑ k, w i k = 1 := by
          intro i; simpa [w, e, Finset.sum_add_distrib] using hab
        have hrow : mix A w = (pick A p).updateRow j (a • A j (p j) + b • A j k) := by
          ext i m; change (∑ k, w i k • A i k) m = _
          simp only [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          simp only [e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          by_cases hij : i = j
          · subst i; simp [q]
          · simp [q, updateRow_apply, hij, pick, ← add_mul, hab]
        have heq : (pick A p).updateRow j (A j k) = pick A q := by
          ext i m; by_cases hij : i = j <;>
            simp [pick, q, updateRow_apply, hij, Function.update_of_ne]
        have hh := h w hn hs; apply hh
        rw [hrow, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, heq]
        change a * ((pick A p).updateRow j ((pick A p) j)).det + b * f = 0
        rw [updateRow_eq_self]; change a * d + b * f = 0
        dsimp [a, b]; ring
      have hall (s : Finset ι) : 0 < (pick A (s.piecewise u v)).det := by
        induction s using Finset.induction_on with
        | empty => simpa using hv
        | insert j s _ ih => rw [Finset.piecewise_insert]; exact step _ ih j (u j)
      simpa using hall Finset.univ
    · exact Or.inr fun v => lt_of_le_of_ne (le_of_not_gt fun h => hex ⟨v, h⟩) (ne v)
  · rintro (hs | hs) w hn hw
    · have h := common_sign A hw hn (s := 1) (by simpa using hs)
      simpa using h.ne'
    · have h := common_sign A hw hn (s := -1) (by simpa using hs)
      simpa using h.ne'

/-- **The inverse of a row mixture is a convex combination of the pure inverses.**
Over a linearly ordered field, let each row of a finite square matrix range over a finite list.
Suppose the pure determinants are all positive or all negative. For nonnegative weights summing
to one in each row, the mixed matrix has an inverse in the convex
hull of those pure inverses. More precisely the coefficient of a selection $v$ is its product
weight times $\det A_v/\det M$, where $M$ is the mixed matrix.

Source: proved here. -/
theorem inverse_weights (w : (i : ι) → κ i → K) (hn : ∀ i k, 0 ≤ w i k)
    (hw : ∀ i, ∑ k, w i k = 1)
    (hs : (∀ v, 0 < (pick A v).det) ∨ (∀ v, (pick A v).det < 0)) :
    let c (v : ∀ i, κ i) := ((∏ i, w i (v i)) * (pick A v).det) / (mix A w).det
    (∀ v, 0 ≤ c v) ∧ (∑ v, c v = 1) ∧ (∑ v, c v • (pick A v)⁻¹ = (mix A w)⁻¹) ∧
      (mix A w)⁻¹ ∈ convexHull K (range fun v => (pick A v)⁻¹) := by
  classical
  intro c
  have hd := (regular_iff A).mpr hs w hn hw
  have hv (v : ∀ i, κ i) : (pick A v).det ≠ 0 := hs.elim (fun h => (h v).ne') (fun h => (h v).ne)
  have hc (v : ∀ i, κ i) : 0 ≤ c v := by
    have hq := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hn i (v i))
    rcases hs with hp | hm
    · have h := common_sign A hw hn (s := 1) (by simpa using hp)
      exact div_nonneg (mul_nonneg hq (hp v).le) (by simpa using h.le)
    · have h := common_sign A hw hn (s := -1) (by simpa using hm)
      exact div_nonneg_iff.mpr (Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hq (hm v).le,
        by simpa using h.le⟩)
  have ⟨hdet, hadj⟩ := det_adjugate A w hw
  have hc1 : ∑ v, c v = 1 := by
    simp only [c, div_eq_mul_inv, ← Finset.sum_mul, ← hdet]; exact mul_inv_cancel₀ hd
  have hi : ∑ v, c v • (pick A v)⁻¹ = (mix A w)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hadj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, smul_smul]
    congr 1; dsimp [c]; field_simp [hv v]
  exact ⟨hc, hc1, hi, mem_convexHull_of_exists_fintype c _ hc hc1 (fun v => mem_range_self v) hi⟩

end RowMixtureInverses

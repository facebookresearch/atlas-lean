/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sufficiency direction of the FitzGerald–Horn critical exponent theorem

Remove a positive rank-one term matching the first row and column. On the segment from
that term to the original matrix, the derivative of each quadratic form of the entrywise
power is nonnegative by the Schur product theorem in one smaller dimension. Adding a small
multiple of the all-ones matrix handles zero entries without differentiating there.
-/

public section

namespace Matrix

open Finset Filter Set
open scoped Topology

namespace FitzGeraldHorn

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private noncomputable abbrev pw {n : ℕ} (A : M n) (r : ℝ) := A.map (fun a ↦ a ^ r)

private abbrev q {n : ℕ} (A : M n) (x : Fin n → ℝ) := ∑ i, ∑ j, x i * A i j * x j

private lemma quad {n : ℕ} (A : M n) (x : Fin n → ℝ) : q A x = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [q, star_trivial, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private lemma outer_psd {ι : Type*} (v : ι → ℝ) : (vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star v

private lemma integer {n : ℕ} (A : M n) (h : A.PosSemidef) (k : ℕ) : (pw A k).PosSemidef := by
  induction k with
  | zero => simpa [pw, vecMulVec, Matrix.map] using outer_psd (fun _ : Fin n ↦ (1 : ℝ))
  | succ k ih =>
    have eq : pw A (k + 1 : ℕ) = pw A k ⊙ A := by
      ext i j
      simp only [pw, map_apply, hadamard_apply, Real.rpow_natCast, pow_succ]
    rw [eq]; exact ih.hadamard h

-- A one-coordinate Schur complement, realized as a congruence of the full matrix.
private lemma split {n : ℕ} (A : M (n + 1)) (h : A.PosSemidef) (p : ∀ i j, 0 < A i j) :
    ∃ C : M (n + 1), (∀ r : ℝ, (pw C r).PosSemidef) ∧ (∀ i j, 0 < C i j) ∧
      (A - C).PosSemidef ∧ (∀ i, (A - C) 0 i = 0) ∧ ∀ i, (A - C) i 0 = 0 := by
  let v := A.col 0
  let c := A 0 0
  have pc : 0 < c := p _ _
  let C := c⁻¹ • vecMulVec v v
  have sym (i) : A 0 i = v i := by change A 0 i = A i 0; simpa using h.isHermitian.apply i 0
  have fst (i) : (A - C) 0 i = 0 := by
    change A 0 i - c⁻¹ * (c * v i) = 0; rw [sym]; field_simp; ring
  have col (i) : (A - C) i 0 = 0 := by
    change v i - c⁻¹ * (v i * c) = 0; field_simp; ring
  have vp (i) : 0 < v i := p i 0
  refine ⟨C, ?_, fun i j ↦ mul_pos (inv_pos.mpr pc) (mul_pos (p i 0) (p j 0)), ?_, fst, col⟩
  · intro r
    have eq : pw C r = (c⁻¹ ^ r) • vecMulVec (fun i ↦ v i ^ r) (fun i ↦ v i ^ r) := by
      ext i j; change (c⁻¹ * (v i * v j)) ^ r = _
      rw [Real.mul_rpow (inv_pos.mpr pc).le (mul_pos (vp i) (vp j)).le,
        Real.mul_rpow (vp i).le (vp j).le]; rfl
    rw [eq]; exact (outer_psd _).smul (Real.rpow_nonneg (inv_pos.mpr pc).le _)
  · let e : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
    let L := 1 - c⁻¹ • vecMulVec e v
    have right : A * L = A - C := by
      rw [show L = _ from rfl, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec]
      rw [show A *ᵥ e = v from mulVec_single_one A 0]
    have left : Lᴴ * (A - C) = A - C := by
      have row : e ᵥ* (A - C) = 0 := by
        rw [show e = _ from rfl, single_one_vecMul]; exact funext fst
      have trans : Lᴴ = 1 - c⁻¹ • vecMulVec v e := by
        ext i j; simp [L, conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
          vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
      rw [trans, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, row]; simp
    rw [← left, ← right, ← Matrix.mul_assoc]; exact h.conjTranspose_mul_mul_same L

-- Work initially with positive entries: even negative powers are then available in
-- dimension one, which starts the induction for fractional powers of two-by-two matrices.
private lemma positive (n : ℕ) (A : M (n + 1)) (hA : A.PosSemidef) (p : ∀ i j, 0 < A i j)
    (r : ℝ) (hr : (n : ℝ) - 1 ≤ r) : (pw A r).PosSemidef := by
  induction n generalizing r with
  | zero =>
    have eq : pw A r = diagonal (fun i ↦ A i i ^ r) := by
      ext i j; fin_cases i; fin_cases j; simp [pw]
    rw [eq]; exact PosSemidef.diagonal fun i ↦ Real.rpow_nonneg (p _ _).le _
  | succ n ih =>
    have hr' : (n : ℝ) ≤ r := by push_cast at hr; linarith
    have hr0 : 0 ≤ r := (Nat.cast_nonneg n).trans hr'
    obtain ⟨C, cpow, cp, bd, zr, zc⟩ := split A hA p
    let B := A - C
    let F (t : ℝ) := C + t • B
    have factor (t : ℝ) : F t = (1 - t) • C + t • A := by
      ext i j; simp [F, B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]; ring
    have fp (t : ℝ) (ht : t ∈ Set.Icc 0 1) (i j) : 0 < F t i j := by
      rw [factor]; change 0 < (1 - t) * C i j + t * A i j
      by_cases z : t = 0
      · simpa [z] using cp i j
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (cp _ _).le)
          (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm z)) (p _ _))
    have ps (t : ℝ) (ht : t ∈ Set.Icc 0 1) : (F t).PosSemidef := by
      have c : C.PosSemidef := by simpa [pw] using cpow 1
      exact c.add (bd.smul ht.1)
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.map _ fun _ ↦ rfl) fun x ↦ ?_
    let g (t : ℝ) := q (pw (F t) r) x
    let derivM (t : ℝ) := r • (B ⊙ pw (F t) (r - 1))
    have derivative (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt g (q (derivM t) x) t := by
      apply HasDerivAt.fun_sum; intro i _; apply HasDerivAt.fun_sum; intro j _
      have affine : HasDerivAt (fun z : ℝ ↦ F z i j) (B i j) t := by
        change HasDerivAt (fun z : ℝ ↦ C i j + z * B i j) _ _
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (B i j)).const_add (C i j)
      have power := affine.rpow_const (p := r) (Or.inl (fp _ ht _ _).ne')
      have e := (power.const_mul (x i)).mul_const (x j)
      change HasDerivAt (fun y ↦ x i * (F y i j) ^ r * x j)
        (x i * (r * (B i j * (F t i j) ^ (r - 1))) * x j) t
      convert e using 1; ring
    have sign (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 ≤ q (derivM t) x := by
      let T := (F t).submatrix Fin.succ Fin.succ
      have hsub : (pw T (r - 1)).PosSemidef :=
        ih T ((ps t ht).submatrix _) (fun i j ↦ fp t ht _ _) _ (by linarith)
      let tail := (derivM t).submatrix Fin.succ Fin.succ
      have pt : tail.PosSemidef := ((bd.submatrix Fin.succ).hadamard hsub).smul hr0
      have row (i) : (derivM t) 0 i = 0 := by
        simp [derivM, B, Matrix.smul_apply, hadamard_apply, zr]
      have col (i) : (derivM t) i 0 = 0 := by
        simp [derivM, B, Matrix.smul_apply, hadamard_apply, zc]
      have drop : q (derivM t) x = q tail (x ∘ Fin.succ) := by
        rw [q, Fin.sum_univ_succ]; simp only [row, mul_zero, zero_mul, sum_const_zero, zero_add]
        apply sum_congr rfl; intro i _; rw [Fin.sum_univ_succ]; simp [col, tail, submatrix_apply]
      rw [drop, quad]; exact pt.dotProduct_mulVec_nonneg _
    have mono : MonotoneOn g (Set.Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht ↦ (derivative t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (derivative t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sign t (interior_subset ht))
    have grow := mono (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_le_one
    have start : F 0 = C := by simp [F]
    have stop : F 1 = A := by simp [F, B]
    change q (pw (F 0) r) x ≤ q (pw (F 1) r) x at grow; rw [start, stop] at grow
    rw [← quad]; exact ((quad _ _).symm ▸ (cpow r).dotProduct_mulVec_nonneg x).trans grow

end FitzGeraldHorn

open FitzGeraldHorn in
/-- **FitzGerald–Horn sufficiency for entrywise powers.** For an entrywise nonnegative real
positive semidefinite $n\times n$ matrix, entrywise exponentiation preserves positive
semidefiniteness whenever the exponent is a nonnegative integer, or is nonnegative and at
least $n-2$. Powers are scalar powers of the entries, with $0^0=1$.

Source: T. Jain, *Hadamard powers of rank two, doubly nonnegative matrices*, Adv. Oper.
Theory 5 (2020), 839–849, [DOI](https://doi.org/10.1007/s43036-020-00066-6),
[arXiv:2004.03909v1](https://arxiv.org/pdf/2004.03909v1), §1 pp. 1–2, attributing the
critical-exponent theorem to C. FitzGerald and R. Horn (not read). The empty and singleton cases
follow here directly. -/
theorem PosSemidef.entrywise_rpow_of_nat_or_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (entries : ∀ i j, 0 ≤ A i j) (r : ℝ)
    (hr : (∃ k : ℕ, r = k) ∨ (0 ≤ r ∧ (n : ℝ) - 2 ≤ r)) :
    (A.map (fun a ↦ a ^ r)).PosSemidef := by
  rcases hr with ⟨k, rfl⟩ | ⟨hp, cut⟩
  · exact integer A hA k
  cases n with
  | zero => rw [Subsingleton.elim (A.map (fun a ↦ a ^ r)) 0]; exact PosSemidef.zero
  | succ n =>
    let J : M (n + 1) := vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
    have pj : J.PosSemidef := outer_psd _
    let F (t : ℝ) := (A + t • J).map (fun a ↦ a ^ r)
    have lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (A.map (fun a ↦ a ^ r))) := by
      have c : Continuous F := continuous_matrix fun i j ↦ by
        dsimp [F]; apply (Real.continuous_rpow_const hp).comp; fun_prop
      simpa [F] using (c.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    apply isClosed_setOfPred_posSemidef.mem_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact positive n _ (hA.add (pj.smul (le_of_lt ht)))
      (fun i j ↦ by
        change 0 < A i j + t * (1 * 1)
        simpa using add_pos_of_nonneg_of_pos (entries i j) ht)
      r (by push_cast at cut; linarith)

end Matrix

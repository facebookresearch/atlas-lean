/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import MathlibExt.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Total unimodularity and equicoloring

To split rows, round the all-halves vector inside a box of integral linear constraints.
At an extreme point the tight rows span, so a nonsingular basis of tight rows gives an
integral solution. Conversely, sign the support of a row of cofactors. Parity forces its
signed sum to vanish off one column, and the adjugate identity bounds the determinant.
-/

namespace Matrix
namespace Equicoloring
open Set Finset Module Submodule Filter Topology

private def box {ι : Type*} {d : ℕ} (B : Matrix ι (Fin d) ℝ) (lo hi : ι → ℤ) :=
  {x | ∀ i, (lo i : ℝ) ≤ (B *ᵥ x) i ∧ (B *ᵥ x) i ≤ (hi i : ℝ)}

private def active {ι : Type*} {d : ℕ} (B : Matrix ι (Fin d) ℝ) (lo hi : ι → ℤ)
    (x : Fin d → ℝ) := {i // (B *ᵥ x) i = (lo i : ℝ) ∨ (B *ᵥ x) i = (hi i : ℝ)}

private lemma tight_span {ι : Type*} [Finite ι] {d : ℕ} (B : Matrix ι (Fin d) ℝ)
    (lo hi : ι → ℤ) {x : Fin d → ℝ} (hx : x ∈ (box B lo hi).extremePoints ℝ) :
    span ℝ (Set.range (fun i : active B lo hi x => B i.val)) = ⊤ := by
  classical
  obtain ⟨feas, ext⟩ := mem_extremePoints_iff_left.mp hx
  let W := span ℝ (Set.range (fun i : active B lo hi x => B i.val))
  by_contra ne
  obtain ⟨φ, hφ, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  let v (j : Fin d) := φ (Pi.basisFun ℝ (Fin d) j)
  have repr (r : Fin d → ℝ) : φ r = r ⬝ᵥ v := by
    have h := congrArg φ ((Pi.basisFun ℝ (Fin d)).sum_repr r)
    simpa only [v, dotProduct, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using h.symm
  have nonzero : v ≠ 0 := by
    intro e; apply hφ; apply LinearMap.ext; intro r; rw [repr, e, dotProduct_zero]; rfl
  have near : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ box B lo hi := by
    apply eventually_all.mpr; intro i
    have eval (t : ℝ) : (B *ᵥ (x + t • v)) i = (B *ᵥ x) i + t * (B *ᵥ v) i := by
      rw [mulVec_add, mulVec_smul]; rfl
    simp only [eval]
    by_cases tight : (B *ᵥ x) i = (lo i : ℝ) ∨ (B *ᵥ x) i = (hi i : ℝ)
    · have mem : B i ∈ W := subset_span ⟨⟨i, tight⟩, rfl⟩
      have zero : (B *ᵥ v) i = 0 := (repr (B i)).symm.trans (hker mem)
      simpa only [zero, mul_zero, add_zero, eventually_const] using feas i
    · have l := (feas i).1.lt_of_ne fun e => tight (.inl e.symm)
      have u := (feas i).2.lt_of_ne fun e => tight (.inr e)
      have lim : Tendsto (fun t : ℝ => (B *ᵥ x) i + t * (B *ᵥ v) i) (𝓝 0) (𝓝 ((B *ᵥ x) i)) := by
        simpa using (tendsto_const_nhds (x := (B *ᵥ x) i)).add
          ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ((B *ᵥ v) i))
      exact ((lim.eventually_const_lt l).and (lim.eventually_lt_const u)).mono
        fun t h => ⟨h.1.le, h.2.le⟩
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  obtain ⟨t, ht, plus, minus⟩ := (near.and (neg.eventually near)).exists_gt
  have sub : x - t • v ∈ box B lo hi := by simpa only [neg_smul, sub_eq_add_neg] using minus
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have mid := midpoint_mem_openSegment (𝕜 := ℝ) (x - t • v) (x + t • v)
  rw [midpoint_sub_add] at mid
  have e := ext _ sub _ plus mid
  exact nonzero ((smul_eq_zero.mp (sub_eq_self.mp e)).resolve_left ht.ne')

private lemma integral_point {ι : Type*} [Finite ι] {d : ℕ} (B : Matrix ι (Fin d) ℝ)
    (hB : B.IsTotallyUnimodular) (lo hi : ι → ℤ) (compact : IsCompact (box B lo hi))
    (hne : (box B lo hi).Nonempty) : ∃ z : Fin d → ℤ, (fun j => (z j : ℝ)) ∈ box B lo hi := by
  classical
  obtain ⟨x, hx⟩ := compact.extremePoints_nonempty hne
  let act (i : active B lo hi x) := B i.val
  obtain ⟨κ, a, _, sp, li⟩ := exists_linearIndependent' ℝ act
  have base : Basis κ ℝ (Fin d → ℝ) := Basis.mk li (by rw [sp]; exact (tight_span B lo hi hx).ge)
  let e := (Pi.basisFun ℝ (Fin d)).indexEquiv base
  let rows (j : Fin d) := (a (e j)).val
  let C := B.submatrix rows id
  have ind : LinearIndependent ℝ C.row := li.comp e e.injective
  have unit : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det C).mp (linearIndependent_row_iff_isUnit.mp ind)
  have rhs (j : Fin d) : ∃ b : ℤ, (C *ᵥ x) j = b := by
    rcases (a (e j)).property with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  choose b hb using rhs
  obtain ⟨z, hz⟩ := (hB.submatrix rows id).exists_int_vec unit.ne_zero b (funext hb)
  exact ⟨z, (funext hz) ▸ extremePoints_subset hx⟩

private lemma cast_tu {m n} {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) :
    (A.map (Int.cast : ℤ → ℝ)).IsTotallyUnimodular := by
  intro k f g hf hg; obtain ⟨s, hs⟩ := hA k f g hf hg
  exact ⟨s, (SignType.intCast_cast s).symm.trans
    ((congrArg (Int.cast : ℤ → ℝ) hs).trans (Int.cast_det _))⟩

private abbrev unitSign (x : ℤ) := x = -1 ∨ x = 1
private abbrev small (x : ℤ) := -1 ≤ x ∧ x ≤ 1
private abbrev RowSign {m n : Type*} (A : Matrix m n ℤ) := ∀ R : Finset m, ∃ s : R → ℤ,
  (∀ i, unitSign (s i)) ∧ ∀ j, small (∑ i : R, s i * A i j)

private lemma sign_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.IsTotallyUnimodular) :
    RowSign A := by
  classical
  intro R
  let d := Fintype.card R
  let e : Fin d ≃ R := (Fintype.equivFin R).symm
  let C := (A.submatrix (fun k => (e k).val) id).transpose
  let B : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ := (C.map (Int.cast : ℤ → ℝ)).fromRows 1
  have tu : B.IsTotallyUnimodular := (cast_tu (hA.submatrix _ _).transpose).fromRows_one
  let half (_ : Fin d) : ℝ := 1 / 2
  let y := B *ᵥ half
  let lo i := ⌊y i⌋; let hi i := ⌈y i⌉
  have inBox : half ∈ box B lo hi := fun i => ⟨Int.floor_le _, Int.le_ceil _⟩
  have coord (x : Fin d → ℝ) (k : Fin d) : (B *ᵥ x) (.inr k) = x k := by
    simp [B, fromRows_mulVec]
  have bounds (x) (hx : x ∈ box B lo hi) (k : Fin d) : 0 ≤ x k ∧ x k ≤ 1 := by
    have h := hx (.inr k)
    have h0 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have h1 : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
    simpa only [lo, hi, y, coord, half, h0, h1, Int.cast_zero, Int.cast_one] using h
  have closed : IsClosed (box B lo hi) := by
    change IsClosed {x | ∀ i, _}
    simp only [Set.ofPred_forall]; apply isClosed_iInter; intro i
    have ct : Continuous (fun x : Fin d → ℝ => (B *ᵥ x) i) := by unfold mulVec dotProduct; fun_prop
    exact (isClosed_le continuous_const ct).inter (isClosed_le ct continuous_const)
  have comp : IsCompact (box B lo hi) :=
    (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset closed
      (fun x hx => ⟨fun k => (bounds x hx k).1, fun k => (bounds x hx k).2⟩)
  obtain ⟨z, hz⟩ := integral_point B tu lo hi comp ⟨half, inBox⟩
  refine ⟨fun i => 2 * z (e.symm i) - 1, fun i => ?_, fun j => ?_⟩
  · have b := bounds _ hz (e.symm i)
    have h : 0 ≤ z (e.symm i) ∧ z (e.symm i) ≤ 1 := by exact_mod_cast b
    change 2 * z (e.symm i) - 1 = -1 ∨ 2 * z (e.symm i) - 1 = 1; omega
  · let a : Fin d → ℤ := fun k => A (e k) j
    have eval (x : Fin d → ℝ) : (B *ᵥ x) (.inl j) = ∑ k, (a k : ℝ) * x k := rfl
    have h := hz (.inl j)
    have hy : y (.inl j) = (∑ k, (a k : ℝ)) / 2 := by
      change (B *ᵥ half) (.inl j) = _
      rw [eval, div_eq_mul_inv, Finset.sum_mul]; simp only [half, one_div]
    have hsum : (∑ k, ((2 * (z k : ℝ) - 1) * (a k : ℝ))) =
        2 * (∑ k, (a k : ℝ) * (z k : ℝ)) - ∑ k, (a k : ℝ) := by
      rw [Finset.mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro k _; ring
    have L := Int.lt_floor_add_one (y (.inl j)); have U := Int.ceil_lt_add_one (y (.inl j))
    change (⌊y (.inl j)⌋ : ℝ) ≤ _ ∧ _ ≤ (⌈y (.inl j)⌉ : ℝ) at h
    rw [eval] at h
    have l : -(2 : ℝ) < ∑ k, ((2 * (z k : ℝ) - 1) * (a k : ℝ)) := by rw [hsum]; linarith
    have u : (∑ k, ((2 * (z k : ℝ) - 1) * (a k : ℝ))) < 2 := by rw [hsum]; linarith
    have el : -2 < ∑ k, ((2 * z k - 1) * a k) := by exact_mod_cast l
    have eu : (∑ k, ((2 * z k - 1) * a k)) < 2 := by exact_mod_cast u
    rw [← e.sum_comp (fun i : R => (2 * z (e.symm i) - 1) * A i j)]
    simp only [Equiv.symm_apply_apply]; change small (∑ k, (2 * z k - 1) * a k); omega


private lemma sub_sign {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (h : RowSign A)
    (f : Fin k → Fin m) (g : Fin k → Fin n) (hf : Function.Injective f) :
    RowSign (A.submatrix f g) := by
  classical
  intro R
  let e := Finset.equivMap (⟨f, hf⟩ : Fin k ↪ Fin m) R
  obtain ⟨s, hs, hj⟩ := h (R.map ⟨f, hf⟩)
  refine ⟨s ∘ e, fun i => hs _, fun j => ?_⟩
  have transport (i : R) : (e i).val = f i.val := rfl
  simpa only [← e.sum_comp (fun i => s i * A i.val (g j)), transport,
    Function.comp_apply, submatrix_apply] using hj (g j)

private lemma from_small {a : ℤ} (h : small a) : a ∈ Set.range SignType.cast := by
  rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with e | e | e
  · exact ⟨-1, by simp [e]⟩
  · exact ⟨0, by simp [e]⟩
  · exact ⟨1, by simp [e]⟩

-- Sign the support of one cofactor row. Modulo two this signed row has not changed.
private lemma det_step {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (sign : RowSign B)
    (minors : ∀ i j,
      (B.submatrix (Fin.succAbove i) (Fin.succAbove j)).det ∈ Set.range SignType.cast) :
    B.det ∈ Set.range SignType.cast := by
  classical
  let v := B.adjugate 0
  have bound (i) : small (v i) := by
    obtain ⟨s, hs⟩ := minors i 0
    change small (B.adjugate 0 i); rw [adjugate_fin_succ_eq_det_submatrix, ← hs]
    rcases neg_one_pow_eq_or ℤ (i.val + (0 : Fin (k + 1)).val) with e | e <;> rw [e] <;>
      cases s <;> decide
  have cofactor (j) : (v ᵥ* B) j = if j = 0 then B.det else 0 := by
    change (B.adjugate * B) 0 j = _; rw [adjugate_mul]; change B.det * ((1 : Matrix _ _ ℤ) 0 j) = _
    rw [Matrix.one_apply]; by_cases h : j = 0 <;> simp [h, Ne.symm]
  by_cases hz : ∀ i, v i = 0
  · exact ⟨0, by have h := cofactor 0; simp [vecMul, dotProduct, hz] at h; simp [← h]⟩
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  let S := univ.filter (fun j => v j ≠ 0)
  obtain ⟨s, hs, hb⟩ := sign S
  let w (j) : ℤ := if h : j ∈ S then s ⟨j, h⟩ else 0
  have signed (j) (h : v j ≠ 0) : unitSign (w j) := by
    have mem : j ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩; simpa [w, mem] using hs ⟨j, mem⟩
  have outside (j) (h : j ∉ S) : w j = 0 := by simp [w, h]
  have wb (j) : small ((w ᵥ* B) j) := by
    change small (∑ a, w a * B a j)
    rw [← Finset.sum_subset (s₁ := S) (subset_univ _) (fun a _ ha => by simp [outside _ ha]),
      ← sum_coe_sort S (fun a => w a * B a j)]
    simpa only [w, dite_eq_left (Subtype.prop _)] using hb j
  have equalParity (j) : (w ᵥ* B) j ≡ (v ᵥ* B) j [ZMOD 2] := by
    change (∑ i, w i * B i j) ≡ (∑ i, v i * B i j) [ZMOD 2]
    apply Int.ModEq.sum; intro a _; apply Int.ModEq.mul_right
    by_cases z : v a = 0
    · have off : a ∉ S := by simp [S, z]
      rw [outside a off, z]
    · have := bound a; have := signed a z; change w a % 2 = v a % 2; omega
  have vanish (j) (hj : j ≠ 0) : (w ᵥ* B) j = 0 := by
    have h := equalParity j; rw [cofactor, ite_eq_right hj] at h
    change (w ᵥ* B) j % 2 = 0 % 2 at h; have := wb j; omega
  have relation : B.det * w i = (w ᵥ* B) 0 * v i := by
    have e := congrFun (vecMul_vecMul w B B.adjugate) i
    rw [mul_adjugate, vecMul_smul, vecMul_one] at e
    change (∑ j, (w ᵥ* B) j * B.adjugate j i) = B.det * w i at e
    rw [Fintype.sum_eq_single 0 (fun j hj => by rw [vanish j hj, zero_mul])] at e
    exact e.symm
  apply from_small
  have wi := signed i hi; have vi := bound i; have wB := wb 0
  rcases wi with e | e <;> rw [e] at relation <;>
    rcases (by omega : v i = -1 ∨ v i = 1) with e' | e' <;> rw [e'] at relation <;>
    simp only [mul_one, mul_neg_one] at relation <;> omega

private theorem tu_of_sign {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (sign : RowSign A) :
    A.IsTotallyUnimodular := by
  intro k; induction k with
  | zero => intro f g _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    apply det_step (A.submatrix f g) (sub_sign sign f g hf)
    intro i j; rw [submatrix_submatrix]
    exact ih _ _ (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)

private lemma row_criterion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.IsTotallyUnimodular ↔ ∀ R : Finset (Fin m), ∃ s : R → ℤ,
      (∀ i : R, s i ∈ ({-1, 1} : Set ℤ)) ∧
        ∀ j : Fin n, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ) := by
  have H : A.IsTotallyUnimodular ↔ RowSign A := ⟨sign_rows, tu_of_sign⟩
  have mem (a : ℤ) : small a ↔ a ∈ ({-1, 0, 1} : Set ℤ) := by simp [small]; omega
  simpa only [RowSign, unitSign, mem, Set.mem_insert_iff, Set.mem_singleton_iff] using H

end Equicoloring

/-- **Ghouila–Houri equicoloring criterion.** For an integer matrix, total unimodularity,
row equicoloring, and column equicoloring are equivalent. Each subset admits a signing
by `{-1, 1}` whose signed sums lie in `{-1, 0, 1}` simultaneously for all columns or rows,
respectively. Zero dimensions and empty subsets are included.

Source: A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*,
Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences 254 (1962), 1192–1194
(not read; unverified). See V. Kaibel, *Basic Polyhedral Theory*, Theorem 29, p. 11,
<https://arxiv.org/pdf/1001.2161#page=11>.
See also A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 19,
https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326,
and M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*,
Graduate Texts in Mathematics 271, Springer, 2014, Chapter 4,
https://doi.org/10.1007/978-3-319-11008-0. -/
public theorem isTotallyUnimodular_iff_equicoloring (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.IsTotallyUnimodular ↔
      ∀ R : Finset (Fin m), ∃ s : R → ℤ,
        (∀ i : R, s i ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ j : Fin n, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (A.IsTotallyUnimodular ↔
      ∀ K : Finset (Fin n), ∃ t : K → ℤ,
        (∀ j : K, t j ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ i : Fin m, (∑ j : K, A i j * t j) ∈ ({-1, 0, 1} : Set ℤ)) := by
  refine ⟨Equicoloring.row_criterion A,?_⟩
  simpa only [transpose_isTotallyUnimodular_iff,transpose_apply,mul_comm] using
    Equicoloring.row_criterion A.transpose

end Matrix

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Guo's perturbation theorem for nonnegative realizations

A positive diagonal similarity gives a constant-row-sum realization in the positive case;
compactness recovers the reducible case without assuming a strictly positive Perron vector.
Two extremal coordinates then supply the perturbation. An intermediate rank-one shift keeps
the argument valid even when the two marked eigenvalues coincide.
-/

public section

namespace Matrix
namespace NonnegativeRealization

open Polynomial Finset Filter Set
open scoped Topology

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private noncomputable abbrev lin (r : ℝ) : ℝ[X] := X - C r

private lemma eigen {n : ℕ} {A : M n} {r : ℝ} (h : A.charpoly.IsRoot r) :
    ∃ v ≠ (0 : Fin n → ℝ), A *ᵥ v = r • v := by
  rw [IsRoot.def, eval_charpoly] at h
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v, hv, ?_⟩
  simpa [sub_mulVec, scalar_apply, mulVec_diagonal, sub_eq_zero, eq_comm] using he

private lemma row_bound {n : ℕ} [Nonempty (Fin n)] {A : M n} (nn : ∀ i j, 0 ≤ A i j)
    {r U : ℝ} {v : Fin n → ℝ} (hv : v ≠ 0) (he : A *ᵥ v = r • v)
    (hb : ∀ i, ∑ j, A i j ≤ U) : |r| ≤ U := by
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j ↦ |v j|) univ_nonempty
  have pos : 0 < |v i| := by
    by_contra! h; apply hv; funext j
    exact abs_nonpos_iff.mp ((hi j (mem_univ _)).trans h)
  apply le_of_mul_le_mul_right _ pos
  calc
    |r| * |v i| = |(A *ᵥ v) i| := by rw [he]; exact (abs_mul ..).symm
    _ ≤ ∑ j, |A i j * v j| := by
      change |∑ j, A i j * v j| ≤ _; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, A i j * |v i| := by
      apply sum_le_sum; intro j _; rw [abs_mul, abs_of_nonneg (nn _ _)]
      exact mul_le_mul_of_nonneg_left (hi _ (mem_univ _)) (nn _ _)
    _ ≤ U * |v i| := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

private lemma normalize_pos {n : ℕ} [Nonempty (Fin n)] (A : M n) (pos : ∀ i j, 0 < A i j)
    (U : ℝ) (hb : ∀ i, ∑ j, A i j ≤ U) : ∃ B : M n,
    (∀ i j, B i j ∈ Set.Icc 0 U) ∧ B.charpoly = A.charpoly ∧ ∀ i j, ∑ k, B i k = ∑ k, B j k := by
  obtain ⟨r, v, _, vp, he, _⟩ := (MetaMathlibExt.Matrix.isIrreducible_of_pos pos).perron_frobenius
  let B := diagonal (fun i ↦ (v i)⁻¹) * A * diagonal v
  have ent (i j) : B i j = (v i)⁻¹ * A i j * v j := by simp [B, diagonal_mul, mul_diagonal]
  have row (i) : ∑ j, B i j = r := by
    have e := congrFun he i; change ∑ j, A i j * v j = r * v i at e
    simp_rw [ent, mul_assoc]; rw [← mul_sum, e]; field_simp [(vp i).ne']
  have nz : v ≠ 0 := by intro e; have := vp (Classical.arbitrary _); simp [e] at this
  have lim := (le_abs_self r).trans (row_bound (fun i j ↦ (pos i j).le) nz he hb)
  have nn (i j) : 0 ≤ B i j := by
    rw [ent]; exact mul_nonneg (mul_nonneg (inv_pos.mpr (vp i)).le (pos i j).le) (vp j).le
  refine ⟨B, fun i j ↦ ⟨nn i j, ?_⟩, ?_, fun i j ↦ (row i).trans (row j).symm⟩
  · apply le_trans (single_le_sum (f := fun k ↦ B i k) (fun k _ ↦ nn i k) (mem_univ j))
    rw [row]; exact lim
  · rw [show B = _ from rfl, charpoly_mul_comm, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    have e : (fun i ↦ v i * (v i)⁻¹) = (1 : Fin n → ℝ) := funext fun i ↦ mul_inv_cancel₀ (vp i).ne'
    rw [e]
    change ((diagonal (fun _ ↦ (1 : ℝ))) * A).charpoly = _; rw [diagonal_one, Matrix.one_mul]

-- Constant row sums are a property of a realization, not of every matrix similar to the
-- original. In particular a defective peripheral eigenvalue need not remain defective.
private lemma normalize {n : ℕ} (A : M (n + 2)) (nn : ∀ i j, 0 ≤ A i j) :
    ∃ B : M (n + 2), (∀ i j, 0 ≤ B i j) ∧ B.charpoly = A.charpoly ∧
      ∀ i, ∑ j, B i j = ∑ j, B 0 j := by
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let V (k : ℕ) : M (n + 2) := of fun i j ↦ A i j + e k
  let U := ∑ i, ∑ j, (A i j + 1)
  have ep (k) : 0 < e k := by dsimp [e]; positivity
  have top (k : ℕ) : e k ≤ 1 :=
    (div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have bounds (k i) : ∑ j, V k i j ≤ U := by
    apply le_trans (sum_le_sum (g := fun j ↦ A i j + 1) fun j _ ↦ by
      change A i j + e k ≤ _; linarith [top k])
    exact single_le_sum (f := fun i ↦ ∑ j, (A i j + 1))
      (fun i _ ↦ sum_nonneg fun j _ ↦ by linarith [nn i j]) (mem_univ i)
  choose B hbox ch rows using fun k ↦
    normalize_pos (V k) (fun i j ↦ add_pos_of_nonneg_of_pos (nn _ _) (ep k)) U (bounds k)
  let : FirstCountableTopology (M (n + 2)) :=
    inferInstanceAs (FirstCountableTopology (Fin (n + 2) → Fin (n + 2) → ℝ))
  obtain ⟨P, hp, σ, mono, lim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U)).matrix.tendsto_subseq
    (x := B) (fun k ↦ hbox k)
  have vlim : Tendsto V atTop (𝓝 A) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    simpa [V, e] using (tendsto_const_nhds (x := A i j)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have evalcont (z : ℝ) : Continuous fun D : M (n + 2) ↦ D.charpoly.eval z := by
    simp_rw [eval_charpoly]; fun_prop
  refine ⟨P, fun i j ↦ (hp i j).1, Polynomial.funext fun z ↦ ?_, fun i ↦ ?_⟩
  · apply tendsto_nhds_unique ((evalcont z).continuousAt.tendsto.comp lim)
    have h := (evalcont z).continuousAt.tendsto.comp (vlim.comp mono.tendsto_atTop)
    exact h.congr fun k ↦ congrArg (Polynomial.eval z) (ch (σ k)).symm
  · have c (i) : Continuous fun D : M (n + 2) ↦ ∑ j, D i j := by fun_prop
    apply tendsto_nhds_unique ((c i).continuousAt.tendsto.comp lim)
    exact ((c 0).continuousAt.tendsto.comp lim).congr fun k ↦ rows _ _ _ |>.symm

-- Brauer's rank-one shift in characteristic-polynomial form. Away from z=r the pencil
-- factors on the right by I - uvᵀ/(z-r), whose determinant is scalar.
private lemma shift {n : ℕ} {A : M n} {u : Fin n → ℝ} {r : ℝ} (v : Fin n → ℝ)
    (he : A *ᵥ u = r • u) (p : ℝ[X]) (hc : A.charpoly = lin r * p) :
    (A + vecMulVec u v).charpoly = lin (r + v ⬝ᵥ u) * p := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton r).infinite_compl.mono; intro z hz
  have nz : z - r ≠ 0 := sub_ne_zero.mpr hz
  let D := Matrix.scalar (Fin n) z - A
  have act : D *ᵥ u = (z - r) • u := by
    simp only [D, sub_mulVec, scalar_apply, he]; ext i; simp; ring
  let y := (-(z - r)⁻¹) • u
  have fac : Matrix.scalar (Fin n) z - (A + vecMulVec u v) = D * (1 + vecMulVec y v) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec]
    have dy : D *ᵥ y = -u := by rw [show y = _ from rfl, mulVec_smul, act, smul_smul]; simp [nz]
    rw [dy]; ext i j; simp [D, vecMulVec_apply]; ring
  have det : (1 + vecMulVec y v).det = 1 + v ⬝ᵥ y := by
    rw [vecMulVec_eq (ι := Unit)]; exact det_one_add_replicateCol_mul_replicateRow ..
  have e : D.det = (z - r) * p.eval z := by rw [← A.eval_charpoly z, hc]; simp [lin]
  change (A + vecMulVec u v).charpoly.eval z = _
  rw [eval_charpoly, fac, det_mul, e, det]; simp [lin, y, dotProduct_smul]; field_simp; ring


private lemma perturb {n : ℕ} (A : M (n + 2)) (nn : ∀ i j, 0 ≤ A i j)
    (r l t : ℝ) (ht : 0 ≤ t) (hl : l ≤ r) (p : ℝ[X])
    (ch : A.charpoly = lin r * lin l * p) (rows : ∀ i, ∑ j, A i j = r) (plus : Bool) :
    ∃ B : M (n + 2), (∀ i j, 0 ≤ B i j) ∧
      B.charpoly = lin (r + t) * lin (l + if plus then t else -t) * p := by
  classical
  let u : Fin (n + 2) → ℝ := fun _ ↦ 1
  let e (j : Fin (n + 2)) : Fin (n + 2) → ℝ := Pi.single j 1
  have eu (j) : e j ⬝ᵥ u = 1 := single_one_dotProduct ..
  have Au : A *ᵥ u = r • u := by ext i; simpa [mulVec, dotProduct, u] using rows i
  let H := A + vecMulVec u (e 0)
  have hch : H.charpoly = lin (r + 1) * (lin l * p) := by
    simpa only [eu] using shift (e 0) Au (lin l * p) (by simpa [mul_assoc] using ch)
  have Hrow : H *ᵥ u = (r + 1) • u := by
    rw [show H = _ from rfl, add_mulVec, Au, vecMulVec_mulVec, eu]; ext i; simp [u]
  have root : H.charpoly.IsRoot l := by rw [hch]; simp [IsRoot, lin]
  obtain ⟨v, vn, Hv⟩ := eigen root
  obtain ⟨a, _, hi⟩ := univ.exists_max_image v univ_nonempty
  obtain ⟨b, _, lo⟩ := univ.exists_min_image v univ_nonempty
  have gap : v b < v a := by
    by_contra! bad
    have const : v = v a • u := by
      ext i; change v i = v a * 1; rw [mul_one]
      exact le_antisymm (hi _ (mem_univ _)) (bad.trans (lo _ (mem_univ _)))
    have nz : v a ≠ 0 := by intro h; exact vn (const.trans (by rw [h, zero_smul]))
    rw [const, mulVec_smul, Hrow, smul_smul, smul_smul] at Hv
    have h := congrFun Hv a; change (v a * (r + 1)) * 1 = (l * v a) * 1 at h
    have := (mul_left_cancel₀ nz (show v a * (r + 1) = v a * l by linarith [mul_comm l (v a)]))
    linarith
  let h := if plus then a else b
  let k := if plus then b else a
  let c := t / (v a - v b)
  let g := c • (e h - e k)
  let f := t • e k - v b • g
  have gu : g ⬝ᵥ u = 0 := by simp [g, smul_dotProduct, sub_dotProduct, eu]
  have fu : f ⬝ᵥ u = t := by simp [f, smul_dotProduct, sub_dotProduct, gu, eu]
  have gv : g ⬝ᵥ v = if plus then t else -t := by
    simp only [g, smul_dotProduct, sub_dotProduct, e, single_one_dotProduct, smul_eq_mul]
    cases plus
    · dsimp [h, k, c]; field_simp [sub_ne_zero.mpr gap.ne']; ring
    · dsimp [h, k, c]; field_simp [sub_ne_zero.mpr gap.ne']
  let J := H + vecMulVec v g
  have jch : J.charpoly = lin (l + if plus then t else -t) * (lin (r + 1) * p) := by
    have he : H.charpoly = lin l * (lin (r + 1) * p) := by rw [hch]; ring
    simpa only [gv] using shift g Hv _ he
  have Ju : J *ᵥ u = (r + 1) • u := by
    rw [show J = _ from rfl, add_mulVec, Hrow, vecMulVec_mulVec, gu]; simp
  let B := J + vecMulVec u (f - e 0)
  refine ⟨B, ?_, ?_⟩
  · intro i j
    have ep (idx : Fin (n + 2)) : 0 ≤ e idx j := by
      by_cases hj : j = idx <;> simp [e, hj]
    have ge : 0 ≤ c := div_nonneg ht (sub_nonneg.mpr gap.le)
    have ct : c * (v a - v b) = t := div_mul_cancel₀ _ (sub_ne_zero.mpr gap.ne')
    have id : B i j = A i j + c * (v i - v b) * e h j + c * (v a - v i) * e k j := by
      change A i j + 1 * e 0 j + v i * (c * (e h j - e k j)) +
        1 * ((t * e k j - v b * (c * (e h j - e k j))) - e 0 j) = _
      linear_combination e k j * ct.symm
    rw [id]
    exact add_nonneg (add_nonneg (nn _ _)
      (mul_nonneg (mul_nonneg ge (sub_nonneg.mpr (lo _ (mem_univ _)))) (ep _)))
      (mul_nonneg (mul_nonneg ge (sub_nonneg.mpr (hi _ (mem_univ _)))) (ep _))
  · have he : J.charpoly = lin (r + 1) * (lin (l + if plus then t else -t) * p) := by
      rw [jch]; ring
    have fsum : (r + 1) + (f - e 0) ⬝ᵥ u = r + t := by rw [sub_dotProduct, fu, eu]; ring
    simpa only [fsum, mul_assoc] using shift (f - e 0) Ju _ he

end NonnegativeRealization

open scoped NNReal ENNReal in
open NonnegativeRealization Polynomial Finset in
/-- **Guo's two-eigenvalue perturbation theorem.** Suppose a nonnegative real matrix realizes
one occurrence each of its Perron root $r$ and a real eigenvalue $l$, together with a multiset
$L$ of complex eigenvalues. Here $r$ is the spectral radius over $\mathbb C$. For $t\ge0$,
both multisets $\{r+t,l\pm t\}\uplus L$ have nonnegative real realizations. Multiplicities
are algebraic, including if $r=l$; the unmarked multiset is conjugation-invariant because
the input matrix and both marked roots are real.

Source: stated in A. I. Julio and R. L. Soto, *The role of certain Brauer and Rado results
in the nonnegative inverse spectral problems*, Electron. J. Linear Algebra 36 (2020),
484–502, [DOI](https://doi.org/10.13001/ela.2020.4935), read in
[arXiv:2003.08722v1](https://arxiv.org/pdf/2003.08722v1), §3 Theorem 3.1 and proof,
pp. 7–8, attributing the positive-perturbation theorem to W. Guo [11, Theorem 3.1]
(not read). The zero-perturbation case follows directly. -/
theorem exists_nonnegative_guo_perturbation {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (nn : ∀ i j, 0 ≤ A i j) (r : ℝ≥0) (l : ℝ) (L : Multiset ℂ)
    (perron : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) = (r : ℝ≥0∞))
    (spectrum_eq : (A.map (algebraMap ℝ ℂ)).charpoly =
      (X - C (r : ℂ)) * (X - C (l : ℂ)) * (L.map (fun z ↦ X - C z)).prod)
    (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : s = t ∨ s = -t) :
    ∃ B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, (∀ i j, 0 ≤ B i j) ∧
      (B.map (algebraMap ℝ ℂ)).charpoly =
        (X - C ((r : ℂ) + (t : ℂ))) * (X - C ((l : ℂ) + (s : ℂ))) *
          (L.map (fun z ↦ X - C z)).prod := by
  let φ := algebraMap ℝ ℂ
  let f := lin (r : ℝ) * lin l
  let p := A.charpoly /ₘ f
  let tail := (L.map (fun z ↦ X - C z)).prod
  have mon : f.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have cm : A.charpoly.map φ = f.map φ * tail := by
    rw [charpoly_map] at spectrum_eq; simpa [f, lin, φ, tail] using spectrum_eq
  have pm : p.map φ = tail := by
    rw [show p = _ from rfl, map_divByMonic φ mon, cm, mul_divByMonic_cancel_left _ (mon.map φ)]
  have ch : A.charpoly = lin (r : ℝ) * lin l * p := by
    apply Polynomial.map_injective φ Complex.ofReal_injective
    change A.charpoly.map φ = (f * p).map φ; rw [Polynomial.map_mul, pm, cm]
  obtain ⟨B, bn, same, rows⟩ := normalize A nn
  let c := ∑ j, B 0 j
  have rowc : B *ᵥ (fun _ ↦ (1 : ℝ)) = c • (fun _ ↦ (1 : ℝ)) := by
    ext i; simpa [mulVec, dotProduct, c] using rows i
  have cc : A.charpoly.IsRoot c := by
    rw [← same, IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨fun _ ↦ 1, fun eq ↦ one_ne_zero (congrFun eq (0 : Fin (n + 2))), ?_⟩
    rw [sub_mulVec, rowc]; ext i; simp [scalar_apply]
  have upper (z : ℝ) (root : A.charpoly.IsRoot z) : z ≤ r := by
    have mem : (z : ℂ) ∈ spectrum ℂ (A.map φ) := mem_spectrum_iff_isRoot_charpoly.mpr <| by
      rw [charpoly_map]; exact root.map φ
    have b : (‖(z : ℂ)‖₊ : ℝ≥0∞) ≤ r := by
      rw [← perron, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (A.map φ)) ↦ (‖k‖₊ : ℝ≥0∞)) (z : ℂ) mem
    have b' : ‖(z : ℂ)‖₊ ≤ r := by exact_mod_cast b
    exact (le_abs_self z).trans (by simpa using (show (‖(z : ℂ)‖ : ℝ) ≤ r by exact_mod_cast b'))
  have lr : l ≤ r := upper l (by simp [IsRoot, ch, lin])
  have rc : (r : ℝ) = c := by
    obtain ⟨u, hu, eq⟩ := eigen (A := B) (r := (r : ℝ)) (by simp [IsRoot, same, ch, lin])
    exact le_antisymm ((le_abs_self _).trans (row_bound bn hu eq (fun i ↦ (rows i).le)))
      (upper _ cc)
  let plus : Bool := decide (s = t)
  have choice : (if plus then t else -t) = s := by rcases hs with e | e <;> simp_all [plus]
  obtain ⟨P, pn, pp⟩ := perturb B bn r l t ht lr p (same.trans ch)
    (fun i ↦ (rows i).trans rc.symm) plus
  refine ⟨P, pn, ?_⟩; rw [charpoly_map, pp, choice]
  change ((lin ((r : ℝ) + t) * lin (l + s) * p).map φ) = _
  simp [lin, Polynomial.map_mul, pm, tail, φ]

end Matrix

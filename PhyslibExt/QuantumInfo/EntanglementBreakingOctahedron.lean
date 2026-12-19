/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The octahedron of unital entanglement-breaking qubit channels

A unital qubit channel diagonal in the Pauli basis breaks entanglement exactly when the sum of
the absolute values of its three scalings is at most one.

## i. Overview

Entanglement breaking is stated for the identity channel on an arbitrary finite reference. The
output is separable in Physlib's sense, a finite convex combination of product density states.

## ii. Key results

`CPTPMap.ruskai_octahedron` characterizes the admissible scalings. `CPTPMap.ruskai_measure_prepare`
gives a concrete POVM and preparation formula throughout the octahedron, including its boundary.

## iii. Table of contents

* A. Entanglement breaking and finite product mixtures
* B. A mixture of signed Pauli-axis measurements
* C. A separability test on the output of a Bell pair
* D. The measurement formula and the octahedron criterion

## iv. References

M. B. Ruskai, *Qubit Entanglement Breaking Channels*, Reviews in Mathematical Physics 15
(2003), 643–662, https://doi.org/10.1142/S0129055X03001710, read in arXiv:quant-ph/0302032v3,
Theorem 4, p. 4, and Theorem 8, p. 12. Ruskai credits the general measure-and-prepare
equivalence to M. Horodecki, P. Shor and M. B. Ruskai [11]; [11] was not consulted here.
-/

@[expose] public section
noncomputable section

open Matrix HermitianMat Complex PauliMatrix
open scoped Kronecker Matrix ComplexOrder

namespace CPTPMap

/-! ## A. Entanglement breaking and finite product mixtures -/

variable {d e k r : Type*} [Fintype d] [Fintype e] [Fintype k] [Fintype r]
variable [DecidableEq d] [DecidableEq e] [DecidableEq r]

private abbrev H (α : Type*) := HermitianMat α ℂ

private abbrev Q := Fin 2

/-- **Entanglement-breaking channel.** A channel breaks entanglement if, for every finite
reference system and every joint density state, applying the identity to the reference and the
channel to the other system gives a finite convex combination of product states.

Source: M. B. Ruskai, *Qubit Entanglement Breaking Channels*, Reviews in Mathematical Physics
15 (2003), 643–662, [DOI](https://doi.org/10.1142/S0129055X03001710), read in
[arXiv:quant-ph/0302032v3, §1, p. 2](https://arxiv.org/pdf/quant-ph/0302032v3#page=2).
Ruskai cites the earlier study by Horodecki, Shor and Ruskai [11], not consulted here. -/
def BreaksEntanglement (F : CPTPMap d e) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : MState (n × d)),
    ((CPTPMap.prod (CPTPMap.id (dIn := n)) F) ρ).IsSeparable

private lemma regroup {f : k → MState r × MState d} {w : k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {ρ : MState (r × d)} (h : ρ.M = ∑ i, w i • (f i).1.M.kronecker (f i).2.M) :
    ρ.IsSeparable := by
  classical
  let S := Finset.univ.image f
  let g (a : S) := ∑ i, if f i = a.val then w i else 0
  have hg (a : S) : 0 ≤ g a := Finset.sum_nonneg (fun i _ ↦ by split <;> simp [hw])
  have inside (i : k) : ∃ a : S, f i = a.val :=
    ⟨⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩
  have hg1 : ∑ a, g a = 1 := by
    unfold g; rw [Finset.sum_comm, ← hs]; apply Finset.sum_congr rfl; intro i _
    obtain ⟨a, ha⟩ := inside i
    simp only [ha, ← Subtype.ext_iff]; simp
  refine ⟨S, ProbDistribution.mk' g hg hg1, ?_⟩
  rw [h]; change _ = ∑ a : S, g a • (a.val.1.M.kronecker a.val.2.M)
  simp_rw [g, Finset.sum_smul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  obtain ⟨a, ha⟩ := inside i
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b _ hba; have : f i ≠ b.val := by rw [ha]; exact fun he ↦ hba (Subtype.ext he.symm)
    simp [this]
  · simp

private lemma normal {B : H r} (hB : 0 ≤ B) (fallback : MState r) :
    ∃ τ : MState r, B = B.trace • τ.M := by
  by_cases h : B = 0
  · exact ⟨fallback, by simp [h]⟩
  have hp : 0 < B.trace := HermitianMat.trace_pos (lt_of_le_of_ne hB (Ne.symm h))
  let τ : MState r := ⟨B.trace⁻¹ • B, smul_nonneg (inv_nonneg.mpr hp.le) hB,
    by rw [HermitianMat.trace_smul, inv_mul_cancel₀ hp.ne']⟩
  exact ⟨τ, by change _ = B.trace • B.trace⁻¹ • B; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]⟩

private lemma sep_sum {ρ : MState (r × d)} (B : k → H r) (R : k → MState d) (hB : ∀ i, 0 ≤ B i)
    (he : ρ.M = ∑ i, (B i).kronecker (R i).M) : ρ.IsSeparable := by
  classical
  choose τ ht using fun i ↦ normal (hB i) ρ.traceRight
  have hw : ∑ i, (B i).trace = 1 := by
    have h := congrArg HermitianMat.trace he
    simpa [HermitianMat.trace_sum, HermitianMat.trace_kronecker] using h.symm
  apply regroup (f := fun i ↦ (τ i, R i)) (w := fun i ↦ (B i).trace)
    (fun i ↦ trace_nonneg (hB i)) hw
  rw [he]; apply Finset.sum_congr rfl; intro i _; nth_rw 1 [ht i]; apply Subtype.ext
  change ((B i).trace • (τ i).M.mat) ⊗ₖ (R i).M.mat = (B i).trace • ((τ i).M.mat ⊗ₖ (R i).M.mat)
  rw [Matrix.smul_kronecker]

private def slice (ρ : MState (r × d)) (u : d → ℂ) : H r :=
  ρ.M.conj (Matrix.of fun i (p : r × d) ↦ if i = p.1 then star (u p.2) else 0)

private lemma slice_entry (ρ : MState (r × d)) (u : d → ℂ) (i j : r) :
    (slice ρ u).mat i j = ∑ a, ∑ b, star (u a) * ρ.m (i, a) (j, b) * u b := by
  classical
  simp only [slice, conj_apply_mat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    conjTranspose_apply]
  calc
    _ = ∑ b, ∑ a, star (u a) * ρ.m (i, a) (j, b) * u b := by
      simp [apply_ite, ite_mul, Finset.sum_mul, MState.m]
    _ = _ := Finset.sum_comm

private lemma block (F : CPTPMap d e) (ρ : MState (r × d)) (i j : r) (a b : e) :
    ((CPTPMap.prod (CPTPMap.id (dIn := r)) F) ρ).m (i, a) (j, b) =
    ∑ u, ∑ v, F.map (Matrix.single u v 1) a b * ρ.m (i, u) (j, v) := by
  change (((MatrixMap.id r ℂ).kron F.map) ρ.m) (i, a) (j, b) = _
  rw [MatrixMap.kron_def]
  simp [MatrixMap.id, Matrix.single, ite_mul, ite_and, Finset.sum_ite_irrel]
-- Compressing a joint state against each measurement vector leaves positive reference blocks.

private lemma eb_of_preparation (F : CPTPMap d e) (w : k → ℝ) (u : k → d → ℂ) (τ : k → MState e)
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ a b, F.map (Matrix.single a b 1) =
      ∑ i, ((w i : ℂ) * star (u i a) * u i b) • (τ i).m) : F.BreaksEntanglement := by
  intro n _ _ ρ
  apply sep_sum (fun i ↦ w i • slice ρ (u i)) τ
    (fun i ↦ smul_nonneg (hw i) (conj_nonneg _ ρ.nonneg))
  apply Subtype.ext
  change ((CPTPMap.prod (CPTPMap.id (dIn := n)) F) ρ).m =
    (∑ i, (w i • slice ρ (u i)).kronecker (τ i).M).mat
  rw [mat_finset_sum]; apply Matrix.ext; intro ⟨j, a⟩ ⟨l, b⟩
  rw [block]
  simp_rw [hF]
  simp only [Matrix.sum_apply, Matrix.smul_apply, kronecker_mat, Matrix.kronecker_apply,
    mat_smul, slice_entry, Complex.real_smul, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  simp_rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _; change _ = ((w i : ℂ) * _) * (τ i).m a b; ring
/-! ## B. A mixture of signed Pauli-axis measurements -/

private abbrev M := Matrix Q Q ℂ

private abbrev axis (j : Fin 3) := pauliMatrix (.inr j)

private def trC (A : M) (j : Fin 3) := (axis j * A).trace

private lemma transfer (F : CPTPMap Q Q) (v : Fin 3 → ℝ) (hI : F.map 1 = 1)
    (hF : ∀ j, F.map (axis j) = (v j : ℂ) • axis j) (A : M) :
    F.map A = (1/2 : ℂ) • (A.trace • 1 + ∑ j, ((v j : ℂ)*trC A j) • axis j) := by
  have decomp : A = (1/2 : ℂ) • (A.trace • (1 : M) + ∑ j, trC A j • axis j) := by
    apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [axis, trC, pauliMatrix, Matrix.trace, Matrix.mul_apply, Matrix.smul_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring
  conv_lhs => rw [decomp, map_smul, map_add, map_smul, hI, map_sum]
  simp_rw [map_smul, hF, smul_smul]; simp only [mul_comm]

private abbrev sgn (s : Bool) : ℝ := if s then 1 else -1

private def pureMat (j : Fin 3) (s : Bool) : M := (1/2 : ℂ) • (1 + (sgn s : ℂ) • axis j)

private def vec (j : Fin 3) (s : Bool) : Q → ℂ :=
  if j = 0 then ![1, (sgn s : ℂ)] else if j = 1 then ![1, (sgn s : ℂ)*I] else
    if s then ![1, 0] else ![0, 1]

private def scale (j : Fin 3) : ℝ := if j = 2 then 1 else 1/2

private lemma outer (j : Fin 3) (s : Bool) :
    pureMat j s = (scale j : ℂ) • vecMulVec (vec j s) (star (vec j s)) := by
  apply Matrix.ext; intro a b; fin_cases j <;> cases s <;> fin_cases a <;> fin_cases b <;>
    norm_num [pureMat, scale, vec, sgn, axis, pauliMatrix, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec, Complex.ext_iff]

private lemma projPSD (j : Fin 3) (s : Bool) : (pureMat j s).PosSemidef := by
  rw [outer]; apply Matrix.PosSemidef.smul (Matrix.PosSemidef.outer_self_conj _) _
  exact_mod_cast (show 0 ≤ scale j by unfold scale; split <;> norm_num)

private def projH (j : Fin 3) (s : Bool) : H Q := ⟨pureMat j s, (projPSD j s).1⟩

/-- **Pauli-axis preparation state.** For an axis $j$ in the order $X,Y,Z$ and sign
$s\in\{+1,-1\}$, this is the pure density matrix $(I+sσ_j)/2$. The label `true` means $+1$.

Source: M. B. Ruskai, *Qubit Entanglement Breaking Channels*, Reviews in Mathematical Physics
15 (2003), 643–662, [DOI](https://doi.org/10.1142/S0129055X03001710), read in
[arXiv:quant-ph/0302032v3, §1, p. 2](https://arxiv.org/pdf/quant-ph/0302032v3#page=2) for the
Pauli representation of a qubit state, specialized to the six signed coordinate directions. -/
noncomputable def pauliAxisState (j : Fin 3) (s : Bool) : MState (Fin 2) where
  M := ⟨(1/2 : ℂ) • (1 + ((if s then 1 else -1 : ℝ) : ℂ) • pauliMatrix (.inr j)),
    by exact (projPSD j s).1⟩
  nonneg := by exact HermitianMat.zero_le_iff.mpr (projPSD j s)
  tr := by
    change HermitianMat.trace (projH j s) = 1
    rw [HermitianMat.trace_eq_re_trace]; change (pureMat j s).trace.re = 1
    fin_cases j <;> cases s <;>
      norm_num [pureMat, sgn, axis, pauliMatrix, Matrix.trace, Fin.sum_univ_two]

private lemma prep_m (j : Fin 3) (s : Bool) : (pauliAxisState j s).m = pureMat j s := rfl

private abbrev Label := Fin 3 × Bool × Bool

private def mass (v : Fin 3 → ℝ) := ![1-|v 1|-|v 2|, |v 1|, |v 2|]

private def prob (v : Fin 3 → ℝ) (l : Label) := (mass v l.1 + sgn l.2.1 * sgn l.2.2 * v l.1)/2

private lemma prob_pos {v : Fin 3 → ℝ} (h : ∑ j, |v j| ≤ 1) (l : Label) : 0 ≤ prob v l := by
  have hg (j : Fin 3) : |v j| ≤ mass v j := by
    rw [Fin.sum_univ_three] at h; fin_cases j <;> simp [mass]; linarith
  obtain ⟨j, s, t⟩ := l
  have hh := hg j
  cases s <;> cases t <;> simp [prob, sgn] <;> linarith [neg_abs_le (v j), le_abs_self (v j)]

private lemma signed_preparation_expansion (v : Fin 3 → ℝ) {F : CPTPMap Q Q} (hI : F.map 1 = 1)
    (hF : ∀ j, F.map (axis j) = (v j : ℂ) • axis j) (A : M) :
    F.map A = ∑ l : Label, ((prob v l : ℂ) * ((pureMat l.1 l.2.1) * A).trace) •
      (pauliAxisState l.1 l.2.2).m := by
  rw [transfer F v hI hF]; simp_rw [prep_m]
  apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.trace,
      Matrix.mul_apply, Matrix.smul_apply, sgn, prob, mass, pureMat, trC, axis, pauliMatrix,
      Matrix.one_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma complete (v : Fin 3 → ℝ) :
    ∑ l : Label, prob v l • (pauliAxisState l.1 l.2.1).M = 1 := by
  apply Subtype.ext; change (∑ l : Label, prob v l • (pauliAxisState l.1 l.2.1).M).mat = 1
  rw [mat_finset_sum]; simp only [mat_smul]; change (∑ l : Label, prob v l • pureMat l.1 l.2.1) = 1
  apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.smul_apply, Complex.real_smul, sgn,
      prob, mass, pureMat, axis, pauliMatrix, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma entanglement_breaking_of_bound (v : Fin 3 → ℝ) (F : CPTPMap Q Q)
    (hI : F.map 1 = 1)
    (hF : ∀ j, F.map (axis j) = (v j : ℂ) • axis j)
    (h : ∑ j, |v j| ≤ 1) : F.BreaksEntanglement := by
  apply eb_of_preparation F (fun l : Label ↦ prob v l * scale l.1)
    (fun l ↦ vec l.1 l.2.1) (fun l ↦ pauliAxisState l.1 l.2.2)
  · intro l; apply mul_nonneg (prob_pos h l); unfold scale; split <;> norm_num
  · intro a b; rw [signed_preparation_expansion v hI hF]; apply Finset.sum_congr rfl; intro l _
    rw [outer, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec]
    congr 1
    simp [Matrix.single_mulVec_eq, dotProduct, Pi.single_apply, ite_mul, smul_eq_mul, mul_comm,
      mul_left_comm, mul_assoc]
/-! ## C. A separability test on the output of a Bell pair -/

private def component (τ : MState Q) (j : Fin 3) := (trC τ.m j).re

private lemma ball (τ : MState Q) : ∑ j, (component τ j)^2 ≤ 1 := by
  have hsum : (τ.m 0 0).re + (τ.m 1 1).re = 1 := by
    have h := τ.tr; rw [HermitianMat.trace_eq_re_trace] at h
    change (Matrix.trace τ.m).re = 1 at h
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Complex.add_re] using h
  have d := (Complex.nonneg_iff.mp τ.psd.det_nonneg).1
  have hconj : τ.m 1 0 = star (τ.m 0 1) := (τ.Hermitian.apply 1 0).symm
  have hdiag (j : Q) : (τ.m j j).im = 0 := τ.M.im_diag_eq_zero j
  rw [Matrix.det_fin_two] at d
  simp only [Complex.sub_re, Complex.mul_re, hdiag, hconj, RCLike.star_def, Complex.conj_re,
    Complex.conj_im] at d
  rw [Fin.sum_univ_three]
  simp [component, trC, axis, pauliMatrix, Matrix.trace, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Complex.mul_re, hconj]
  nlinarith [congrArg (fun x : ℝ ↦ x^2) hsum]

private def witness (A : Matrix (Q × Q) (Q × Q) ℂ) (j : Fin 3) : ℝ :=
  (((axis j ⊗ₖ axis j) * A).trace).re

private lemma product_witness (A B : MState Q) (j : Fin 3) :
    witness (A.m ⊗ₖ B.m) j = component A j * component B j := by
  unfold witness component trC
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re]
  have him (S : MState Q) : ((axis j * S.m).trace).im = 0 := by
    let P : H Q := ⟨axis j, pauliMatrix_selfAdjoint _⟩
    have hh := HermitianMat.inner_eq_trace_rc P S.M
    have := congrArg Complex.im hh
    change (0 : ℝ) = ((axis j * S.m).trace).im at this; exact this.symm
  rw [him, zero_mul, sub_zero]

private lemma sep_bound (ρ : MState (Q × Q)) (hs : ρ.IsSeparable) : ∑ j, |witness ρ.m j| ≤ 1 := by
  obtain ⟨S, p, h⟩ := hs
  have decomp (j : Fin 3) : witness ρ.m j =
      ∑ a : S, (p a : ℝ) * (component a.val.1 j * component a.val.2 j) := by
    have hh := congrArg HermitianMat.mat h
    change ρ.m = _ at hh; rw [mat_finset_sum] at hh
    simp only [mat_smul, kronecker_mat] at hh
    unfold witness; rw [hh, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    change (p a : ℝ) * witness (a.val.1.m ⊗ₖ a.val.2.m) j = _
    rw [product_witness]
  have term (a : S) : ∑ j, |component a.val.1 j * component a.val.2 j| ≤ 1 := by
    have half (i : Fin 3) : |component a.val.1 i * component a.val.2 i| ≤
        ((component a.val.1 i)^2 + (component a.val.2 i)^2)/2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|component a.val.1 i| - |component a.val.2 i|),
        sq_abs (component a.val.1 i), sq_abs (component a.val.2 i)]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ half i)
    simp only [← Finset.sum_div, Finset.sum_add_distrib] at h; linarith [ball a.val.1, ball a.val.2]
  calc
    _ ≤ ∑ j, ∑ a : S, |(p a : ℝ) * (component a.val.1 j * component a.val.2 j)| :=
      Finset.sum_le_sum fun j _ ↦ decomp j ▸ Finset.abs_sum_le_sum_abs ..
    _ = ∑ a : S, (p a : ℝ) * ∑ j, |component a.val.1 j * component a.val.2 j| := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_of_nonneg Prob.zero_le_coe]
    _ ≤ ∑ a : S, (p a : ℝ) * 1 :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (term a) Prob.zero_le_coe
    _ = 1 := by simpa only [mul_one] using p.normalized

private lemma mes_entry (a b c d : Q) : (MState.pure (Ket.MES Q)).m (a, b) (c, d) =
    (if a = b then 1 else 0) * (if c = d then 1 else 0) / (2:ℂ) := by
  rw [MState.pure_apply]
  simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
set_option maxRecDepth 4000 in
private lemma bound_of_entanglement_breaking (v : Fin 3 → ℝ) (F : CPTPMap Q Q)
    (hI : F.map 1 = 1)
    (hF : ∀ j, F.map (axis j) = (v j : ℂ) • axis j)
    (heb : F.BreaksEntanglement) : ∑ j, |v j| ≤ 1 := by
  -- A separable Bell output obeys the correlation bound for mixtures of product states.
  let β := MState.pure (Ket.MES Q)
  let R : MState (Q × Q) := (CPTPMap.prod (CPTPMap.id (dIn := Q)) F) β
  have hs : R.IsSeparable := heb Q β
  have hx := sep_bound R hs
  have hR (a b c d : Q) : R.m (a, b) (c, d) = F.map (Matrix.single a c 1) b d / 2 := by
    change ((CPTPMap.prod (CPTPMap.id (dIn := Q)) F) β).m (a, b) (c, d) = _
    rw [block]; simp only [β, mes_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases c <;> norm_num <;> ring
  have hd (j : Fin 3) : witness R.m j = if j = 1 then -(v j) else v j := by
    unfold witness
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kronecker_apply, hR]
    simp_rw [transfer F v hI hF]
    fin_cases j <;> norm_num [axis, pauliMatrix, Matrix.mul_apply, Matrix.trace, Matrix.single,
      Fin.sum_univ_two, Fin.sum_univ_three, trC, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring
  simpa [hd, Fin.sum_univ_three] using hx
/-! ## D. The measurement formula and the octahedron criterion -/

/-- **A POVM for the Pauli octahedron.** For scalings $x,y,z$ with $|x|+|y|+|z|\le1$, let
$m=(1-|y|-|z|,|y|,|z|)$ and $v=(x,y,z)$. The outcome $(j,s,t)$ with axis $j$ and signs $s,t$
has effect $(m_j+st v_j)(I+sσ_j)/4$. The conditional preparation is the $t$ eigenstate of
$σ_j$. At equality $m_j=|v_j|$, so an outcome with $s t v_j=-|v_j|$ has zero effect.

Source: M. B. Ruskai, *Qubit Entanglement Breaking Channels*, Reviews in Mathematical Physics
15 (2003), 643–662, [DOI](https://doi.org/10.1142/S0129055X03001710), read in
[arXiv:quant-ph/0302032v3, Thm. 8, p. 12](https://arxiv.org/pdf/quant-ph/0302032v3#page=12)
for the six signed-axis vertices and their convex hull. The explicit allocation of the remaining
probability to the first axis and the twelve labeled effects are chosen here. -/
noncomputable def octahedronPOVM (v : Fin 3 → ℝ) (h : ∑ i, |v i| ≤ 1) :
    POVM (Fin 3 × Bool × Bool) (Fin 2) where
  mats l :=
    let m := ![1 - |v 1| - |v 2|, |v 1|, |v 2|]
    let sign (s : Bool) : ℝ := if s then 1 else -1
    ((m l.1 + sign l.2.1 * sign l.2.2 * v l.1)/2) • (pauliAxisState l.1 l.2.1).M
  nonneg l := by exact smul_nonneg (prob_pos h l) (pauliAxisState l.1 l.2.1).nonneg
  normalized := by exact complete v

/-- **Measure-and-prepare realization on the entire octahedron.** A unital Pauli-diagonal qubit
channel with scalings $v_j$ satisfying $\sum_j|v_j|\le1$ acts on every input state by measuring
the twelve-outcome POVM above and preparing the indicated signed-axis state. The output is the
mixture weighted by the actual Born probabilities. The same formula includes all boundary points.

Source: M. B. Ruskai, *Qubit Entanglement Breaking Channels*, Reviews in Mathematical Physics
15 (2003), 643–662, [DOI](https://doi.org/10.1142/S0129055X03001710), read in
[arXiv:quant-ph/0302032v3, (1), p. 2](https://arxiv.org/pdf/quant-ph/0302032v3#page=2) and
[Theorem 8, p. 12](https://arxiv.org/pdf/quant-ph/0302032v3#page=12). Ruskai attributes the
general equivalence with measure-and-prepare form to Horodecki, Shor and Ruskai [11], not read.
The particular POVM and its Born-rule identity are proved here. -/
theorem ruskai_measure_prepare (F : CPTPMap (Fin 2) (Fin 2)) (v : Fin 3 → ℝ) (hI : F.map 1 = 1)
    (hF : ∀ j, F.map (pauliMatrix (.inr j)) = (v j : ℂ) • pauliMatrix (.inr j))
    (h : ∑ j, |v j| ≤ 1) (ρ : MState (Fin 2)) :
    (F ρ).M = ∑ l, ((octahedronPOVM v h).measure ρ l : ℝ) • (pauliAxisState l.1 l.2.2).M := by
  apply Subtype.ext
  change (F ρ).m =
    HermitianMat.mat (∑ l, ((octahedronPOVM v h).measure ρ l : ℝ) • (pauliAxisState l.1 l.2.2).M)
  rw [CPTPMap.mat_coe_eq_apply_mat, signed_preparation_expansion v hI hF,
    HermitianMat.mat_finset_sum]
  apply Finset.sum_congr rfl
  intro l _; rw [HermitianMat.mat_smul]
  change _ = ((inner ℝ (prob v l • (pauliAxisState l.1 l.2.1).M) ρ.M : ℝ) : ℂ) •
    (pauliAxisState l.1 l.2.2).m
  rw [HermitianMat.inner_smul_left, Complex.ofReal_mul]
  have eq : ((inner ℝ (pauliAxisState l.1 l.2.1).M ρ.M : ℝ) : ℂ) =
      (pureMat l.1 l.2.1 * ρ.m).trace :=
    HermitianMat.inner_eq_trace_rc (pauliAxisState l.1 l.2.1).M ρ.M
  rw [eq]

/-- **Ruskai octahedron criterion.** A unital qubit channel diagonal in a fixed Pauli basis
with real scalings $x,y,z$ is entanglement breaking if and only if $|x|+|y|+|z|\le1$.
Entanglement breaking requires a separable output for every joint state of the qubit and an
arbitrary finite reference, not merely for product inputs. No assertion is made for nonunital
channels or about the canonicalization of channels by rotations.

Source: M. B. Ruskai, *Qubit Entanglement Breaking Channels*, Reviews in Mathematical Physics
15 (2003), 643–662, [DOI](https://doi.org/10.1142/S0129055X03001710), read in
[arXiv:quant-ph/0302032v3, Theorems 3–4, p. 4](https://arxiv.org/pdf/quant-ph/0302032v3#page=4)
and [Theorem 8, p. 12](https://arxiv.org/pdf/quant-ph/0302032v3#page=12) for the fixed-basis
octahedron. Ruskai distinguishes this unital criterion from the necessary condition for general
qubit channels. -/
theorem ruskai_octahedron (F : CPTPMap (Fin 2) (Fin 2)) (v : Fin 3 → ℝ) (hI : F.map 1 = 1)
    (hF : ∀ j, F.map (pauliMatrix (.inr j)) = (v j : ℂ) • pauliMatrix (.inr j)) :
    F.BreaksEntanglement ↔ |v 0| + |v 1| + |v 2| ≤ 1 := by
  rw [← Fin.sum_univ_three (fun j ↦ |v j|)]
  exact ⟨bound_of_entanglement_breaking v F hI hF, entanglement_breaking_of_bound v F hI hF⟩

end CPTPMap

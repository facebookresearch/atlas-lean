/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.Analysis.InnerProductSpace.SchurHorn
import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # The real Schur–Horn converse

A sequence of plane rotations realizes a prescribed majorized diagonal. A rotation fixes one
more target coordinate, and the principal submatrix on coordinates not yet fixed remains
diagonal. This last invariant is what allows the rotations to compose: a product of doubly
stochastic matrices given by squared orthogonal entries need not itself be such a square.
-/

public section

open Finset

namespace Matrix
namespace RealSchurHorn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def column (p q : ι) (c s : ℝ) (i : ι) : ι → ℝ :=
  if i = p then Pi.single p c + Pi.single q s
  else if i = q then Pi.single p (-s) + Pi.single q c else Pi.single i 1

private lemma column_dot {p q : ι} (hpq : p ≠ q) {c s : ℝ} (h : c * c + s * s = 1) (i j : ι) :
    column p q c s i ⬝ᵥ column p q c s j = (1 : Matrix ι ι ℝ) i j := by
  simp only [column, Matrix.one_apply]
  split_ifs <;> simp only [dotProduct_add, add_dotProduct, single_dotProduct, Pi.single_apply] <;>
    grind

private abbrev active (B : Matrix ι ι ℝ) (d : ι → ℝ) := {i | B i i ≠ d i}

-- Only the still-active principal submatrix is diagonal; the whole matrix need not be.
private lemma rotate (B : Matrix ι ι ℝ) (d : ι → ℝ) {p q : ι} (hpq : p ≠ q)
    (hp : d p < B p p) (hq : B q q < d q) (hord : d q ≤ d p)
    (hblock : ∀ i ∈ active B d, ∀ j ∈ active B d, i ≠ j → B i j = 0) :
    ∃ R : Matrix ι ι ℝ, R ∈ orthogonalGroup ι ℝ ∧
      let C := Rᵀ * B * R
      C p p = d p ∧ (∀ i, i ≠ p → i ≠ q → C i i = B i i) ∧
        (∀ i ∈ active C d, ∀ j ∈ active C d, i ≠ j → C i j = 0) := by
  have ap : p ∈ active B d := hp.ne'
  have aq : q ∈ active B d := hq.ne
  have z₁ := hblock p ap q aq hpq
  have z₂ := hblock q aq p ap hpq.symm
  let f (t : ℝ) := Real.cos t * (B p p * Real.cos t) + Real.sin t * (B q q * Real.sin t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hf.continuousOn (show d p ∈ Set.Icc (f (Real.pi / 2)) (f 0) by
      simpa [f] using And.intro (hq.le.trans hord) hp.le)
  let c := Real.cos t
  let s := Real.sin t
  let R : Matrix ι ι ℝ := of fun i j ↦ column p q c s j i
  let C := Rᵀ * B * R
  have hR : R ∈ orthogonalGroup ι ℝ := by
    apply (mem_orthogonalGroup_iff' ι ℝ).mpr; ext i j
    exact column_dot hpq (by simpa only [sq] using Real.cos_sq_add_sin_sq t) i j
  have entry (i j : ι) : C i j = column p q c s i ⬝ᵥ (B *ᵥ column p q c s j) := by
    dsimp only [C]; rw [Matrix.mul_assoc]; rfl
  have hit : C p p = d p := by
    rw [entry]; simp only [column, ite_true, mulVec_add, add_dotProduct, single_dotProduct,
      Pi.add_apply, mulVec_apply, dotProduct_single, row_apply, z₁, z₂, zero_mul, add_zero,
      zero_add]; exact ht
  have outside (i j : ι) (ip : i ≠ p) (iq : i ≠ q) (jp : j ≠ p) (jq : j ≠ q) :
      C i j = B i j := by rw [entry]; simp [column, ip, iq, jp, jq, single_dotProduct]
  have fix (i : ι) (ip : i ≠ p) (iq : i ≠ q) := outside i i ip iq ip iq
  have old (i : ι) (hi : i ∈ active C d) : i ∈ active B d := by
    by_cases ip : i = p
    · exact ip ▸ ap
    by_cases iq : i = q
    · exact iq ▸ aq
    exact fun h ↦ hi ((fix _ ip iq).trans h)
  refine ⟨R, hR, hit, fix, ?_⟩
  intro i hi j hj hij
  have ip : i ≠ p := fun e ↦ by subst i; exact hi hit
  have jp : j ≠ p := fun e ↦ by subst j; exact hj hit
  by_cases iq : i = q
  · subst i; have b₁ := hblock p ap j (old j hj) jp.symm
    have b₂ := hblock q aq j (old j hj) hij
    change C q j = 0; rw [entry]
    simp [column, hpq.symm, jp, hij.symm, add_dotProduct, single_dotProduct, b₁, b₂]
  by_cases jq : j = q
  · subst j; have b₁ := hblock i (old i hi) p ap ip
    have b₂ := hblock i (old i hi) q aq iq
    change C i q = 0; rw [entry]
    simp [column, hpq.symm, ip, iq, mulVec_add, single_dotProduct, b₁, b₂]
  exact (outside i j ip iq jp jq).trans (hblock i (old i hi) j (old j hj) hij)

private noncomputable abbrev countActive (B : Matrix ι ι ℝ) (d : ι → ℝ) :=
  (univ.filter fun i ↦ B i i ≠ d i).card

private lemma realize_ordered {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hd : Antitone d) (ht : B.trace = ∑ i, d i)
    (hpre : ∀ k, 0 ≤ ∑ i ∈ Iic k, (B i i - d i))
    (hblock : ∀ i ∈ active B d, ∀ j ∈ active B d, i ≠ j → B i j = 0) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R ∈ orthogonalGroup (Fin n) ℝ ∧
      ∀ i, (Rᵀ * B * R) i i = d i := by
  classical
  by_cases hall : ∀ i, B i i = d i
  · exact ⟨1, one_mem _, by simpa using hall⟩
  let low := univ.filter fun i ↦ B i i < d i
  have hlow : low.Nonempty := by
    by_contra! he
    have hpos (i) : 0 ≤ B i i - d i := by
      by_contra! hh
      have hmem : i ∈ low := mem_filter.mpr ⟨mem_univ _, by linarith⟩
      rw [he] at hmem; exact notMem_empty _ hmem
    have total : ∑ i, (B i i - d i) = 0 := by rw [sum_sub_distrib]; exact sub_eq_zero.mpr ht
    have hz := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ hpos k)).mp total
    exact hall fun i ↦ sub_eq_zero.mp (hz i (mem_univ _))
  -- At the first deficit, prefix domination implies an earlier strict surplus.
  let q := low.min' hlow
  have hq : B q q < d q := (mem_filter.mp (min'_mem low hlow)).2
  have before (i : Fin n) (h : i < q) : d i ≤ B i i := by
    by_contra! e
    exact h.not_ge (min'_le low i (mem_filter.mpr ⟨mem_univ _, e⟩))
  obtain ⟨p, hpq, hp⟩ : ∃ p, p < q ∧ d p < B p p := by
    by_contra! h
    have nonpos (i) (hi : i ∈ Iic q) : B i i - d i ≤ 0 := by
      rcases (mem_Iic.mp hi).eq_or_lt with rfl | lt
      · exact sub_nonpos.mpr hq.le
      · exact sub_nonpos.mpr (h _ lt)
    have hzero := (le_antisymm (sum_nonpos nonpos) (hpre q))
    have hz := (sum_eq_zero_iff_of_nonpos nonpos).mp hzero q (mem_Iic.mpr le_rfl)
    linarith
  obtain ⟨R, hR, hit, fix, hblock'⟩ := rotate B d hpq.ne hp hq (hd hpq.le) hblock
  let C := Rᵀ * B * R
  have htC : C.trace = B.trace := by
    dsimp [C]; rw [trace_mul_cycle, (mem_orthogonalGroup_iff _ ℝ).mp hR, Matrix.one_mul]
  have step (i) : C i i - B i i =
      (if i = p then d p - B p p else 0) + (if i = q then C q q - B q q else 0) := by
    by_cases e : i = p
    · subst i; simp [hpq.ne, C, hit]
    by_cases e' : i = q
    · subst i; simp [hpq.ne.symm]
    simp [e, e', C, fix _ e e']
  have shifts (s : Finset (Fin n)) : (∑ i ∈ s, (C i i - B i i)) =
      (if p ∈ s then d p - B p p else 0) + (if q ∈ s then C q q - B q q else 0) := by
    calc
      _ = ∑ i ∈ s, ((if i = p then d p - B p p else 0) +
          (if i = q then C q q - B q q else 0)) := sum_congr rfl (fun i _ ↦ step i)
      _ = _ := by rw [sum_add_distrib]; simp
  have bal : (d p - B p p) + (C q q - B q q) = 0 := by
    have hs : ∑ i, (C i i - B i i) = 0 := by rw [sum_sub_distrib]; exact sub_eq_zero.mpr htC
    simpa only [shifts, mem_univ, ite_true] using hs
  -- Beyond q the two changed entries have the same total; before q all errors
  -- were nonnegative, and the only changed error there becomes zero.
  have hpre' (k : Fin n) : 0 ≤ ∑ i ∈ Iic k, (C i i - d i) := by
    by_cases hqk : q ≤ k
    · have hdiff : ∑ i ∈ Iic k, (C i i - B i i) = 0 := by
        rw [shifts]; simpa only [mem_Iic, hpq.le.trans hqk, hqk, ite_true] using bal
      have h1 := hpre k
      simp only [sum_sub_distrib] at hdiff h1 ⊢; linarith
    · refine sum_nonneg fun i hi ↦ ?_
      have hiq := (mem_Iic.mp hi).trans_lt (lt_of_not_ge hqk)
      by_cases hip : i = p
      · subst i; simp [C, hit]
      · rw [show C i i = B i i from fix _ hip hiq.ne]; exact sub_nonneg.mpr (before _ hiq)
  have inc : (univ.filter fun i ↦ C i i ≠ d i) ⊆ (univ.filter fun i ↦ B i i ≠ d i).erase p := by
    intro i hi; have hn := (mem_filter.mp hi).2
    have hip : i ≠ p := fun e ↦ by subst i; exact hn hit
    refine mem_erase.mpr ⟨hip, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    by_cases e : i = q
    · subst i; exact hq.ne
    · simpa only [C, fix _ hip e] using hn
  have dec : countActive C d < countActive B d :=
    (card_le_card inc).trans_lt (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, hp.ne'⟩))
  obtain ⟨V, hV, hv⟩ := realize_ordered C d hd (htC.trans ht) hpre' hblock'
  refine ⟨R * V, mul_mem hR hV, fun i ↦ ?_⟩
  simpa only [C, transpose_mul, Matrix.mul_assoc] using hv i
termination_by countActive B d

-- A prefix of a decreasing list has maximal sum among all permutations of that prefix.
private lemma prefix_perm_le {n : ℕ} (x : Fin n → ℝ) (hx : Antitone x) (σ : Equiv.Perm (Fin n))
    (k : Fin n) : (∑ i ∈ Iic k, x (σ i)) ≤ ∑ i ∈ Iic k, x i := by
  let a (i : Fin n) : ℝ := if i ≤ k then 1 else 0
  have ha : Antitone a := by
    intro i j hij; by_cases h : j ≤ k
    · simp [a, h, hij.trans h]
    · simp only [a, ite_eq_right h]; split <;> norm_num
  have hf : univ.filter (fun i : Fin n ↦ i ≤ k) = Iic k := by ext i; simp
  simpa only [a, ite_mul, one_mul, zero_mul, ← sum_filter, hf] using
    (ha.monovary hx).sum_mul_comp_perm_le_sum_mul (σ := σ)

end RealSchurHorn

/-- **Real orthogonal realization of a majorized diagonal.**
Let $x$ and $d$ be two real lists of equal finite length. Suppose their totals agree and, for
any subset of entries of $d$, some equally large subset of entries of $x$ has at least its
sum. There is a real orthogonal matrix $Q$ such that $Q^{\mathsf T}\operatorname{diag}(x)Q$
has diagonal $d$ in the given order. Neither input list need be sorted.

Source: E. A. Carlen and E. H. Lieb, *Short proofs of theorems of Mirsky and Horn on diagonals
and eigenvalues of matrices*, Electronic Journal of Linear Algebra 18 (2009), 438–441,
doi:10.13001/1081-3810.1323, Horn's theorem and (1.1), p. 1, and proof on pp. 2–3 of
arXiv:0904.0734v3 (https://arxiv.org/pdf/0904.0734v3), for orthogonal conjugation of the
diagonal eigenvalue matrix using the largest-$k$ sum criterion in positive order. The subset-sum
formulation and the empty case are derived here. -/
theorem exists_orthogonal_diagonal_of_majorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x d : ι → ℝ) (ht : ∑ i, d i = ∑ i, x i)
    (hs : ∀ s : Finset ι, ∃ t : Finset ι, t.card = s.card ∧ ∑ i ∈ s, d i ≤ ∑ i ∈ t, x i) :
    ∃ Q : Matrix ι ι ℝ, Q ∈ orthogonalGroup ι ℝ ∧ ∀ i, (Qᵀ * diagonal x * Q) i i = d i := by
  classical
  let e := (Fintype.equivFin ι).symm
  let ed := (Tuple.sortDesc (d ∘ e)).trans e
  let ex := (Tuple.sortDesc (x ∘ e)).trans e
  have hd : Antitone (d ∘ ed) := Tuple.antitone_sortDesc (d ∘ e)
  have hx : Antitone (x ∘ ex) := Tuple.antitone_sortDesc (x ∘ e)
  obtain ⟨w, hw, hw1, hmix⟩ :=
    MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.majorize_iff_exists_sum_perm.mp ⟨ht, hs⟩
  have mix (j : ι) : d j = ∑ σ, w σ * x (σ j) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permMatrix_mulVec,
      Function.comp_apply] using congrFun hmix j
  have hpref (k : Fin (Fintype.card ι)) :
      (∑ j ∈ Iic k, d (ed j)) ≤ ∑ j ∈ Iic k, x (ex j) := by
    calc
      _ = ∑ σ, w σ * ∑ j ∈ Iic k, x (σ (ed j)) := by
        simp_rw [mix, Finset.mul_sum]; rw [sum_comm]
      _ ≤ ∑ σ, w σ * ∑ j ∈ Iic k, x (ex j) := by
        refine sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (hw σ)
        simpa only [Equiv.trans_apply, Function.comp_apply, Equiv.apply_symm_apply] using
          RealSchurHorn.prefix_perm_le (x ∘ ex) hx ((ed.trans σ).trans ex.symm) k
      _ = _ := by rw [← sum_mul, hw1, one_mul]
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := diagonal (x ∘ ex)
  have total : B.trace = ∑ j, d (ed j) := by
    simpa only [B, trace_diagonal, Function.comp_apply, Equiv.sum_comp] using ht.symm
  have pre (k) : 0 ≤ ∑ j ∈ Iic k, (B j j - (d ∘ ed) j) := by
    simpa only [B, diagonal_apply_eq, Function.comp_apply, sum_sub_distrib, sub_nonneg]
      using hpref k
  obtain ⟨R, hR, h⟩ := RealSchurHorn.realize_ordered B (d ∘ ed) hd total pre
    (fun i _ j _ hij ↦ diagonal_apply_ne _ hij)
  -- Undo the two independent sorting permutations on the eigenvectors and target.
  let Q : Matrix ι ι ℝ := R.submatrix ex.symm ed.symm
  have hQ : Q ∈ orthogonalGroup ι ℝ := by
    apply (mem_orthogonalGroup_iff' ι ℝ).mpr
    simp only [Q, transpose_submatrix, submatrix_mul_equiv,
      (mem_orthogonalGroup_iff' _ ℝ).mp hR, submatrix_one_equiv]
  refine ⟨Q, hQ, fun i ↦ ?_⟩
  have dx : diagonal x = B.submatrix ex.symm ex.symm := by
    ext i j; by_cases hij : i = j
    · subst j; simp [B, submatrix_apply]
    · simp [B, diagonal_apply_ne _ hij, submatrix_apply, ex.symm.injective.ne hij]
  simpa only [Q, dx, transpose_submatrix, submatrix_mul_equiv, submatrix_apply,
    Function.comp_apply, Equiv.apply_symm_apply] using h (ed.symm i)

/-- **The real Schur–Horn converse for symmetric matrices.**
For a real symmetric matrix $A$, every real list $d$ majorized by its eigenvalues occurs,
in the prescribed coordinate order, as the diagonal of $Q^{\mathsf T} A Q$ for a single
real orthogonal $Q$. Majorization means that the totals agree and every $k$-entry sum of
$d$ is bounded by some $k$-entry eigenvalue sum, with eigenvalues counted with multiplicity.

Source: E. A. Carlen and E. H. Lieb, *Short proofs of theorems of Mirsky and Horn on diagonals
and eigenvalues of matrices*, Electronic Journal of Linear Algebra 18 (2009), 438–441,
doi:10.13001/1081-3810.1323, Horn's theorem and (1.1), p. 1, and proof on pp. 2–3 of
arXiv:0904.0734v3 (https://arxiv.org/pdf/0904.0734v3), for orthogonal conjugation of the
diagonal eigenvalue matrix in positive order. The transfer to a given symmetric matrix, the
subset-sum formulation and the empty case are derived here. -/
theorem IsHermitian.exists_orthogonal_conj_diagonal_of_majorization {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d : ι → ℝ)
    (ht : ∑ i, d i = ∑ i, hA.eigenvalues i)
    (hs : ∀ s : Finset ι, ∃ t : Finset ι, t.card = s.card ∧
      ∑ i ∈ s, d i ≤ ∑ i ∈ t, hA.eigenvalues i) :
    ∃ Q : Matrix ι ι ℝ, Q ∈ orthogonalGroup ι ℝ ∧ ∀ i, (Qᵀ * A * Q) i i = d i := by
  obtain ⟨V, hV, hv⟩ := exists_orthogonal_diagonal_of_majorization _ d ht hs
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU : U ∈ orthogonalGroup ι ℝ := hA.eigenvectorUnitary.property
  have eig : Uᵀ * A * U = diagonal hA.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, U, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨U * V, mul_mem hU hV, fun i ↦ ?_⟩
  rw [transpose_mul, Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc (Vᵀ * (Uᵀ * A)),
    Matrix.mul_assoc Vᵀ, eig]; exact hv i

end Matrix

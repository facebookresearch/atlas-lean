/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Schmidt number of isotropic states

## i. Overview

A finite ensemble suffices at both endpoints. Fourier conjugation supplies the diagonal moment
that phase and permutation averaging alone would leave unchanged.

## ii. Main result

`hasSchmidtNumberLE_isotropic_iff` characterizes finite pure-state decompositions for the
normalized state of `isotropic_matrix`. The upper bound constructs ensembles by averaging over
fourth roots, permutations, and a choice of whether to conjugate by the Fourier matrix.
The converse bounds the maximally entangled overlap on each low-rank pure state.
-/

noncomputable section
open Matrix Set
open scoped Matrix ComplexOrder NNReal
namespace PhyslibExt.QuantumInfo.IsotropicSchmidt

/-- A coefficient matrix in dimension $d$. -/
private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
/-- The bipartite computational basis. -/
private abbrev B (d : ℕ) := Fin d × Fin d
/-- Operators on the bipartite system. -/
private abbrev J (d : ℕ) := Matrix (B d) (B d) ℂ
/-- Read the entries of a coefficient matrix as vector amplitudes. -/
private abbrev flat {d : ℕ} (A : M d) (p : B d) := A p.1 p.2
/-- The outer product of the coefficient vector, without normalization. -/
private def op {d : ℕ} (A : M d) : J d := vecMulVec (flat A) (star (flat A))
/-- Write a bipartite ket as its matrix of amplitudes. -/
private abbrev coef {d : ℕ} (ψ : Ket (B d)) : M d := of fun i j ↦ ψ (i, j)
/-- Finite nonnegative sums of outer products of matrices of rank at most $k$. -/
private abbrev cone (d k : ℕ) :=
  Submodule.span ℝ≥0 (Set.range (fun A : {A : M d // A.rank ≤ k} ↦ op A.val))

private lemma generate {d k : ℕ} (A : M d) (h : A.rank ≤ k) : op A ∈ cone d k :=
  Submodule.subset_span ⟨⟨A, h⟩, rfl⟩

private lemma scale {d k : ℕ} {X : J d} (w : ℝ) (hw : 0 ≤ w) (h : X ∈ cone d k) :
    w • X ∈ cone d k := (cone d k).smul_mem (⟨w, hw⟩ : ℝ≥0) h

/-- **Schmidt number at most $k$.** A state has a finite convex decomposition into pure
states whose amplitude matrices have rank at most $k$.

Source: B. M. Terhal and P. Horodecki, *Schmidt number for density matrices*, Phys. Rev. A 61
(2000), no. 4, 040301, [DOI](https://doi.org/10.1103/PhysRevA.61.040301), read in
[arXiv:quant-ph/9911117v4, Definition 1, p. 1](https://arxiv.org/pdf/quant-ph/9911117v4#page=1). -/
@[expose] public def HasSchmidtNumberLE {d : ℕ} (ρ : MState (Fin d × Fin d)) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (ψ : Fin n → Ket (Fin d × Fin d)),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, (of fun a b ↦ ψ i (a, b)).rank ≤ k) ∧
    ρ.m = ∑ i, w i • (MState.pure (ψ i)).m

private lemma pure_op {d : ℕ} (ψ : Ket (B d)) : (MState.pure ψ).m = op (coef ψ) := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [MState.pure_apply]; rfl

private lemma normalize_op {d : ℕ} (A : M d) (h : A ≠ 0) :
    ∃ (r : ℝ) (ψ : Ket (B d)), 0 ≤ r ∧ (coef ψ).rank = A.rank ∧ op A = r • (MState.pure ψ).m := by
  have ne : ∃ i : B d, flat A i ≠ 0 := by
    by_contra! e; exact h (Matrix.ext fun i j ↦ e (i, j))
  let r := ∑ i : B d, ‖flat A i‖ ^ 2
  have hr : 0 < r := Finset.sum_pos' (fun i _ ↦ sq_nonneg _) (by
    obtain ⟨i, hi⟩ := ne; exact ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩)
  let ψ := Ket.normalize (flat A) ne
  have f (p : B d) : ψ p = flat A p / (Real.sqrt r : ℂ) := rfl
  have c : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have sq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by exact_mod_cast Real.mul_self_sqrt hr.le
  refine ⟨r, ψ, hr.le, ?_, ?_⟩
  · have e : coef ψ = (Real.sqrt r : ℂ)⁻¹ • A := by ext i j; exact div_eq_inv_mul ..
    rw [e, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero c))]
  · ext i j; rw [Matrix.smul_apply, MState.pure_apply, f, f]
    simp only [op, vecMulVec_apply, Pi.star_apply, map_div₀, Complex.conj_ofReal, Complex.real_smul,
      ← sq]; field_simp; rfl

private lemma cone_iff {d k : ℕ} (ρ : MState (B d)) : ρ.m ∈ cone d k ↔ HasSchmidtNumberLE ρ k := by
  classical
  constructor
  · intro h; obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    let S := f.support.filter (fun A ↦ A.val ≠ 0)
    have hf' : ∑ i : S, (f i.val : ℝ) • op i.val.val = ρ.m := by
      refine (Finset.sum_coe_sort S (fun i ↦ (f i : ℝ) • op i.val)).trans ?_
      dsimp only [S]; rw [Finset.sum_filter_of_ne]
      · exact hf
      · intro A _ nz z; apply nz; simp [z, op, show flat (0 : M d) = 0 from rfl]
    choose r ψ hr rank eq using fun i : S ↦ normalize_op i.val.val (Finset.mem_filter.mp i.2).2
    let p (i : S) := (f i.val : ℝ) * r i
    have H : ∑ i : S, p i • (MState.pure (ψ i)).m = ρ.m := by
      simpa only [eq, smul_smul, p] using hf'
    have sum : ∑ i, p i = 1 := by
      simpa only [trace_sum, Complex.re_sum, trace_smul, MState.tr', Complex.real_smul, mul_one,
        Complex.ofReal_re, Complex.one_re] using congrArg (fun X : J d ↦ X.trace.re) H
    let e := (Fintype.equivFin S).symm
    exact ⟨_, p ∘ e, ψ ∘ e, fun i ↦ mul_nonneg (f _).2 (hr _), (e.sum_comp p).trans sum,
      fun i ↦ (rank _).le.trans (e i).val.2,
      ((e.sum_comp (fun i ↦ p i • (MState.pure (ψ i)).m)).trans H).symm⟩
  · rintro ⟨n, w, ψ, hw, _, hr, e⟩; rw [e]; apply Submodule.sum_mem; intro i _
    rw [pure_op]; exact scale _ (hw i) (generate _ (hr i))

-- Three unnormalized moments: total trace, maximally entangled overlap times d, and the sum
-- of the populations of the matching pairs. They determine the invariant matrix.
/-- Total trace of a bipartite operator. -/
private def total {d : ℕ} (X : J d) := X.trace
/-- Expectation in the unnormalized sum of the matching basis vectors. -/
private def bell {d : ℕ} (X : J d) := ∑ i, ∑ j, X (i, i) (j, j)
/-- Total population of the matching basis vectors. -/
private def diagPop {d : ℕ} (X : J d) := ∑ i, X (i, i) (i, i)
/-- Total trace as a complex linear map. -/
private def totL {d : ℕ} : J d →ₗ[ℂ] ℂ := traceLinearMap _ ℂ ℂ
/-- The maximally entangled expectation as a complex linear map. -/
private def bellL {d : ℕ} : J d →ₗ[ℂ] ℂ where
  toFun := bell
  map_add' := by intros; simp [bell, Finset.sum_add_distrib]
  map_smul' := by intros; simp [bell, Finset.mul_sum]
/-- The matching-pair population as a complex linear map. -/
private def diagL {d : ℕ} : J d →ₗ[ℂ] ℂ where
  toFun := diagPop
  map_add' := by intros; simp [diagPop, Finset.sum_add_distrib]
  map_smul' := by intros; simp [diagPop, Finset.mul_sum]

private lemma total_op {d : ℕ} (A : M d) : total (op A) = (A * Aᴴ).trace := by
  simp [total, op, Matrix.trace, Matrix.mul_apply, vecMulVec_apply, flat, Fintype.sum_prod_type]
private lemma bell_op {d : ℕ} (A : M d) : bell (op A) = A.trace * star A.trace := by
  simpa [bell, op, Matrix.trace, vecMulVec_apply, flat,
    Finset.sum_mul, Finset.mul_sum, star_sum] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ A i i * star (A j j)))
private lemma diag_op {d : ℕ} (A : M d) : diagPop (op A) = ∑ i, A i i * star (A i i) := rfl

/-- The entries retained by the diagonal-phase average. -/
private def mask {d : ℕ} (X : J d) : J d := of fun p q ↦
  if (p.1 = p.2 ∧ q.1 = q.2) ∨ p = q then X p q else 0

/-- The four fourth roots of unity. -/
private def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
/-- The phase contributed at a specified coordinate. -/
private def loc {ι : Type*} [DecidableEq ι] (u v : ι) (x : Fin 4) := if u = v then phase x else 1

private lemma phase_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k l : ι) :
    ∑ z : ι → Fin 4, phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) then (Fintype.card (ι → Fin 4) : ℂ) else 0 := by
  classical
  let f (u : ι) (x : Fin 4) := loc i u x * star (loc j u x) * star (loc k u x) * loc l u x
  have expand (z : ι → Fin 4) : ∏ u, f u (z u) =
      phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l) := by
    have single (a) : ∏ u, loc a u (z u) = phase (z a) := Fintype.prod_ite_eq _ _
    simp only [f, Finset.prod_mul_distrib, ← star_prod, single]
  rw [show (∑ z : ι → Fin 4, phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l)) =
      ∑ z : ι → Fin 4, ∏ u, f u (z u) from Finset.sum_congr rfl fun z _ ↦ (expand z).symm,
    ← Fintype.prod_sum]
  let balanced (u : ι) := ((if i = u then 1 else 0 : ℕ) + (if l = u then 1 else 0)) =
    ((if j = u then 1 else 0) + (if k = u then 1 else 0))
  have local_sum (u) : ∑ x, f u x = if balanced u then 4 else 0 := by
    by_cases hi : i = u <;> by_cases hj : j = u <;> by_cases hk : k = u <;> by_cases hl : l = u <;>
      norm_num [f, loc, phase, balanced, hi, hj, hk, hl, Fin.sum_univ_four, Complex.I_sq]
  simp_rw [local_sum]
  by_cases matchPair : (i = j ∧ k = l) ∨ (i = k ∧ j = l)
  · have all (u) : balanced u := by
      rcases matchPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [balanced, add_comm]
    simp [all, matchPair]
  · have bad : ∃ u, ¬balanced u := by
      by_contra! h; have hi := h i; have hl := h l; simp only [balanced] at hi hl
      apply matchPair; grind
    obtain ⟨u, hu⟩ := bad; simp only [matchPair, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    simp only [hu, ite_false]

private lemma mask_mem {d k : ℕ} (A : M d) (h : A.rank ≤ k) : mask (op A) ∈ cone d k := by
  let D (z : Fin d → Fin 4) := diagonal (fun i ↦ phase (z i))
  let f (z : Fin d → Fin 4) := D z * A * (D z)ᴴ
  have rank (z) : (f z).rank ≤ k := (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans h)
  apply (show mask (op A) = (Fintype.card (Fin d → Fin 4) : ℝ)⁻¹ • ∑ z, op (f z) from ?_) ▸
    scale _ (by positivity) ((cone d k).sum_mem fun z _ ↦ generate _ (rank z))
  ext ⟨i, j⟩ ⟨k, l⟩
  have entry (z) : op (f z) (i, j) (k, l) = (A i j * star (A k l)) *
      (phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l)) := by
    simp [op, flat, vecMulVec_apply, f, D, diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  simp only [Matrix.smul_apply, Matrix.sum_apply, entry, ← Finset.mul_sum, phase_sum,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases e : (i = j ∧ k = l) ∨ (i = k ∧ j = l)
  · simp only [e, ite_true]
    rw [mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]
    simp [mask, Prod.mk.injEq, op, vecMulVec_apply, flat, e]
  · simp [mask, Prod.mk.injEq, op, vecMulVec_apply, flat, e]

-- Normalize the average over a nonempty finite set of permutations.
/-- Simultaneous relabelings of the two computational bases. -/
private abbrev G (d : ℕ) := Equiv.Perm (Fin d)
/-- Apply the same basis permutation on the two systems. -/
private def perm {d : ℕ} (g : G d) (X : J d) := X.submatrix (Prod.map g g) (Prod.map g g)
/-- Uniform permutation average after simultaneous relabeling. -/
private def avg {d : ℕ} (X : J d) := (Fintype.card (G d) : ℝ)⁻¹ • ∑ g : G d, perm g X

private lemma perm_op {d : ℕ} (g : G d) (A : M d) : perm g (op A) = op (A.submatrix g g) := rfl
private lemma perm_mem {d k : ℕ} (g : G d) {X : J d} (h : X ∈ cone d k) : perm g X ∈ cone d k := by
  induction h using Submodule.span_induction with
  | mem X e => obtain ⟨A, rfl⟩ := e; rw [perm_op]; apply generate; simpa using A.2
  | zero => exact (cone d k).zero_mem
  | add X Y _ _ hx hy => exact (cone d k).add_mem hx hy
  | smul r X _ hx => exact (cone d k).smul_mem r hx

private lemma avg_mem {d k : ℕ} {X : J d} (h : X ∈ cone d k) : avg X ∈ cone d k :=
  scale _ (by positivity) ((cone d k).sum_mem fun g _ ↦ perm_mem g h)

private lemma avg_eq {d : ℕ} (X : J d) (p q : B d) (t : G d) :
    avg X (Prod.map t t p) (Prod.map t t q) = avg X p q := by
  simp only [avg, Matrix.smul_apply, Matrix.sum_apply]; congr 1
  exact Equiv.sum_comp (Equiv.mulRight t) (fun g : G d ↦ perm g X p q)

private lemma avg_zero {d : ℕ} (X : J d) (i j k l : Fin d)
    (h : ¬((i = j ∧ k = l) ∨ (i = k ∧ j = l))) : avg (mask X) (i, j) (k, l) = 0 := by
  have zero (g : G d) : perm g (mask X) (i, j) (k, l) = 0 := by
    simp [perm, mask, Prod.mk.injEq, g.injective.eq_iff, h]
  simp only [avg, Matrix.smul_apply, Matrix.sum_apply, zero, Finset.sum_const_zero, smul_zero]

/-- Three entry classes: matching populations, matching coherences, and other populations. -/
private def shape {d : ℕ} (u v w : ℂ) : J d := of fun p q ↦
  if p = q then (if p.1 = p.2 then u else w) else (if p.1 = p.2 ∧ q.1 = q.2 then v else 0)

private lemma exists_shape {d : ℕ} (hd : 2 ≤ d) (X : J d) :
    ∃ u v w, avg (mask X) = shape u v w := by
  let a : Fin d := ⟨0, by omega⟩; let b : Fin d := ⟨1, by omega⟩
  have ne : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a, b] at this
  let Y := avg (mask X)
  refine ⟨Y (a, a) (a, a), Y (a, a) (b, b), Y (a, b) (a, b), ?_⟩
  have align (i j : Fin d) (h : i ≠ j) : ∃ g : G d, g i = a ∧ g j = b := by
    let t := Equiv.swap i a
    have ti : t i = a := Equiv.swap_apply_left ..
    have h' : t j ≠ a := fun z ↦ h (t.injective (ti.trans z.symm))
    exact ⟨t.trans (Equiv.swap (t j) b),
      by simp [ti, Equiv.swap_apply_of_ne_of_ne h'.symm ne], by simp⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases pq : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj pq
    by_cases ij : i = j
    · subst j; simp only [shape, of_apply, ite_true]
      have e := avg_eq (mask X) (i, i) (i, i) (Equiv.swap i a)
      simpa using e.symm
    · simp only [shape, of_apply, ite_true, ij, ite_false]; obtain ⟨g, hi, hj⟩ := align i j ij
      simpa [hi, hj] using (avg_eq (mask X) (i, j) (i, j) g).symm
  · by_cases pair : i = j ∧ k = l
    · obtain ⟨rfl, rfl⟩ := pair; obtain ⟨g, hi, hk⟩ := align i k (by grind)
      simp only [shape, of_apply, pq, ite_false, and_self, ite_true]
      simpa [hi, hk] using (avg_eq (mask X) (i, i) (k, k) g).symm
    · simp only [shape, of_apply, pq, pair, ite_false]; exact avg_zero _ _ _ _ _ (by grind)

private lemma sum_ne {d : ℕ} (i : Fin d) (u v : ℂ) :
    (∑ j : Fin d, if i = j then u else v) = u + ((d : ℂ) - 1) * v := by
  classical
  calc _ = ∑ j : Fin d, (v + if i = j then u - v else 0) := by
             apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
       _ = _ := by simp [Finset.sum_add_distrib]; ring

private lemma shape_mom {d : ℕ} (u v w : ℂ) :
    total (shape (d := d) u v w) = d * (u + (d - 1) * w) ∧
    bell (shape (d := d) u v w) = d * (u + (d - 1) * v) ∧
    diagPop (shape (d := d) u v w) = d * u := by
  constructor
  · simp [total, Matrix.trace, shape, Fintype.sum_prod_type, sum_ne]; ring
  constructor
  · simp [bell, shape, sum_ne]; ring
  · simp [diagPop, shape]

private lemma avg_mom {d : ℕ} (X : J d) : total (avg (mask X)) = total X ∧
    bell (avg (mask X)) = bell X ∧ diagPop (avg (mask X)) = diagPop X := by
  let Y := mask X
  have tr (g : G d) : total (perm g Y) = total X := by
    unfold total Matrix.trace
    simp only [Y, perm, mask, diag_apply, submatrix_apply, of_apply, or_true, ite_true]
    exact Equiv.sum_comp (g.prodCongr g) (fun p ↦ X p p)
  have be (g : G d) : bell (perm g Y) = bell X := by
    simp only [bell, Y, perm, mask, submatrix_apply, of_apply, Prod.map_apply,
      and_self, true_or, ite_true]
    calc _ = ∑ i, ∑ j, X (g i, g i) (j, j) := Finset.sum_congr rfl fun i _ ↦
               Equiv.sum_comp g (fun j ↦ X (g i, g i) (j, j))
         _ = _ := Equiv.sum_comp g (fun i ↦ ∑ j, X (i, i) (j, j))
  have di (g : G d) : diagPop (perm g Y) = diagPop X := by
    simp only [diagPop, Y, perm, mask, submatrix_apply, of_apply, Prod.map_apply, or_true, ite_true]
    exact Equiv.sum_comp g (fun i ↦ X (i, i) (i, i))
  have base (f : J d → ℂ) (l : J d →ₗ[ℝ] ℂ) (hl : ∀ A, f A = l A)
      (h : ∀ g : G d, f (perm g Y) = f X) :
      f (avg Y) = f X := by
    rw [hl, avg, map_smul, map_sum]; simp_rw [← hl, h]
    simp [Complex.real_smul, Fintype.card_ne_zero]
  exact ⟨base total (totL.restrictScalars ℝ) (fun _ ↦ rfl) tr,
    base bell (bellL.restrictScalars ℝ) (fun _ ↦ rfl) be,
    base diagPop (diagL.restrictScalars ℝ) (fun _ ↦ rfl) di⟩

/-- The isotropic operator written as a linear combination of the identity and Bell operator. -/
private def standard (d : ℕ) (f : ℂ) : J d :=
  let a := (1 - f) / ((d : ℂ) ^ 2 - 1)
  a • 1 + ((f - a) / d) • op (1 : M d)

/-- Only the three permutation-invariant classes of phase-balanced entries can be nonzero. -/
private def shaped {d : ℕ} (X : J d) : Prop := ∃ u v w, X = shape u v w

private lemma shaped_combo {d : ℕ} {X Y : J d} (hx : shaped X) (hy : shaped Y) (a b : ℝ) :
    shaped (a • X + b • Y) := by
  obtain ⟨u, v, w, rfl⟩ := hx; obtain ⟨u', v', w', rfl⟩ := hy
  refine ⟨a • u + b • u', a • v + b • v', a • w + b • w', ?_⟩
  ext p q; simp [shape]; split_ifs <;> simp

private lemma std_eq {d : ℕ} (f : ℂ) : standard d f =
    let a := (1 - f) / ((d : ℂ) ^ 2 - 1); let b := (f - a) / d; shape (a + b) b a := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [standard, shape, op, flat, vecMulVec_apply, Matrix.one_apply, Matrix.smul_apply,
    Prod.mk.injEq]; split_ifs <;> simp_all; grind

private lemma dimensions {d : ℕ} (hd : 2 ≤ d) :
    (d : ℂ) ≠ 0 ∧ (d : ℂ) - 1 ≠ 0 ∧ (d : ℂ) + 1 ≠ 0 ∧ (d : ℂ) ^ 2 - 1 ≠ 0 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have p : (0 : ℝ) < d := by linarith
  have m : (d : ℝ) - 1 ≠ 0 := by linarith
  have a : (d : ℝ) + 1 ≠ 0 := by linarith
  have sq : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  exact ⟨by exact_mod_cast p.ne', by exact_mod_cast m, by exact_mod_cast a, by exact_mod_cast sq⟩

private lemma std_mom {d : ℕ} (hd : 2 ≤ d) (f : ℂ) : total (standard d f) = 1 ∧
    bell (standard d f) = d * f ∧ diagPop (standard d f) = (d * f + 1) / (d + 1) := by
  obtain ⟨nz, m, a, sq⟩ := dimensions hd
  rw [std_eq]; dsimp only; obtain ⟨t, b, u⟩ := shape_mom (d := d)
    ((1 - f) / ((d : ℂ) ^ 2 - 1) + (f - (1 - f) / ((d : ℂ) ^ 2 - 1)) / d)
    ((f - (1 - f) / ((d : ℂ) ^ 2 - 1)) / d) ((1 - f) / ((d : ℂ) ^ 2 - 1))
  rw [t, b, u]; refine ⟨?_, ?_, ?_⟩ <;> field_simp [nz, sq, a] <;> ring

private lemma unique {d : ℕ} (hd : 2 ≤ d) (f : ℂ) (X : J d) (hX : shaped X)
    (T : total X = 1) (B : bell X = d * f) (P : diagPop X = (d * f + 1) / (d + 1)) :
    X = standard d f := by
  have hY : shaped (standard d f) := ⟨_, _, _, std_eq f⟩
  obtain ⟨u, v, w, rfl⟩ := hX; obtain ⟨x, y, z, e⟩ := hY
  obtain ⟨t, b, p⟩ := std_mom hd f; rw [e] at t b p ⊢
  have t' := T.trans t.symm; have b' := B.trans b.symm; have p' := P.trans p.symm
  obtain ⟨tz, bz, pz⟩ := shape_mom (d := d) x y z; obtain ⟨tw, bw, pw⟩ := shape_mom (d := d) u v w
  rw [pw, pz] at p'; rw [bw, bz] at b'; rw [tw, tz] at t'
  obtain ⟨nz, ne, _, _⟩ := dimensions hd
  obtain rfl := mul_left_cancel₀ nz p'
  have ey := mul_left_cancel₀ ne (add_left_cancel (mul_left_cancel₀ nz b'))
  have ez := mul_left_cancel₀ ne (add_left_cancel (mul_left_cancel₀ nz t'))
  rw [ey, ez]

private lemma combo {d : ℕ} (a b : ℝ) (X Y : J d) (f : J d →ₗ[ℂ] ℂ) :
    f (a • X + b • Y) = (a : ℂ) * f X + (b : ℂ) * f Y := by
  rw [map_add]; simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_eq_mul]; rfl

/-- Conjugate a coefficient matrix by the normalized discrete Fourier matrix. -/
private def rot {d : ℕ} (A : M d) : M d :=
  let H := MathlibExt.QuantumInformation.Finite.QuantumFourierTransform.qftMatrix d
  H * A * Hᴴ

/-- Normalized discrete Fourier matrix in dimension $d$. -/
private abbrev H (d : ℕ) := MathlibExt.QuantumInformation.Finite.QuantumFourierTransform.qftMatrix d
private lemma unitH (d : ℕ) : (H d)ᴴ * H d = 1 := mem_unitaryGroup_iff'.mp
  (MathlibExt.QuantumInformation.Finite.QuantumFourierTransform.qftMatrix_mem_unitaryGroup d)
private lemma flatH {d : ℕ} (i j : Fin d) : H d i j * star (H d i j) = (d : ℂ)⁻¹ := by
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold H MathlibExt.QuantumInformation.Finite.QuantumFourierTransform.qftMatrix
  simp only [of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have ex : ‖Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * j / d)‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  rw [ex, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; push_cast; rfl

private lemma rot_trace {d : ℕ} (A : M d) : (rot A).trace = A.trace := by
  simp only [rot, trace_mul_cycle (H d) A (H d)ᴴ, unitH, one_mul]
private lemma rot_total {d : ℕ} (A : M d) : total (op (rot A)) = total (op A) := by
  rw [total_op, total_op]; change ((H d * A * (H d)ᴴ) * (H d * A * (H d)ᴴ)ᴴ).trace = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have eq : H d * A * (H d)ᴴ * (H d * (Aᴴ * (H d)ᴴ)) = H d * (A * Aᴴ) * (H d)ᴴ := by
    calc _ = H d * A * ((H d)ᴴ * H d) * Aᴴ * (H d)ᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [unitH, mul_one]; simp only [Matrix.mul_assoc]
  rw [eq]; exact rot_trace _

-- The two moment conditions on the seed determine the required damping of the diagonal moment.
private lemma seed {d k : ℕ} (hd : 2 ≤ d) (A : M d) (hk : A.rank ≤ k) (m f : ℝ) (hm : 0 < m)
    (tr : total (op A) = m) (ov : bell (op A) = (m : ℂ) * d * f)
    (pop : diagPop (op A) + (d : ℂ) * diagPop (op (rot A)) = (m : ℂ) * (d * f + 1)) :
    standard d f ∈ cone d k := by
  let X := avg (mask (op A)); let Y := avg (mask (op (rot A)))
  let a := ((d + 1 : ℝ) * m)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ry : (rot A).rank ≤ k := (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans hk)
  have mem := (cone d k).add_mem (scale a ha (avg_mem (mask_mem A hk)))
    (scale (d * a) (mul_nonneg (Nat.cast_nonneg _) ha) (avg_mem (mask_mem (rot A) ry)))
  have tX : total X = m := (avg_mom _).1.trans tr
  have tY : total Y = m := (avg_mom _).1.trans ((rot_total A).trans tr)
  have bX : bell X = (m : ℂ) * d * f := (avg_mom _).2.1.trans ov
  have bY : bell Y = (m : ℂ) * d * f := by rw [(avg_mom _).2.1, bell_op, rot_trace, ← bell_op, ov]
  have sX : shaped X := exists_shape hd _; have sY : shaped Y := exists_shape hd _
  have ma : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have dd := (dimensions hd).2.2.1
  have eq : a • X + ((d : ℝ) * a) • Y = standard d f := by
    apply unique hd _ _ (shaped_combo sX sY ..)
    · change totL _ = _; rw [combo]; change _ * (total X) + _ * (total Y) = _; rw [tX, tY]
      dsimp [a]; push_cast; field_simp [dd, ma]; ring
    · change bellL _ = _; rw [combo]; change _ * (bell X) + _ * (bell Y) = _; rw [bX, bY]
      dsimp [a]; push_cast; field_simp [dd, ma]; ring
    · change diagL _ = _; rw [combo]; change _ * (diagPop X) + _ * (diagPop Y) = _
      rw [(avg_mom (op A)).2.2, (avg_mom (op (rot A))).2.2]; push_cast
      calc _ = (a : ℂ) * (diagPop (op A) + d * diagPop (op (rot A))) := by ring
           _ = _ := by rw [pop]; dsimp [a]; push_cast; field_simp [dd, ma]
  exact eq ▸ mem

/-- The diagonal matrix retaining the first $k$ coordinates. -/
private def partialId (d k : ℕ) : M d := diagonal (fun i ↦ if i.val < k then 1 else 0)
private lemma count {d k : ℕ} (kd : k ≤ d) :
    (∑ i : Fin d, if i.val < k then (1 : ℂ) else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then (1 : ℂ) else 0)]
  have e : (Finset.range d).filter (· < k) = Finset.range k := by ext i; simp; omega
  simp [e]

private lemma boundary {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (kd : k ≤ d) :
    standard d (((k : ℝ) / d : ℝ) : ℂ) ∈ cone d k := by
  let A := partialId d k
  have sum := count kd
  have hyp : A.rank ≤ k := by
    rw [show A = diagonal (fun i : Fin d ↦ if i.val < k then (1 : ℂ) else 0) from rfl,
      rank_diagonal]
    let e : {i : Fin d // (if i.val < k then (1 : ℂ) else 0) ≠ 0} ↪ Fin k :=
      ⟨fun i ↦ ⟨i.val.val, by simpa using i.2⟩,
       fun i j h ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin k ↦ x.val) h))⟩
    simpa using Fintype.card_le_of_embedding e
  have tt : A.trace = k := by simpa [A, partialId, Matrix.trace] using sum
  have norm : total (op A) = k := by
    rw [total_op]; convert tt using 2; ext i j
    by_cases h : i = j <;> by_cases h2 : j.val < k <;>
      simp [A, partialId, diagonal_conjTranspose, h, h2]
  have dd : diagPop (op A) = k := by
    rw [diag_op, ← sum]; apply Finset.sum_congr rfl; intro i _
    by_cases h : i.val < k <;> simp [A, partialId, h]
  have rotDiag (i) : rot A i i = (k : ℂ) / d := by
    change ((H d * A) * (H d)ᴴ) i i = _
    rw [Matrix.mul_apply]; simp only [A, partialId, Matrix.mul_diagonal, conjTranspose_apply]
    calc _ = (∑ j : Fin d, if j.val < k then (1 : ℂ) else 0) * (d : ℂ)⁻¹ := by
               rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; split_ifs
               · simpa only [mul_one, one_mul] using flatH i j
               · simp
         _ = _ := by rw [sum, div_eq_mul_inv]
  have nz := (dimensions hd).1
  apply seed hd A hyp k ((k : ℝ) / d) (by exact_mod_cast (show 0 < k by omega))
  · simpa using norm
  · rw [bell_op, tt]; push_cast; simp; field_simp
  · rw [dd, diag_op]; simp only [rotDiag]; push_cast; simp [Fintype.card_fin]; field_simp; ring

private lemma bottom {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) : standard d 0 ∈ cone d k := by
  let i : Fin d := ⟨0, by omega⟩; let j : Fin d := ⟨1, by omega⟩
  have ne : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i, j] at this
  let A : M d := single i j 1
  have rank : A.rank ≤ k := by
    rw [show A = vecMulVec (Pi.single i 1) (Pi.single j 1) from
      single_eq_single_vecMulVec_single ..]
    exact (rank_vecMulVec_le ..).trans hk
  have rd (b : Fin d) : rot A b b = H d b i * star (H d b j) := by
    simp [rot, A, Matrix.mul_apply, Matrix.single, conjTranspose_apply, ite_and]
  apply seed hd A rank 1 0 (by norm_num)
  · simp [total_op, A, Matrix.single, Matrix.trace, Matrix.mul_apply, conjTranspose_apply, ite_and]
  · rw [bell_op, show A.trace = 0 from trace_single_eq_of_ne i j 1 ne]; simp
  · have dd : diagPop (op A) = 0 := by simp [diag_op, A, Matrix.single, ite_and, Ne.symm ne]
    rw [dd, diag_op]; simp only [rd, star_mul', star_star]
    have term (b : Fin d) :
        H d b i * star (H d b j) * (star (H d b i) * H d b j) = ((d : ℂ)⁻¹) ^ 2 := by
      calc _ = (H d b i * star (H d b i)) * (H d b j * star (H d b j)) := by ring
           _ = _ := by rw [flatH, flatH, sq]
    simp_rw [term]; simp; field_simp

private lemma interpolate {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (kd : k ≤ d) (F : ℝ)
    (hf : 0 ≤ F) (hF : F ≤ k / (d : ℝ)) : standard d (F : ℂ) ∈ cone d k := by
  let r := k / (d : ℝ)
  have rd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have rk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < r := div_pos rk rd
  let z := F / r
  have hz : 0 ≤ z := div_nonneg hf hr.le
  have hz' : z ≤ 1 := (div_le_one hr).mpr hF
  have affine (z r : ℂ) : (1 - z) • standard d 0 + z • standard d r = standard d (z * r) := by
    unfold standard; simp only [smul_add, smul_smul]; rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring
  have eq : (1 - z) • standard d 0 + z • standard d (r : ℂ) = standard d F := by
    have zz : (z : ℂ) * (r : ℂ) = (F : ℂ) := by exact_mod_cast div_mul_cancel₀ F hr.ne'
    change (((1 - z : ℝ) : ℂ) • standard d 0) + ((z : ℂ) • standard d (r : ℂ)) = standard d (F : ℂ)
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← zz]; exact affine _ _
  rw [← eq]; exact (cone d k).add_mem (scale _ (sub_nonneg.mpr hz') (bottom hd hk))
    (scale _ hz (boundary hd hk kd))

private lemma psd_state (d : ℕ) (hd : 2 ≤ d) (F : Set.Icc (0 : ℝ) 1) :
    ∃ ρ : MState (B d), ρ.m = standard d (F : ℝ) := by
  have dep : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have mem := interpolate (k := d) hd (by omega) le_rfl F F.2.1 (by simp [div_self dep])
  have pos {X : J d} (h : X ∈ cone d d) : X.PosSemidef := by
    induction h using Submodule.span_induction with
    | mem X e => obtain ⟨A, rfl⟩ := e; exact .outer_self_conj _
    | zero => exact .zero
    | add _ _ _ _ p q => exact p.add q
    | smul r _ _ p => exact p.smul (show 0 ≤ (r : ℝ) from r.2)
  have h := pos mem
  refine ⟨⟨⟨_, h.isHermitian⟩, HermitianMat.zero_le_iff.mpr h, ?_⟩, rfl⟩
  change (total (standard d (F : ℝ))).re = 1; rw [(std_mom hd _).1]; rfl

/-- **Isotropic density state.** The maximally entangled projector has weight $F$, and the
remaining weight is distributed uniformly on its orthogonal complement: with $P$ the normalized
maximally entangled projector, $\rho_F=FP+(1-F)(I-P)/(d^2-1)$.

Source: B. M. Terhal and P. Horodecki, *Schmidt number for density matrices*, Phys. Rev. A 61
(2000), no. 4, 040301, [DOI](https://doi.org/10.1103/PhysRevA.61.040301), read in
[arXiv:quant-ph/9911117v4, p. 2, Eq. (6)](https://arxiv.org/pdf/quant-ph/9911117v4#page=2). -/
public def isotropic (d : ℕ) (hd : 2 ≤ d) (F : Set.Icc (0 : ℝ) 1) : MState (Fin d × Fin d) :=
  (psd_state d hd F).choose

private lemma iso_matrix (d : ℕ) (hd : 2 ≤ d) (F : Set.Icc (0 : ℝ) 1) :
    (isotropic d hd F).m = standard d (F : ℝ) := (psd_state d hd F).choose_spec

/-- **Isotropic state in terms of the maximally entangled projector.** If $P$ is the density
matrix of the normalized maximally entangled ket, the matrix of $\rho_F$ is
$FP+(1-F)(I-P)/(d^2-1)$.

Source: B. M. Terhal and P. Horodecki, *Schmidt number for density matrices*, Phys. Rev. A 61
(2000), no. 4, 040301, [DOI](https://doi.org/10.1103/PhysRevA.61.040301), read in
[arXiv:quant-ph/9911117v4, Eq. (6), p. 2](https://arxiv.org/pdf/quant-ph/9911117v4#page=2). -/
public lemma isotropic_matrix {d : ℕ} (hd : 2 ≤ d) (F : Set.Icc (0 : ℝ) 1) :
    letI : NeZero d := ⟨by omega⟩
    let P := (MState.pure (Ket.MES (Fin d))).m
    (isotropic d hd F).m = (F : ℝ) • P + ((1 - (F : ℝ)) / ((d : ℝ) ^ 2 - 1)) • (1 - P) := by
  let : NeZero d := ⟨by omega⟩
  dsimp only; let P := (MState.pure (Ket.MES (Fin d))).m
  have e : P = (d : ℂ)⁻¹ • op (1 : M d) := by
    have sq : (Real.sqrt d : ℂ) ^ 2 = d := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
    ext ⟨i, j⟩ ⟨l, k⟩; change (MState.pure _).m _ _ = _; rw [MState.pure_apply]
    have roots : (↑(Real.sqrt d) : ℂ)⁻¹ * (↑(Real.sqrt d) : ℂ)⁻¹ = (d:ℂ)⁻¹ := by
      rw [← mul_inv, ← sq]; ring
    by_cases h : i = j <;> by_cases g : l = k <;>
      simp [Ket.MES, Ket.apply, op, flat, vecMulVec_apply, Matrix.smul_apply, h, g, roots]
  change _ = (((F : ℝ) : ℂ) • P) + ((((1 - (F : ℝ)) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 - P))
  rw [e, iso_matrix]; push_cast; unfold standard; module

private lemma trace_bound {d : ℕ} (ψ : Ket (B d)) : ‖(coef ψ).trace‖^2 ≤ (coef ψ).rank := by
  classical
  let A := coef ψ
  obtain ⟨U, V, s, hs, _, hz, rep⟩ := Matrix.exists_unitaryGroup_rectangularDiagonal_antitone d d A
  let D := diagonal (fun j ↦ (s j : ℂ))
  have eq : A = U.val * D * V.valᴴ := by
    convert rep using 3
    ext i j
    simp [D, diagonal_apply, Fin.ext_iff]; split_ifs <;> simp_all; grind
  let P := Finset.univ.filter (fun i ↦ s i ≠ 0)
  have card : A.rank = P.card := by
    rw [eq]; change ((U.val * D) * (star V : unitaryGroup (Fin d) ℂ).val).rank = _
    rw [rank_mul_eq_left_of_isUnit_det _ _ (UnitaryGroup.det_isUnit (star V)),
      rank_mul_eq_right_of_isUnit_det _ _ (UnitaryGroup.det_isUnit U),
      rank_diagonal, Fintype.card_subtype]
    simp [P]
  have sumsq := Matrix.sum_sq_singularValues_eq_sum_sq_norm_of_svd A U.2 V.2 hz rep
  have norm : ∑ i, (s i) ^ 2 = 1 := by
    rw [sumsq]; exact (Fintype.sum_prod_type (fun p : B d ↦ ‖ψ p‖^2)).symm.trans ψ.normalized'
  have sqP : ∑ i ∈ P, (s i) ^ 2 = 1 := by simpa [P, Finset.sum_filter_of_ne] using norm
  have tr : ‖A.trace‖ ≤ ∑ i ∈ P, s i := by
    rw [eq, trace_mul_cycle]; change ‖((V.valᴴ * U.val) * D).trace‖ ≤ _
    calc _ ≤ ∑ i, ‖(V.valᴴ * U.val) i i * (s i : ℂ)‖ := by
               simpa [D, Matrix.trace, Matrix.mul_diagonal] using
                 norm_sum_le (s := Finset.univ) (f := fun i ↦ (V.valᴴ * U.val) i i * (s i : ℂ))
         _ ≤ ∑ i, s i := by
               apply Finset.sum_le_sum; intro i _
               rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs i)]
               exact mul_le_of_le_one_left (hs _) (entry_norm_bound_of_unitary (star V * U).2 i i)
         _ = _ := (Finset.sum_filter_ne_zero Finset.univ).symm
  have cs := sq_sum_le_card_mul_sum_sq (s := P) (f := s)
  rw [sqP, mul_one, ← card] at cs
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ hs i)).mpr tr |>.trans cs

/-- **Terhal–Horodecki criterion.** In dimension $d\ge2$, an isotropic state of maximally
entangled overlap $F$ is a finite convex mixture of pure states of Schmidt rank at most $k$
if and only if $F\le k/d$, for $1\le k\le d$. Equality and zero overlap are included.

Source: B. M. Terhal and P. Horodecki, *Schmidt number for density matrices*, Phys. Rev. A 61
(2000), no. 4, 040301, [DOI](https://doi.org/10.1103/PhysRevA.61.040301), read in
[arXiv:quant-ph/9911117v4, Theorem 2, p. 3](https://arxiv.org/pdf/quant-ph/9911117v4#page=3),
with Lemma 1 and (4)–(6) on p. 2 and (9)–(11) on p. 3. The authors use Haar averaging at the
upper boundary and note separability at zero. The finite-ensemble construction at both endpoints
is proved here.
-/
public theorem hasSchmidtNumberLE_isotropic_iff {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (kd : k ≤ d)
    (F : Set.Icc (0 : ℝ) 1) : HasSchmidtNumberLE (isotropic d hd F) k ↔ (F : ℝ) ≤ k / (d : ℝ) := by
  constructor
  · rintro ⟨n, w, ψ, hp, sum, rank, eq⟩
    let L := Complex.reCLM.toLinearMap.comp ((bellL (d := d)).restrictScalars ℝ)
    have e := congrArg L eq
    have be : bell (isotropic d hd F).m = (d : ℂ) * (F : ℝ) := by
      rw [iso_matrix, (std_mom hd _).2.1]
    have each (i) : (bell ((MState.pure (ψ i)).m)).re ≤ k := by
      rw [pure_op, bell_op]; change ((_ * (starRingEnd ℂ) _ : ℂ)).re ≤ _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; exact
        (trace_bound (ψ i)).trans (Nat.cast_le.mpr (rank i))
    rw [map_sum] at e; simp only [map_smul, smul_eq_mul] at e
    have er : (d : ℝ) * F = ∑ i, w i * (bell ((MState.pure (ψ i)).m)).re := by
      change (bell (isotropic d hd F).m).re = ∑ i, w i * (bell (MState.pure (ψ i)).m).re at e
      rw [be] at e
      simpa only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.natCast_im,
        zero_mul, sub_zero] using e
    apply (le_div_iff₀ (by exact_mod_cast (show d > 0 by omega) : 0 < (d : ℝ))).mpr
    calc _ = ∑ i, w i * (bell ((MState.pure (ψ i)).m)).re := by rw [mul_comm]; exact er
         _ ≤ ∑ i, w i * (k : ℝ) :=
           Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (each i) (hp i)
         _ = _ := by rw [← Finset.sum_mul, sum, one_mul]
  · intro bound; apply (cone_iff _).mp; rw [iso_matrix]; exact interpolate hd hk kd F F.2.1 bound

end PhyslibExt.QuantumInfo.IsotropicSchmidt

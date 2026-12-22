/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Many-copy discrimination of the extremal Werner states

A one-way local basis comparison reaches the minimum error allowed by positive partial transpose.

## i. Overview

Alice and Bob receive $n$ identical copies of either the normalized symmetric Werner state $S$
or the normalized antisymmetric state $A$ on $\mathbb C^d\otimes\mathbb C^d$, with $d\ge2$.
The prior of $S$ is $p$. A binary measurement has effects $E$ and $I-E$; the outcome $E$ guesses
$A$. Both effects must be positive before and after transposing **all of Bob's coordinates**.
Entangled measurements across copies are not excluded.

The minimum error is $\min\{p[(d-1)/(d+1)]^n,1-p\}$. For the first branch, both parties measure
each copy in the same basis. Alice sends her symbols to Bob, who guesses $A$ only if the symbols
differ at every site. The other branch always guesses $S$. The exact minimum is over PPT effects;
attainment is by these explicit local rules, not by an abstract model of all LOCC protocols.

## ii. Key results

* `WernerPPT.normalized_copies` gives positivity and trace one for both many-copy states.
* `WernerPPT.comparison_rates` computes the two conditional probabilities for the local test.
* `WernerPPT.minimum_error` gives the least prior-weighted error and an attaining effect.

## iii. Table of contents

* A. Partial transposition and tensor powers
* B. Single-copy Werner states
* C. Local comparison and the PPT lower bound
* D. Optimal error and attainment

## iv. References

W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination of
bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2](https://arxiv.org/pdf/0710.4113v2), (11)–(17) and Proposition 1, pp. 3–4;
(22)–(23), p. 5; Proposition 3 and Corollary 4, (41)–(42), p. 6. They give both the finite-copy
optimum and the attaining local protocol. The tensor-positivity argument below works with the
full binary effect without invoking a linear-program solver.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix Kronecker MatrixOrder ComplexOrder

namespace WernerPPT

/-! ## A. Partial transposition and tensor powers -/

/-- Square complex matrices on an equal-dimension bipartite index. -/
private abbrev Q (J : Type*) :=
  Matrix (J × J) (J × J) ℂ

/-- **Partial transpose on Bob's register.** In the computational product basis this sends
$M_{ab,a'b'}$ to $M_{ab',a'b}$. The labels $a,b$ may themselves be entire words; in that case
all of Bob's coordinates are transposed together. This operation does not conjugate entries.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, (11), p. 3](https://arxiv.org/pdf/0710.4113v2#page=3). -/
def partialTranspose {J : Type*} (M : Matrix (J × J) (J × J) ℂ) : Matrix (J × J) (J × J) ℂ :=
  .of fun x y ↦ M (x.1, y.2) (y.1, x.2)

/-- Involution on two bipartite indices that exchanges their Bob coordinates. -/
private def exch (J : Type*) : ((J × J) × (J × J)) ≃ ((J × J) × (J × J)) :=
  ⟨fun x ↦ ((x.1.1, x.2.2), (x.2.1, x.1.2)), fun x ↦ ((x.1.1, x.2.2), (x.2.1, x.1.2)),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma pt_trace {J : Type*} [Fintype J] (A B : Q J) :
    (partialTranspose A * partialTranspose B).trace = (A * B).trace := by
  let f := fun z : (J × J) × (J × J) ↦ A z.1 z.2 * B z.2 z.1
  have h := Equiv.sum_comp (exch J) f; simp only [Fintype.sum_prod_type] at h
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, partialTranspose,
    Matrix.of_apply, f, exch, Equiv.coe_fn_mk] using h

private lemma pt_one {J : Type*} [DecidableEq J] : partialTranspose (1 : Q J) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [partialTranspose, Matrix.one_apply, Prod.mk.injEq, eq_comm]

private lemma pos_pair {K : Type*} [Fintype K] {A B : Matrix K K ℂ}
    (h : A.PosSemidef) (g : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [ha, Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle]
  exact (g.mul_mul_conjTranspose_same a).trace_nonneg.1

/-- Separate the first local symbol on each side while retaining the Alice–Bob cut. -/
private def shift {J : Type*} (n : ℕ) :
    ((Fin (n + 1) → J) × (Fin (n + 1) → J)) ≃ (((Fin n → J) × (Fin n → J)) × (J × J))
    where
  toFun x := ((fun i ↦ x.1 i.succ, fun i ↦ x.2 i.succ), (x.1 0, x.2 0))
  invFun x := (Fin.cons x.2.1 x.1.1, Fin.cons x.2.2 x.1.2)
  left_inv x := by ext i <;> refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
  right_inv x := by rcases x with ⟨⟨a, b⟩, ⟨u, v⟩⟩; simp

/-- **Copies grouped by party.** The $n$-copy operator has entries given by the product of
the $n$ single-copy entries. Its row and column labels each consist of Alice's entire word
and Bob's entire word. For $n=0$ the empty product is one.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, (14)–(17), pp. 3–4](https://arxiv.org/pdf/0710.4113v2#page=4). -/
def tensorPower {J : Type*} (M : Matrix (J × J) (J × J) ℂ) (n : ℕ) :
    Matrix ((Fin n → J) × (Fin n → J)) ((Fin n → J) × (Fin n → J)) ℂ :=
  .of fun x y ↦ ∏ i, M (x.1 i, x.2 i) (y.1 i, y.2 i)

private lemma copies_succ {J : Type*} (A : Q J) (n : ℕ) :
    tensorPower A (n + 1) = (tensorPower A n ⊗ₖ A).submatrix (shift n) (shift n) := by
  ext i j
  simp [tensorPower, shift, Fin.prod_univ_succ, mul_comm]

private lemma copies_zero {J : Type*} [DecidableEq J] (A : Q J) : tensorPower A 0 = 1 := by
  ext x y; simp [tensorPower, Matrix.one_apply, Subsingleton.elim x y]

private lemma copies_psd {J : Type*} {A : Q J} (h : A.PosSemidef) (n : ℕ) :
    (tensorPower A n).PosSemidef := by
  classical
  induction n with
  | zero => rw [copies_zero]; exact .one
  | succ n ih => rw [copies_succ]; exact (ih.kronecker h).submatrix _

private lemma tr_sub {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (M : Matrix Y Y ℂ) :
    (M.submatrix e e).trace = M.trace :=
  Equiv.sum_comp e (fun i ↦ M i i)

private lemma tr_copies {J : Type*} [Fintype J] (A : Q J) (n : ℕ) :
    (tensorPower A n).trace = A.trace ^ n := by
  classical
  induction n with
  | zero => rw [copies_zero]; simp
  | succ n ih => rw [copies_succ, tr_sub, Matrix.trace_kronecker, ih, pow_succ]

private lemma paired {J : Type*} [Fintype J] (A B : Q J) (n : ℕ) :
    (tensorPower A n * tensorPower B n).trace = (A * B).trace ^ n := by
  classical
  induction n with
  | zero => rw [copies_zero, copies_zero]; simp
  | succ n ih =>
    rw [copies_succ, copies_succ, Matrix.submatrix_mul_equiv, tr_sub, ←
      Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ih, pow_succ]

private lemma pt_copies {J : Type*} (A : Q J) (n : ℕ) :
    partialTranspose (tensorPower A n) = tensorPower (partialTranspose A) n :=
  rfl

private lemma copies_scale {J : Type*} (r : ℝ) (A : Q J) (n : ℕ) :
    tensorPower (r • A) n = r ^ n • tensorPower A n := by
  ext i j
  simp [tensorPower, Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib]

-- Pair the positive sum and difference factors to propagate both order bounds.
private lemma step {J K : Type*} {A B : Q J} {X Y : Q K} (hA : (A + B).PosSemidef)
    (hB : (A - B).PosSemidef) (hX : (X + Y).PosSemidef) (hY : (X - Y).PosSemidef) :
    ((A ⊗ₖ X) + (B ⊗ₖ Y)).PosSemidef ∧ ((A ⊗ₖ X) - (B ⊗ₖ Y)).PosSemidef := by
  constructor
  · convert
      ((hA.kronecker hX).add (hB.kronecker hY)).smul (by norm_num : 0 ≤ (1 / 2 : ℝ)) using
      1
    ext i j; simp [Matrix.smul_apply, Complex.real_smul]; ring
  · convert
      ((hA.kronecker hY).add (hB.kronecker hX)).smul (by norm_num : 0 ≤ (1 / 2 : ℝ)) using
      1
    ext i j; simp [Matrix.smul_apply, Complex.real_smul]; ring

private lemma tensor_cert {J : Type*} {X Y : Q J} (h : (X + Y).PosSemidef)
    (g : (X - Y).PosSemidef) (n : ℕ) :
    (tensorPower X n + tensorPower Y n).PosSemidef ∧
      (tensorPower X n - tensorPower Y n).PosSemidef := by
  classical
  induction n with
  | zero =>
    rw [copies_zero, copies_zero]
    exact
      ⟨Matrix.PosSemidef.one.add .one, by
        simpa using (Matrix.PosSemidef.zero : (0 : Q (Fin 0 → J)).PosSemidef)⟩
  | succ n ih =>
    rw [copies_succ, copies_succ]
    exact ⟨(step ih.1 ih.2 h g).1.submatrix _, (step ih.1 ih.2 h g).2.submatrix _⟩

/-! ## B. Single-copy Werner states -/

/-- Single-party labels at dimension $d$. -/
private abbrev J (d : ℕ) :=
  Fin d

/-- **Flip on a bipartite system.** The unitary $F$ exchanges the local $d$-dimensional
systems: $F|a,b\rangle=|b,a\rangle$. Its two eigenspaces define the extremal Werner states.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, pp. 3–5, (13), (17), (22)–(23)](https://arxiv.org/pdf/0710.4113v2#page=5). -/
def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  .of fun x y ↦ if x.swap = y then 1 else 0

/-- Unnormalized positive operator on the symmetric subspace. -/
private def plus (d : ℕ) : Q (J d) :=
  1 + swapMatrix d

/-- Unnormalized positive operator on the antisymmetric subspace. -/
private def minus (d : ℕ) : Q (J d) :=
  1 - swapMatrix d

/-- Symmetric-state normalization for the unhalved operator. -/
private def s (d : ℕ) : ℝ :=
  ((d : ℝ) * (d + 1))⁻¹

/-- Antisymmetric-state normalization for the unhalved operator. -/
private def m (d : ℕ) : ℝ :=
  ((d : ℝ) * (d - 1))⁻¹

/-- **Symmetric extremal Werner state.** For $d\ge2$, $S=(I+F)/(d(d+1))$ is the density
matrix obtained by normalizing the projector $(I+F)/2$ onto the symmetric subspace.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, pp. 3–5, (13), (17), (22)–(23)](https://arxiv.org/pdf/0710.4113v2#page=5). -/
def symmetricState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((d : ℝ) * (d + 1))⁻¹ • (1 + swapMatrix d)

private lemma symForm (d : ℕ) : symmetricState d = s d • plus d := rfl

/-- **Antisymmetric extremal Werner state.** For $d\ge2$, $A=(I-F)/(d(d-1))$ is the density
matrix obtained by normalizing the projector $(I-F)/2$ onto the antisymmetric subspace.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, pp. 3–5, (13), (17), (22)–(23)](https://arxiv.org/pdf/0710.4113v2#page=5). -/
def antisymmetricState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((d : ℝ) * (d - 1))⁻¹ • (1 - swapMatrix d)

private lemma antiForm (d : ℕ) : antisymmetricState d = m d • minus d := rfl

/-- One-copy probability of a disagreement on symmetric input. -/
private def ratio (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) / (d + 1)

private lemma hs (d : ℕ) : 0 ≤ s d := by unfold s; positivity

private lemma hm {d : ℕ} (hd : 2 ≤ d) : 0 ≤ m d := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  unfold m; positivity

private lemma scale {d : ℕ} (hd : 2 ≤ d) : ratio d * m d = s d := by
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  unfold ratio s m; field_simp [sub_ne_zero.mpr h.ne', show (d : ℝ) ≠ 0 by linarith]

private lemma flipH (d : ℕ) : (swapMatrix d)ᴴ = swapMatrix d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [swapMatrix, Matrix.conjTranspose_apply, eq_comm, and_comm, Prod.mk.injEq]

private lemma flip2 (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single x.swap]
  · simp [swapMatrix, Matrix.one_apply]
  · intro z _ hz; simp [swapMatrix, Ne.symm hz]
  · simp

private lemma flip_pos (d : ℕ) : (plus d).PosSemidef ∧ (minus d).PosSemidef := by
  have f := flip2 d; constructor
  · have h : plus d = (1 / 2 : ℝ) • ((plus d)ᴴ * plus d) := by
      unfold plus
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, flipH, Matrix.add_mul,
        Matrix.mul_add, one_mul, mul_one, f]
      ext i j; simp [Complex.real_smul]; ring
    rw [h]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  · have h : minus d = (1 / 2 : ℝ) • ((minus d)ᴴ * minus d) := by
      unfold minus
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, flipH, Matrix.sub_mul,
        Matrix.mul_sub, one_mul, mul_one, f]
      ext i j; simp [Complex.real_smul]; ring
    rw [h]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)

private lemma trF (d : ℕ) : (swapMatrix d).trace = d := by
  change (∑ p : J d × J d, if p.swap = p then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]; simp [Prod.mk.injEq, eq_comm]

private lemma states {d : ℕ} (hd : 2 ≤ d) :
    (symmetricState d).PosSemidef ∧ (antisymmetricState d).PosSemidef ∧
      (symmetricState d).trace = 1 ∧ (antisymmetricState d).trace = 1 := by
  refine ⟨(flip_pos d).1.smul (hs _), (flip_pos d).2.smul (hm hd), ?_, ?_⟩ <;>
    have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  · rw [symForm, Matrix.trace_smul, plus, Matrix.trace_add, trF, Matrix.trace_one]
    simp [s, Complex.real_smul, Fintype.card_prod]; field_simp
  · have hdC : (d : ℂ) - 1 ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr h.ne' : (d : ℝ) - 1 ≠ 0)
    rw [antiForm, Matrix.trace_smul, minus, Matrix.trace_sub, trF, Matrix.trace_one]
    simp only [m, Complex.real_smul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one]
    field_simp [hdC, show (d : ℂ) ≠ 0 by exact_mod_cast (show d ≠ 0 by omega)]

/-- Unnormalized maximally entangled column, equal to one on matching indices. -/
private def omegaCol (d : ℕ) : Matrix (J d × J d) Unit ℂ :=
  .of fun x _ ↦ if x.1 = x.2 then 1 else 0

private lemma flip_pt (d : ℕ) : partialTranspose (swapMatrix d) = omegaCol d * (omegaCol d)ᴴ := by
  ext ⟨a, b⟩ ⟨c, e⟩
  by_cases h : a = b <;> by_cases g : c = e <;>
    simp [partialTranspose, swapMatrix, omegaCol, Matrix.mul_apply, Matrix.conjTranspose_apply,
      h, g,
      Prod.mk.injEq, eq_comm]

private lemma base_cert {d : ℕ} (hd : 2 ≤ d) :
    (partialTranspose (symmetricState d) +
      partialTranspose (ratio d • antisymmetricState d)).PosSemidef ∧
      (partialTranspose (symmetricState d) -
        partialTranspose (ratio d • antisymmetricState d)).PosSemidef := by
  have he : ratio d • antisymmetricState d = s d • minus d := by rw [antiForm, smul_smul, scale hd]
  have pp : partialTranspose (symmetricState d) +
      partialTranspose (ratio d • antisymmetricState d) = (2 * s d) • (1 : Q (J d)) := by
    rw [he, ← pt_one]; ext x y
    simp [partialTranspose, symForm, plus, minus, Complex.real_smul]; ring
  have pm : partialTranspose (symmetricState d) -
      partialTranspose (ratio d • antisymmetricState d) =
        (2 * s d) • partialTranspose (swapMatrix d) := by
    rw [he]; ext x y
    simp [partialTranspose, symForm, plus, minus, Complex.real_smul]; ring
  rw [pp, pm, flip_pt]; have h : 0 ≤ 2 * s d := mul_nonneg (by norm_num) (hs d)
  exact ⟨Matrix.PosSemidef.one.smul h, (Matrix.posSemidef_self_mul_conjTranspose _).smul h⟩

/-! ## C. Local comparison and the PPT lower bound -/

/-- **A binary PPT test.** Both effects $E,I-E$ are positive semidefinite and so are their
partial transposes. In the discrimination problem the outcome associated to $E$ declares the
antisymmetric hypothesis. The transpose is across the full Alice–Bob cut.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, (11), p. 3](https://arxiv.org/pdf/0710.4113v2#page=3), and the PPT
constraints leading to Proposition 3, pp. 4–6. -/
def IsPPTTest {K : Type*} [DecidableEq K] (E : Matrix (K × K) (K × K) ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef ∧
    (partialTranspose E).PosSemidef ∧ (partialTranspose (1 - E)).PosSemidef

/-- **Antisymmetric decision by local comparison.** The effect is the diagonal indicator
that Alice's and Bob's measured symbols differ at *every* site. If at least one pair agrees,
Bob declares the symmetric state. One message from Alice conveying her symbols suffices.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, Prop. 1, (12)–(17), pp. 3–4](https://arxiv.org/pdf/0710.4113v2#page=3). -/
def comparisonEffect (d n : ℕ) :
    Matrix ((Fin n → Fin d) × (Fin n → Fin d)) ((Fin n → Fin d) × (Fin n → Fin d)) ℂ :=
  Matrix.diagonal fun x ↦ if ∀ i, x.1 i ≠ x.2 i then 1 else 0

/-- Single-copy effect that accepts unequal basis symbols. -/
private def G (d : ℕ) : Q (J d) :=
  Matrix.diagonal fun x ↦ if x.1 ≠ x.2 then 1 else 0

private lemma pt_diag {K : Type*} [DecidableEq K] (a : K × K → ℂ) :
    partialTranspose (Matrix.diagonal a) = Matrix.diagonal a := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k <;> by_cases g : j = l <;>
    simp_all [partialTranspose, Matrix.diagonal_apply, Prod.mk.injEq, eq_comm]

private lemma read_ok (d n : ℕ) : IsPPTTest (comparisonEffect d n) := by
  let a := fun x : (Fin n → J d) × (Fin n → J d) ↦
    if ∀ i, x.1 i ≠ x.2 i then (1 : ℂ) else 0
  have eq : 1 - comparisonEffect d n = Matrix.diagonal (fun x ↦ 1 - a x) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]; rfl
  have h : (comparisonEffect d n).PosSemidef :=
    Matrix.PosSemidef.diagonal fun x ↦ by
      change 0 ≤ (if ∀ i, x.1 i ≠ x.2 i then (1 : ℂ) else 0); split <;> simp
  have g : (1 - comparisonEffect d n).PosSemidef := by
    rw [eq]; apply Matrix.PosSemidef.diagonal
    intro x; dsimp [a]; split <;> simp
  exact ⟨h, g, by simpa [comparisonEffect, pt_diag] using h, by simpa [eq, pt_diag] using g⟩

private lemma read_copy (d n : ℕ) : comparisonEffect d n = tensorPower (G d) n := by
  ext x y; by_cases h : x = y
  · subst y; by_cases g : ∀ i, x.1 i ≠ x.2 i
    · simp [tensorPower, G, comparisonEffect, g]
    · obtain ⟨i, hi⟩ := not_forall.mp g
      rw [show comparisonEffect d n x x = 0 by simp [comparisonEffect, g]]; symm
      apply Finset.prod_eq_zero (mem_univ i); simp [G, hi]
  · have hi : ∃ i, (x.1 i, x.2 i) ≠ (y.1 i, y.2 i) := by
      by_contra! ht
      exact
        h
          (Prod.ext (funext fun i ↦ congrArg Prod.fst (ht i))
            (funext fun i ↦ congrArg Prod.snd (ht i)))
    obtain ⟨i, hi⟩ := hi; rw [show comparisonEffect d n x y = 0 by simp [comparisonEffect, h]]; symm
    apply Finset.prod_eq_zero (mem_univ i); simp [G, hi]

private lemma trG (d : ℕ) : (G d).trace = (d : ℂ) ^ 2 - d := by
  have e : (1 - G d).trace = (swapMatrix d).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.one_apply_eq, G,
      Matrix.diagonal_apply_eq, swapMatrix, Matrix.of_apply]
    apply Finset.sum_congr rfl; rintro ⟨i, j⟩ _
    by_cases h : i = j <;> simp [h, Ne.symm, Prod.mk.injEq, eq_comm]
  rw [Matrix.trace_sub, Matrix.trace_one, trF, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul] at e
  linear_combination -e

private lemma trGF (d : ℕ) : (G d * swapMatrix d).trace = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ _
  by_cases h : i = j <;> simp [Matrix.diag_apply, G, Matrix.diagonal_mul, swapMatrix, h, eq_comm]

private lemma rates {d : ℕ} (hd : 2 ≤ d) :
    (G d * symmetricState d).trace = (ratio d : ℂ) ∧ (G d * antisymmetricState d).trace = 1 := by
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h1 : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr h.ne' : (d : ℝ) - 1 ≠ 0)
  constructor
  · rw [symForm, Matrix.mul_smul, Matrix.trace_smul, plus, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_one, trG, trGF, add_zero]
    simp [s, ratio, Complex.real_smul]; field_simp
  · rw [antiForm, Matrix.mul_smul, Matrix.trace_smul, minus, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_one, trG, trGF, sub_zero]
    simp [m, Complex.real_smul]; field_simp [h0, h1]

/-- **Average probability of error.** The symmetric hypothesis has prior $p$ and the
antisymmetric one has prior $1-p$. If $E$ declares antisymmetric, the two error probabilities
are $\operatorname{Tr}(ES^{\otimes n})$ and $\operatorname{Tr}((I-E)A^{\otimes n})$,
respectively. For a binary POVM these traces are real.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, Prop. 1, (12)–(17), pp. 3–4](https://arxiv.org/pdf/0710.4113v2#page=3). -/
def error (d n : ℕ) (p : ℝ)
    (E : Matrix ((Fin n → Fin d) × (Fin n → Fin d)) ((Fin n → Fin d) × (Fin n → Fin d)) ℂ) : ℝ :=
  p * (E * tensorPower (symmetricState d) n).trace.re +
    (1 - p) * ((1 - E) * tensorPower (antisymmetricState d) n).trace.re

private lemma err_formula {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (p : ℝ) (E : Q (Fin n → J d)) :
    error d n p E =
      p * (E * tensorPower (symmetricState d) n).trace.re +
        (1 - p) * (1 - (E * tensorPower (antisymmetricState d) n).trace.re) :=
  by simp [error, Matrix.sub_mul, Matrix.trace_sub, tr_copies, (states hd).2.2.2]

private lemma cert {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (partialTranspose (tensorPower (symmetricState d) n -
      ratio d ^ n • tensorPower (antisymmetricState d) n)).PosSemidef := by
  rw [← copies_scale]
  change (partialTranspose (tensorPower (symmetricState d) n) -
    partialTranspose (tensorPower (ratio d • antisymmetricState d) n)).PosSemidef
  rw [pt_copies, pt_copies]; exact (tensor_cert (base_cert hd).1 (base_cert hd).2 n).2

-- Pair the partially transposed certificate with the partially transposed effect.
-- The scalar β is the probability of declaring antisymmetric on antisymmetric input.
private lemma lower {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (E : Q (Fin n → J d))
    (hE : IsPPTTest E) : min (p * ratio d ^ n) (1 - p) ≤ error d n p E := by
  let α := (E * tensorPower (symmetricState d) n).trace.re
  let β := (E * tensorPower (antisymmetricState d) n).trace.re
  have hB := copies_psd (states hd).2.1 n; have bh : 0 ≤ β := pos_pair hE.1 hB
  have b1 := pos_pair hE.2.1 hB
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, tr_copies, (states hd).2.2.2,
    one_pow, Complex.sub_re, Complex.one_re] at b1
  have l := pos_pair hE.2.2.1 (cert hd n)
  rw [pt_trace, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    Complex.sub_re] at l
  have ha : ratio d ^ n * β ≤ α := by
    exact
      sub_nonneg.mp
        (by
          simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] using l)
  rw [err_formula hd]; change _ ≤ p * α + (1 - p) * (1 - β)
  let c := min (p * ratio d ^ n) (1 - p); have h1 : c ≤ p * ratio d ^ n := min_le_left ..
  have h2 : c ≤ 1 - p := min_le_right ..
  calc
    c = c * β + c * (1 - β) := by ring
    _ ≤ (p * ratio d ^ n) * β + (1 - p) * (1 - β) :=
      (add_le_add (mul_le_mul_of_nonneg_right h1 bh) (mul_le_mul_of_nonneg_right h2 b1))
    _ ≤ _ := by rw [mul_assoc]; gcongr

private lemma read_err {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (p : ℝ) :
    error d n p (comparisonEffect d n) = p * ratio d ^ n := by
  rw [err_formula hd, read_copy, paired, paired, (rates hd).1, (rates hd).2, one_pow]
  simp [← Complex.ofReal_pow]

private lemma zero_ok (d n : ℕ) : IsPPTTest (0 : Q (Fin n → J d)) := by
  have h : partialTranspose (0 : Q (Fin n → J d)) = 0 := rfl
  unfold IsPPTTest; rw [h, sub_zero, pt_one]
  exact ⟨.zero, .one, .zero, .one⟩

private lemma zero_err {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (p : ℝ) : error d n p 0 = 1 - p := by
  simp [err_formula hd]

/-! ## D. Optimal error and attainment -/

/-- **Normalized copies of the extremal Werner states.** For $d\ge2$, the normalized projectors
onto the symmetric and antisymmetric subspaces are positive and of trace one. So are their
$n$-fold tensor powers, including the empty tensor power on a one-dimensional space.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, pp. 3–5, (13), (17), (22)–(23)](https://arxiv.org/pdf/0710.4113v2#page=5). -/
theorem normalized_copies {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (tensorPower (symmetricState d) n).PosSemidef ∧
    (tensorPower (antisymmetricState d) n).PosSemidef ∧
    (tensorPower (symmetricState d) n).trace = 1 ∧
    (tensorPower (antisymmetricState d) n).trace = 1 := by
  obtain ⟨hS, hA, tS, tA⟩ := states hd
  exact ⟨copies_psd hS n, copies_psd hA n, (tr_copies _ _).trans (by rw [tS, one_pow]),
    (tr_copies _ _).trans (by rw [tA, one_pow])⟩

/-- **Conditional probabilities of a one-way comparison.** Both parties measure every copy in
the same computational basis. Alice sends her outcomes to Bob, who guesses antisymmetric exactly
when all coordinate pairs differ. The probability of that decision is $[(d-1)/(d+1)]^n$ on
symmetric input and one on antisymmetric input. Both effects are PPT across the full cut.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, Prop. 1, (12)–(17), pp. 3–4](https://arxiv.org/pdf/0710.4113v2#page=3). -/
theorem comparison_rates {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsPPTTest (comparisonEffect d n) ∧
      (comparisonEffect d n * tensorPower (symmetricState d) n).trace =
        (((((d : ℝ) - 1) / (d + 1)) ^ n : ℝ) : ℂ) ∧
      (comparisonEffect d n * tensorPower (antisymmetricState d) n).trace = 1 := by
  refine ⟨read_ok d n, ?_, ?_⟩
  · rw [read_copy, paired, (rates hd).1, ← Complex.ofReal_pow]; rfl
  · rw [read_copy, paired, (rates hd).2, one_pow]

/-- **Minimum error for many copies under a full-cut PPT constraint.** Suppose $d\ge2$, there
are $n$ copies, and the symmetric state has prior $p\in[0,1]$. Over all binary POVMs for which
both effects have positive partial transpose across Alice versus Bob, the least probability of
error is $\min\{p[(d-1)/(d+1)]^n,1-p\}$. If the first term is no larger, the local basis
comparison attains the minimum; otherwise the decision that always guesses symmetric attains
it. Both rules work at equality. The cases $p=0$ and $n=0$, where the answer reduces to
guessing the more likely state, are proved here.

Source: W. Matthews and A. Winter, *On the Chernoff distance for asymptotic LOCC discrimination
of bipartite quantum states*, Commun. Math. Phys. 285 (2009), no. 1, 161–174,
[DOI](https://doi.org/10.1007/s00220-008-0582-6), read in
[arXiv:0710.4113v2, Proposition 3 and Corollary 4,
(41)–(42), p. 6](https://arxiv.org/pdf/0710.4113v2#page=6),
with the one-way protocol in Proposition 1, pp. 3–4. -/
theorem minimum_error {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    let q := p * (((d : ℝ) - 1) / (d + 1)) ^ n
    let E := if q ≤ 1 - p then comparisonEffect d n else 0
    IsLeast {v : ℝ | ∃ M, IsPPTTest M ∧ error d n p M = v} (min q (1 - p)) ∧
      IsPPTTest E ∧ error d n p E = min q (1 - p) := by
  intro q E
  have hw : IsPPTTest E ∧ error d n p E = min q (1 - p) := by
    by_cases h : q ≤ 1 - p
    · rw [show E = comparisonEffect d n from ite_eq_left h, min_eq_left h]
      exact ⟨read_ok d n, read_err hd n p⟩
    · rw [show E = 0 from ite_eq_right h, min_eq_right (le_of_not_ge h)]
      exact ⟨zero_ok d n, zero_err hd n p⟩
  refine ⟨⟨⟨E, hw⟩, ?_⟩, hw⟩
  rintro _ ⟨M, hM, rfl⟩; exact lower hd n p hp.1 M hM

end WernerPPT

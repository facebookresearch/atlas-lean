/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Exact local indistinguishability of the two-qutrit domino basis

Nine orthogonal product states can be perfectly distinguished by one joint measurement, but
not from one copy by a finite adaptive protocol using local operations and classical messages.

## i. Overview

The domino basis consists of a central basis vector and four pairs of product vectors. For each
domino the superposition is on one side only. A local positive effect preserving orthogonality
of all nine branches is a nonnegative multiple of the identity. This statement concerns the
*effect* $K^*K$, not the Kraus operator $K$: an uninformative outcome may still apply an isometry.

A finite protocol has a guessed label at each terminal node. Each other node chooses one party's
local instrument, with a rectangular Kraus operator and a continuation for each outcome. Local
output dimensions and future operations can depend on the classical history. Finitely many
Kraus operators with the same reported outcome may be treated as separate branches with the
same continuation. There is no initially shared entangled auxiliary state.

Perfect discrimination would force orthogonality at every prefix, since the effect of a prefix
is the sum of its leaf effects. Starting with both local effects equal to the identity, one can
follow positive-weight outcomes whose two cumulative local effects are still scalar. Such a
terminal node has positive probability on every input and hence cannot have a correct label for
all of them. The exact finite-tree result and proof are given here; the paper proves a stronger
error-tolerant information bound. There is no bound uniform in the protocol's depth here, and
no claim about infinite transcripts or limits of protocols.

## ii. Key results

* `DominoDiscrimination.global_discrimination` gives the orthonormal product basis and the
  complete positive measurement which identifies its input label with certainty.
* `DominoDiscrimination.first_local_effect` characterizes orthogonality-preserving effects for
  either party, including the zero effect.
* `DominoDiscrimination.outcome_law` gives normalization on each input and
  `DominoDiscrimination.finite_local_error` gives a positive-probability wrong label for every
  finite local measurement tree.

## iii. Table of contents

* A. Domino vectors and the local effect obstruction
* B. Cumulative local effects and finite measurement trees
* C. Joint measurement and exact discrimination

## iv. References

C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin and
W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4](https://arxiv.org/pdf/quant-ph/9804053v4), (3)–(4), p. 4;
(5)–(13), pp. 5–6; (B1), p. 24 and its entry constraints on pp. 25–27; Appendix D, (D6), p. 29.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix Kronecker ComplexOrder

namespace DominoDiscrimination

/-! ## A. Domino vectors and the local effect obstruction -/

/-- Local computational basis of a qutrit. -/
private abbrev Q :=
  Fin 3

/-- Labels of the nine domino preparations. -/
private abbrev N :=
  Fin 9

/-- Square complex matrices in a given basis. -/
private abbrev M (n : Type*) :=
  Matrix n n ℂ

/-- Common real amplitude of a normalized two-site superposition. -/
private def c : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ)

private lemma cc : c * c = 1 / 2 := by
  unfold c
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma cs : star c = c := by simp [c]

private lemma cn : c ≠ 0 := by intro h; have he := cc; rw [h] at he; norm_num at he

/-- **Local ket of a domino state.** On the Alice side (`false`) or Bob side (`true`),
return the qutrit amplitudes for one of the nine product states, with labels starting at zero.
The centre is $|1\rangle|1\rangle$; each other label belongs to one of the four dominoes,
with $(|a\rangle\pm|b\rangle)/\sqrt2$ on one side and a basis vector on the other.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (3)–(4), p. 4](https://arxiv.org/pdf/quant-ph/9804053v4#page=4).
This coordinate table is defined here. -/
def localKet (bob : Bool) (i : Fin 9) : Fin 3 → ℂ :=
  let e := fun a k : Fin 3 ↦ if a = k then (1 : ℂ) else 0
  let two := fun (a b : Fin 3) (t : Bool) (k : Fin 3) ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (e a k + if t then -e b k else e b k)
  if bob then ![e 1, two 0 1 false, two 0 1 true, two 1 2 false, two 1 2 true, e 0, e 0, e 2, e 2] i
  else ![e 1, e 0, e 0, e 2, e 2, two 1 2 false, two 1 2 true, two 0 1 false, two 0 1 true] i

/-- Alice’s qutrit factor in each preparation. -/
private abbrev x := localKet false

/-- Bob’s qutrit factor in each preparation. -/
private abbrev y := localKet true

private lemma scale_form : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = c := by simp [c]

/-- Assemble one local column for every domino label. -/
private def col {k : Type*} (f : N → k → ℂ) : Matrix k N ℂ :=
  .of fun j i ↦ f i j

/-- **Product basis matrix of the domino states.** The rows are pairs of computational qutrit
labels, the columns the nine preparation labels. A coefficient is the product of Alice's and
Bob's local amplitudes.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (3)–(4), p. 4](https://arxiv.org/pdf/quant-ph/9804053v4#page=4). -/
def basisMatrix : Matrix (Fin 3 × Fin 3) (Fin 9) ℂ :=
  .of fun a i ↦ localKet false i a.1 * localKet true i a.2

/-- The joint matrix with a column for each preparation. -/
private abbrev U := basisMatrix

/-- Gram matrix of the nine local columns. -/
private def gram {k : Type*} [Fintype k] (a : Matrix k N ℂ) : M N :=
  aᴴ * a

/-- Product of the two local Gram entries, the cross term on the joint register. -/
private def G {k l : Type*} [Fintype k] [Fintype l] (a : Matrix k N ℂ) (b : Matrix l N ℂ)
    (i j : N) :=
  gram a i j * gram b i j

set_option maxHeartbeats 600000 in
-- Check all 81 overlaps of the normalized two-qutrit columns.
private lemma unit_grams (i j : N) : G (col x) (col y) i j = (1 : M N) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [G, gram, Matrix.mul_apply, Matrix.conjTranspose_apply, col, x, y, localKet,
      scale_form, Fin.sum_univ_three, Matrix.one_apply, cs, cc]

private lemma UU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have he : Uᴴ * U = 1 := by
    ext i j; rw [← unit_grams]
    simp only [U, basisMatrix, G, gram, col, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, star_mul', x, y]
    rw [Finset.sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
    ring
  exact
    ⟨he,
      (Matrix.mul_eq_one_comm_of_equiv
            (Fintype.equivOfCardEq (by decide : Fintype.card N = Fintype.card (Q × Q)))).mp
        he⟩

/-- Local matrix element of an effect between two domino factors. -/
private def form (E : M Q) (f : N → Q → ℂ) (i j : N) :=
  ((col f)ᴴ * E * col f) i j

/-- Vanishing off-diagonal product-state overlaps for a single Alice effect. -/
private def okA (E : M Q) :=
  ∀ i j : N, i ≠ j → form E x i j * gram (col y) i j = 0

/-- Vanishing off-diagonal product-state overlaps for a single Bob effect. -/
private def okB (E : M Q) :=
  ∀ i j : N, i ≠ j → gram (col x) i j * form E y i j = 0

private lemma cancelC {a b : ℂ} (h : c * a * c + -(c * b * c) = 0) : a = b := by
  apply mul_left_cancel₀ cn; apply mul_right_cancel₀ cn; linear_combination h

private lemma scalarm (E : M Q) (h : E.IsHermitian) (h01 : E 0 1 = 0) (h12 : E 1 2 = 0)
    (h02 : E 0 2 = 0) (d1 : E 0 0 = E 1 1) (d2 : E 1 1 = E 2 2) :
    E = (E 0 0) • (1 : M Q) := by
  have lower (i j : Q) (hij : E i j = 0) : E j i = 0 := by rw [← h.apply j i, hij]; simp
  have h10 := lower _ _ h01; have h21 := lower _ _ h12; have h20 := lower _ _ h02; ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h12, h02, h10, h21, h20, d1, d2]

private lemma aliceScalar (E : M Q) (h : E.IsHermitian) (o : okA E) :
    E = E 0 0 • (1 : M Q) := by
  have h01 := o 1 0 (by decide); have h12 := o 0 3 (by decide)
  have h02 := o 1 3 (by decide)
  norm_num [form, gram, col, x, y, localKet, scale_form, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_three, cs, cc, cn] at h01 h12 h02
  have hz (i j : Q) (hij : E i j = 0) : E j i = 0 := by rw [← h.apply j i, hij]; simp
  have d1 := o 7 8 (by decide); have d2 := o 5 6 (by decide)
  norm_num [form, gram, col, x, y, localKet, scale_form, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_three, cs, cc, cn, h01, h12,
    hz _ _ h01, hz _ _ h12] at d1 d2
  exact scalarm E h h01 h12 h02 (cancelC d1) (cancelC d2)

private lemma bobScalar (E : M Q) (h : E.IsHermitian) (o : okB E) :
    E = E 0 0 • (1 : M Q) := by
  have h01 := o 5 0 (by decide); have h12 := o 0 7 (by decide)
  have h02 := o 5 7 (by decide)
  norm_num [form, gram, col, x, y, localKet, scale_form, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_three, cs, cc, cn] at h01 h12 h02
  have hz (i j : Q) (hij : E i j = 0) : E j i = 0 := by rw [← h.apply j i, hij]; simp
  have d1 := o 1 2 (by decide); have d2 := o 3 4 (by decide)
  norm_num [form, gram, col, x, y, localKet, scale_form, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_three, cs, cc, cn, h01, h12,
    hz _ _ h01, hz _ _ h12] at d1 d2
  exact scalarm E h h01 h12 h02 (cancelC d1) (cancelC d2)

/-! ## B. Cumulative local effects and finite measurement trees -/

/-- Cumulative rectangular operation on one initial qutrit. -/
private abbrev Hist (d : ℕ) :=
  Matrix (Fin d) Q ℂ

/-- Pull the identity at the current register back to its initial qutrit. -/
private def pulled {d : ℕ} (A : Hist d) : M Q :=
  Aᴴ * A

/-- Original-basis cross matrix element of the cumulative product effect. -/
private def crossG {d e : ℕ} (A : Hist d) (B : Hist e) (i j : N) :=
  form (pulled A) x i j * form (pulled B) y i j

private lemma form_one (f : N → Q → ℂ) (i j : N) : form 1 f i j = gram (col f) i j := by
  simp [form, gram]

private lemma form_smul (t : ℂ) (E : M Q) (f : N → Q → ℂ) (i j : N) :
    form (t • E) f i j = t * form E f i j := by
  simp [form, Matrix.mul_smul, Matrix.smul_mul]

private lemma form_pull {d : ℕ} (A : Hist d) (f : N → Q → ℂ) (i j : N) :
    form (pulled A) f i j = gram (A * col f) i j := by
  simp [form, pulled, gram, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma gd {d : ℕ} (a : Matrix (Fin d) N ℂ) (i : N) :
    gram a i i = ((∑ k, Complex.normSq (a k i) : ℝ) : ℂ) := by
  simp [gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.normSq_eq_conj_mul_self]

private lemma gdnn {d e : ℕ} (A : Hist d) (B : Hist e) (i : N) : 0 ≤ (crossG A B i i).re :=
  by
  simp only [crossG, form_pull, gd, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact
    mul_nonneg (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

private lemma zero_col {d : ℕ} (a : Matrix (Fin d) N ℂ) (i : N)
    (h : (∑ k, Complex.normSq (a k i)) = 0) : ∀ k, a k i = 0 := fun k ↦
  Complex.normSq_eq_zero.mp
    (congrFun
      ((Fintype.sum_eq_zero_iff_of_nonneg (fun k ↦ Complex.normSq_nonneg (a k i))).1 h) k)

private lemma zeroG {d : ℕ} (X : Matrix (Fin d) N ℂ) (i j : N) (hz : ∀ k, X k i = 0) :
    gram X i j = 0 ∧ gram X j i = 0 := by
  simp [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, hz]

private lemma kill {d e : ℕ} (A : Hist d) (B : Hist e) (i j : N)
    (h : (crossG A B i i).re = 0) : crossG A B i j = 0 ∧ crossG A B j i = 0 := by
  simp only [crossG, form_pull, gd, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_eq_zero] at h
  rcases h with h | h
  · have z := zeroG _ i j (zero_col _ _ h)
    simp only [crossG, form_pull, z.1, z.2, zero_mul, and_self]
  · have z := zeroG _ i j (zero_col _ _ h)
    simp only [crossG, form_pull, z.1, z.2, mul_zero, and_self]

private lemma gramAdd {d k : ℕ} {out : Fin k → ℕ} (A : Hist d)
    (K : (r : Fin k) → Matrix (Fin (out r)) (Fin d) ℂ) (h : ∑ r, (K r)ᴴ * K r = 1) :
    (∑ r, pulled (K r * A)) = pulled A := by
  simp only [pulled, Matrix.conjTranspose_mul]
  simp_rw [show ∀ r, Aᴴ * (K r)ᴴ * (K r * A) = Aᴴ * ((K r)ᴴ * K r) * A by
      intro r; simp [Matrix.mul_assoc]]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, h, Matrix.mul_one]

private lemma form_sum {k : ℕ} (E : Fin k → M Q) (f : N → Q → ℂ) (i j : N) :
    (∑ r, form (E r) f i j) = form (∑ r, E r) f i j := by
  unfold form
  rw [Matrix.mul_sum, Matrix.sum_mul]; simp [Matrix.sum_apply]

private lemma leftsum {d e k : ℕ} {out : Fin k → ℕ} (A : Hist d) (B : Hist e)
    (K : (r : Fin k) → Matrix (Fin (out r)) (Fin d) ℂ) (h : ∑ r, (K r)ᴴ * K r = 1)
    (i j : N) : (∑ r, crossG (K r * A) B i j) = crossG A B i j := by
  simp only [crossG, ← sum_mul, form_sum, gramAdd _ _ h]

private lemma rightsum {d e k : ℕ} {out : Fin k → ℕ} (A : Hist d) (B : Hist e)
    (K : (r : Fin k) → Matrix (Fin (out r)) (Fin e) ℂ) (h : ∑ r, (K r)ᴴ * K r = 1)
    (i j : N) : (∑ r, crossG A (K r * B) i j) = crossG A B i j := by
  simp only [crossG, ← mul_sum, form_sum, gramAdd _ _ h]

/-- **Finite adaptive local measurement tree.** The parameters are the two current quantum
register dimensions. A node acts on one register and branches on a finite Kraus outcome. Its
operator may be rectangular; completeness is imposed on the incoming dimension. The classical
outcome determines the whole continuation, including its acting party. A terminal node guesses
one of nine preparation labels. An instrument with several Kraus indices for one communicated
outcome can use distinct indices with the same continuation.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (7)–(13), pp. 5–6](https://arxiv.org/pdf/quant-ph/9804053v4#page=5).
This finite, finitely branching model is defined here. -/
inductive Tree : ℕ → ℕ → Type where
  /-- Stop the protocol and report a label. -/
  | stop {d e : ℕ} (label : Fin 9) : Tree d e
  /-- Alice measures, retains her branch output register and announces the outcome. -/
  | alice {d e k : ℕ} {out : Fin k → ℕ} (K : (r : Fin k) → Matrix (Fin (out r)) (Fin d) ℂ)
      (complete : (∑ r, (K r)ᴴ * K r) = 1) (next : (r : Fin k) → Tree (out r) e) : Tree d e
  /-- Bob measures, retains his branch output register and announces the outcome. -/
  | bob {d e k : ℕ} {out : Fin k → ℕ} (K : (r : Fin k) → Matrix (Fin (out r)) (Fin e) ℂ)
      (complete : (∑ r, (K r)ᴴ * K r) = 1) (next : (r : Fin k) → Tree d (out r)) : Tree d e

/-- Terminal mass with the accumulated local maps and an initial domino label. -/
private def prob {d e : ℕ} : Tree d e → Hist d → Hist e → N → N → ℝ
  | .stop l, A, B, i, j => if j = l then (crossG A B i i).re else 0
  | .alice K _ next, A, B, i, j => ∑ r, prob (next r) (K r * A) B i j
  | .bob K _ next, A, B, i, j => ∑ r, prob (next r) A (K r * B) i j

private lemma probnn {d e : ℕ} (t : Tree d e) (A : Hist d) (B : Hist e) (i j : N) :
    0 ≤ prob t A B i j := by
  induction t with
  | stop l =>
    simp only [prob]
    split <;>
      first
      | exact gdnn ..
      | exact le_rfl
  | alice K hc next ih => exact sum_nonneg fun r _ ↦ ih r _ _
  | bob K hc next ih => exact sum_nonneg fun r _ ↦ ih r _ _

private lemma totalprob {d e : ℕ} (t : Tree d e) (A : Hist d) (B : Hist e) (i : N) :
    (∑ j, prob t A B i j) = (crossG A B i i).re := by
  induction t with
  | stop l => simp [prob]
  | alice K hc next ih =>
    simp only [prob]; rw [sum_comm]; simp_rw [ih]
    rw [← Complex.re_sum, leftsum _ _ _ hc]
  | bob K hc next ih =>
    simp only [prob]; rw [sum_comm]; simp_rw [ih]
    rw [← Complex.re_sum, rightsum _ _ _ hc]

/-- No wrong guess has mass on any preparation at the current prefix. -/
private def exactAt {d e : ℕ} (t : Tree d e) (A : Hist d) (B : Hist e) :=
  ∀ i j : N, i ≠ j → prob t A B i j = 0

private lemma exactA {d e k : ℕ} {out : Fin k → ℕ}
    {K : (r : Fin k) → Matrix (Fin (out r)) (Fin d) ℂ} {hc : ∑ r, (K r)ᴴ * K r = 1}
    {next : (r : Fin k) → Tree (out r) e} {A : Hist d} {B : Hist e}
    (h : exactAt (.alice K hc next) A B) (r : Fin k) : exactAt (next r) (K r * A) B := by
  intro i j hij
  exact
    congrFun
      ((Fintype.sum_eq_zero_iff_of_nonneg (fun r ↦ probnn (next r) (K r * A) B i j)).mp
        (h i j hij))
      r

private lemma exactB {d e k : ℕ} {out : Fin k → ℕ}
    {K : (r : Fin k) → Matrix (Fin (out r)) (Fin e) ℂ} {hc : ∑ r, (K r)ᴴ * K r = 1}
    {next : (r : Fin k) → Tree d (out r)} {A : Hist d} {B : Hist e}
    (h : exactAt (.bob K hc next) A B) (r : Fin k) : exactAt (next r) A (K r * B) := by
  intro i j hij
  exact
    congrFun
      ((Fintype.sum_eq_zero_iff_of_nonneg (fun r ↦ probnn (next r) A (K r * B) i j)).mp
        (h i j hij))
      r

-- Perfect terminal guesses annihilate distinct-label cross terms. Completeness propagates
-- that orthogonality backwards through each local instrument.
private lemma back {d e : ℕ} (t : Tree d e) (A : Hist d) (B : Hist e) (h : exactAt t A B)
    (i j : N) (hij : i ≠ j) : crossG A B i j = 0 := by
  induction t with
  | stop l =>
    by_cases hi : i = l
    · subst l; exact (kill A B j i (by simpa [prob] using h j i hij.symm)).2
    · exact (kill A B i j (by simpa [prob] using h i l hi)).1
  | alice K hc next ih =>
    rw [← leftsum A B K hc]
    exact sum_eq_zero fun r _ ↦ ih r _ _ (exactA h r)
  | bob K hc next ih =>
    rw [← rightsum A B K hc]
    exact sum_eq_zero fun r _ ↦ ih r _ _ (exactB h r)

private lemma scalar_diag {d e : ℕ} (A : Hist d) (B : Hist e) {a b : ℂ}
    (ha : pulled A = a • (1 : M Q)) (hb : pulled B = b • (1 : M Q)) (i : N) :
    crossG A B i i = a * b := by
  unfold crossG; rw [ha, hb, form_smul, form_smul, form_one, form_one]
  calc
    _ = (a * b) * G (col x) (col y) i i := by unfold G; ring
    _ = _ := by rw [unit_grams]; simp

private lemma positiveChild {d k : ℕ} {out : Fin k → ℕ} (A : Hist d)
    (K : (r : Fin k) → Matrix (Fin (out r)) (Fin d) ℂ) (hc : ∑ r, (K r)ᴴ * K r = 1) {a : ℂ}
    (ha : pulled A = a • (1 : M Q)) (hpos : a ≠ 0) : ∃ r, pulled (K r * A) 0 0 ≠ 0 := by
  by_contra! hh; have he := congrArg (fun T : M Q ↦ T 0 0) (gramAdd A K hc)
  simp [ha, Matrix.sum_apply, hh] at he; exact hpos he.symm

-- Follow a branch on which both cumulative effects, on the original qutrit spaces,
-- are positive scalars. No requirement that a Kraus operator itself be scalar is used.
private lemma forward {d e : ℕ} (t : Tree d e) (A : Hist d) (B : Hist e) (a b : ℝ)
    (hA : pulled A = (a : ℂ) • (1 : M Q)) (hB : pulled B = (b : ℂ) • (1 : M Q))
    (ha : 0 < a) (hb : 0 < b) : ¬exactAt t A B := by
  intro h
  induction t generalizing a b with
  | stop l =>
    obtain ⟨i, hi⟩ := exists_ne l; have hz := h i l hi
    rw [prob, ite_eq_left rfl, scalar_diag A B hA hB, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hz
    exact (mul_pos ha hb).ne' hz
  | alice K hc next ih =>
    obtain ⟨r, hr⟩ := positiveChild A K hc hA (by exact_mod_cast ha.ne')
    let T := pulled (K r * A)
    have hp : T.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hn : 0 ≤ (T 0 0).re := (Complex.nonneg_iff.mp (hp.diag_nonneg : 0 ≤ T 0 0)).1
    have ht : (((T 0 0).re : ℝ) : ℂ) = T 0 0 :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hp.diag_nonneg : 0 ≤ T 0 0)).2])
    have ho : okA T := by
      intro i j hij
      have z := back (next r) (K r * A) B (exactA h r) i j hij
      rw [crossG, hB, form_smul, form_one] at z
      apply
        (mul_eq_zero.mp
              (show (b : ℂ) * (form T x i j * gram (col y) i j) = 0 by
                linear_combination z)).resolve_left
          (by exact_mod_cast hb.ne')
    have eq := aliceScalar T hp.isHermitian ho
    exact
      ih r (K r * A) B (T 0 0).re b (ht.symm ▸ eq) hB
        (lt_of_le_of_ne hn
          (by intro he; apply hr; change T 0 0 = 0; rw [← ht, ← he]; simp))
        hb (exactA h r)
  | bob K hc next ih =>
    obtain ⟨r, hr⟩ := positiveChild B K hc hB (by exact_mod_cast hb.ne')
    let T := pulled (K r * B)
    have hp : T.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hn : 0 ≤ (T 0 0).re := (Complex.nonneg_iff.mp (hp.diag_nonneg : 0 ≤ T 0 0)).1
    have ht : (((T 0 0).re : ℝ) : ℂ) = T 0 0 :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hp.diag_nonneg : 0 ≤ T 0 0)).2])
    have ho : okB T := by
      intro i j hij
      have z := back (next r) A (K r * B) (exactB h r) i j hij
      rw [crossG, hA, form_smul, form_one] at z
      apply
        (mul_eq_zero.mp
              (show (a : ℂ) * (gram (col x) i j * form T y i j) = 0 by
                linear_combination z)).resolve_left
          (by exact_mod_cast ha.ne')
    have eq := bobScalar T hp.isHermitian ho
    exact
      ih r A (K r * B) a (T 0 0).re hA (ht.symm ▸ eq) ha
        (lt_of_le_of_ne hn
          (by intro he; apply hr; change T 0 0 = 0; rw [← ht, ← he]; simp))
        (exactB h r)

private lemma pullId : pulled (1 : Hist 3) = 1 := by simp [pulled]

private lemma root_norm (t : Tree 3 3) (i : N) : ∑ j, prob t 1 1 i j = 1 := by
  rw [totalprob, scalar_diag _ _ (a := 1) (b := 1) (by simp [pullId]) (by simp [pullId])]
  norm_num

private lemma noTree (t : Tree 3 3) : ∃ i j : N, i ≠ j ∧ 0 < prob t 1 1 i j := by
  by_contra! hn
  apply forward t 1 1 1 1 (by simp [pullId]) (by simp [pullId]) zero_lt_one zero_lt_one
  intro i j hij; exact le_antisymm (hn i j hij) (probnn ..)

/-! ## C. Joint measurement and exact discrimination -/

/-- **Joint measurement effect for one domino label.** Conjugating the diagonal matrix unit
by the domino basis matrix gives the rank-one projector onto the corresponding product ket.
These effects are used together in the global measurement.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (3)–(4), p. 4](https://arxiv.org/pdf/quant-ph/9804053v4#page=4). -/
def jointEffect (i : Fin 9) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  basisMatrix * Matrix.single i i (1 : ℂ) * basisMatrixᴴ

private lemma effsum : ∑ i, jointEffect i = 1 := by
  unfold jointEffect
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [show (∑ i : N, Matrix.single i i (1 : ℂ)) = 1 by
      ext i j; by_cases hij : i = j <;> simp [Matrix.single, Matrix.one_apply, hij]]
  rw [Matrix.mul_one]; exact UU.2

private lemma readout (i : N) : Uᴴ * jointEffect i * U = Matrix.single i i 1 := by
  unfold jointEffect
  calc
    _ = (Uᴴ * U) * Matrix.single i i 1 * (Uᴴ * U) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [UU.1]; simp

private lemma epos (i : N) : (jointEffect i).PosSemidef := by
  let S : Matrix N Unit ℂ := .of fun j _ ↦ if i = j then 1 else 0
  have eq : S * Sᴴ = Matrix.single i i (1 : ℂ) := by
    ext j k
    by_cases h : i = j <;> by_cases h' : i = k <;>
      simp [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, h, h']
  have hp := Matrix.posSemidef_self_mul_conjTranspose S; rw [eq] at hp
  exact hp.mul_mul_conjTranspose_same U

private lemma separated {I J : Type*} [Fintype I] [Fintype J] (a : I → ℂ) (b : J → ℂ) :
    (∑ p : I × J, a p.1 * b p.2) = (∑ i, a i) * (∑ j, b j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]; simp_rw [Finset.mul_sum]

private lemma act (E F : M Q) (p : Q × Q) (i : N) :
    ((E ⊗ₖ F) * U) p i = (E * col x) p.1 i * (F * col y) p.2 i := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, U, basisMatrix, col, Matrix.of_apply]
  rw [← separated (fun k ↦ E p.1 k * x i k) (fun l ↦ F p.2 l * y i l)]
  apply sum_congr rfl; intro j _; ring

private lemma sandwich (E F : M Q) (i j : N) :
    (Uᴴ * (E ⊗ₖ F) * U) i j = form E x i j * form F y i j := by
  calc
    _ =
        ∑ p : Q × Q,
          (star (x i p.1) * (E * col x) p.1 j) * (star (y i p.2) * (F * col y) p.2 j) :=
      by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; apply sum_congr rfl; intro p _
      rw [act, Matrix.conjTranspose_apply]; change star (x i p.1 * y i p.2) * _ = _
      rw [star_mul']; ring
    _ = _ := by
      rw [separated (fun k : Q ↦ star (x i k) * (E * col x) k j)
          (fun l : Q ↦ star (y i l) * (F * col y) l j)]
      unfold form; rw [Matrix.mul_assoc, Matrix.mul_assoc]; rfl

private lemma reScalar (E : M Q) (hp : E.PosSemidef) (he : E = E 0 0 • (1 : M Q)) :
    ∃ t : ℝ, 0 ≤ t ∧ E = (t : ℂ) • (1 : M Q) := by
  have h := Complex.nonneg_iff.mp (hp.diag_nonneg : 0 ≤ E 0 0)
  have e : ((E 0 0).re : ℂ) = E 0 0 := Complex.ext rfl (by simp [h.2])
  exact ⟨_, h.1, by rw [e]; exact he⟩

private lemma scalesA (E : M Q) (hp : E.PosSemidef) :
    (∀ i j : N, i ≠ j → (Uᴴ * (E ⊗ₖ (1 : M Q)) * U) i j = 0) ↔
      ∃ t : ℝ, 0 ≤ t ∧ E = (t : ℂ) • (1 : M Q) := by
  constructor
  · intro h; apply reScalar _ hp; apply aliceScalar _ hp.isHermitian; intro i j hij
    simpa only [sandwich, form_one] using h i j hij
  · rintro ⟨t, _, rfl⟩ i j hij
    rw [sandwich, form_smul, form_one, form_one, mul_assoc, ← G, unit_grams,
      Matrix.one_apply_ne hij, mul_zero]

private lemma scalesB (E : M Q) (hp : E.PosSemidef) :
    (∀ i j : N, i ≠ j → (Uᴴ * ((1 : M Q) ⊗ₖ E) * U) i j = 0) ↔
      ∃ t : ℝ, 0 ≤ t ∧ E = (t : ℂ) • (1 : M Q) := by
  constructor
  · intro h; apply reScalar _ hp; apply bobScalar _ hp.isHermitian; intro i j hij
    simpa only [sandwich, form_one] using h i j hij
  · rintro ⟨t, _, rfl⟩ i j hij
    rw [sandwich, form_smul, form_one, form_one, mul_left_comm, ← G, unit_grams,
      Matrix.one_apply_ne hij, mul_zero]

private lemma norms (i : N) : gram (col x) i i = 1 ∧ gram (col y) i i = 1 := by
  fin_cases i <;>
    norm_num [gram, col, x, y, localKet, scale_form, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, cs, cc]

/-- **Mass of a reported label in a finite local protocol.** Given product input factors,
propagate each unnormalized local ket by its Kraus operator and sum the weights of the
terminal nodes reporting the given label. For unit input factors this is the probability
of that report; a branch of norm zero contributes zero without any normalization.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (7)–(13), pp. 5–6](https://arxiv.org/pdf/quant-ph/9804053v4#page=5).
This readout function is defined here. -/
def Tree.guessMass {d e : ℕ} : Tree d e → (Fin d → ℂ) → (Fin e → ℂ) → Fin 9 → ℝ
  | .stop l, u, v, j =>
    if j = l then (∑ k, Complex.normSq (u k)) * (∑ k, Complex.normSq (v k)) else 0
  | .alice K _ next, u, v, j => ∑ r, Tree.guessMass (next r) ((K r) *ᵥ u) v j
  | .bob K _ next, u, v, j => ∑ r, Tree.guessMass (next r) u ((K r) *ᵥ v) j

private lemma probEq {d e : ℕ} (t : Tree d e) (A : Hist d) (B : Hist e) (i j : N) :
    prob t A B i j = Tree.guessMass t (A *ᵥ x i) (B *ᵥ y i) j := by
  induction t with
  | stop l =>
    simp only [Tree.guessMass, prob, crossG, form_pull, gd, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  | alice K hc next ih => simp only [Tree.guessMass, prob, ih, Matrix.mulVec_mulVec]
  | bob K hc next ih => simp only [Tree.guessMass, prob, ih, Matrix.mulVec_mulVec]

/-- **Global discrimination of the domino product basis.** The local factors on both sides have
unit norm. The matrix $U$ with the nine product kets as columns is unitary. The nine joint
effects $P_i$ are positive, sum to the identity and have matrix $|i\rangle\langle i|$ in that
basis: measuring $P_i$ on label $j$ has probability one for $j=i$ and zero otherwise.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (3)–(4), p. 4](https://arxiv.org/pdf/quant-ph/9804053v4#page=4). -/
theorem global_discrimination :
    (∀ i : Fin 9, (∑ j, Complex.normSq (localKet false i j)) = 1 ∧
      (∑ j, Complex.normSq (localKet true i j)) = 1) ∧
    basisMatrixᴴ * basisMatrix = 1 ∧ basisMatrix * basisMatrixᴴ = 1 ∧
    (∀ i, (jointEffect i).PosSemidef) ∧ (∑ i, jointEffect i) = 1 ∧
      ∀ i, basisMatrixᴴ * jointEffect i * basisMatrix = Matrix.single i i 1 := by
  refine ⟨?_, UU.1, UU.2, epos, effsum, readout⟩
  intro i
  obtain ⟨hx, hy⟩ := norms i
  rw [gd] at hx hy
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

/-- **Local orthogonality-preserving effects are scalar.** Let $U$ have the nine two-qutrit
domino product states as columns. For a positive semidefinite local matrix $E$, all
cross terms between distinct states after Alice's outcome vanish if and only if $E=tI$ for
some real $t\ge0$. The same equivalence holds for Bob. This includes zero-probability outcomes
and concerns the effect $K^*K$, not the Kraus operator itself.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (3), p. 4](https://arxiv.org/pdf/quant-ph/9804053v4#page=4),
(B1), p. 24, the constraints on pp. 25–27 and the discussion before (D6), p. 29. The exact
one-sided equivalences, including the zero effect, are proved here. -/
theorem first_local_effect (E : Matrix (Fin 3) (Fin 3) ℂ) (hp : E.PosSemidef) :
    ((∀ i j : Fin 9, i ≠ j → (basisMatrixᴴ * (E ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      basisMatrix) i j = 0) ↔ ∃ t : ℝ, 0 ≤ t ∧ E = (t : ℂ) • 1) ∧
    ((∀ i j : Fin 9, i ≠ j → (basisMatrixᴴ * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ E) *
      basisMatrix) i j = 0) ↔ ∃ t : ℝ, 0 ≤ t ∧ E = (t : ℂ) • 1) :=
  ⟨scalesA E hp, scalesB E hp⟩

/-- **Readout law of a finite local domino protocol.** Given one copy of domino label $i$,
start with its Alice and Bob factors. The terminal probabilities of the nine guesses are
nonnegative and sum to one, even with local Kraus branches of different output dimensions.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (7)–(13), pp. 5–6](https://arxiv.org/pdf/quant-ph/9804053v4#page=5).
The normalized law in this finite-tree model is proved here. -/
lemma outcome_law (t : Tree 3 3) (i : Fin 9) :
    (∀ j, 0 ≤ t.guessMass (localKet false i) (localKet true i) j) ∧
      (∑ j, t.guessMass (localKet false i) (localKet true i) j) = 1 := by
  have eq (j : Fin 9) : prob t 1 1 i j = t.guessMass (localKet false i) (localKet true i) j := by
    simpa [x, y] using probEq t (1 : Hist 3) (1 : Hist 3) i j
  exact ⟨fun j ↦ (eq j) ▸ probnn t 1 1 i j, by simpa only [eq] using root_norm t i⟩

/-- **No exact one-copy discrimination by a finite local tree.** For every finite-depth,
finitely branching tree of adaptive local Kraus instruments on two qutrits, there are distinct
labels $i,j$ such that the tree guesses $j$ with positive probability on the single product
state $i$. Finite local output dimensions may vary by branch. No shared entangled ancilla,
nonzero uniform error bound, or limit of protocols is part of the statement.

Source: C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin
and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A 59 (1999), 1070,
[DOI](https://doi.org/10.1103/PhysRevA.59.1070), read in
[arXiv:quant-ph/9804053v4, (3), p. 4](https://arxiv.org/pdf/quant-ph/9804053v4#page=4),
(7)–(13), pp. 5–6, (B1), p. 24, and the discussion before (D6), p. 29. The paper proves a stronger
error-tolerant result, including the information bound (40), p. 10; the exact finite-tree case
stated here is a consequence. The proof is given here. -/
theorem finite_local_error (t : Tree 3 3) :
    ∃ i j : Fin 9, i ≠ j ∧ 0 < t.guessMass (localKet false i) (localKet true i) j := by
  obtain ⟨i, j, hij, h⟩ := noTree t
  exact ⟨i, j, hij, by simpa only [probEq, Matrix.one_mulVec, x, y] using h⟩

end DominoDiscrimination

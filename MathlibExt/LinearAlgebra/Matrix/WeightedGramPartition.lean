/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.MixedCharPoly
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted partitions of Gram matrices and the mixed characteristic polynomial

Independently assign each column index a label. The selected Gram columns live in mutually
orthogonal blocks, so the smaller Gram matrix splits according to the label fibres. This gives
a finite partition formula for a mixed characteristic polynomial, with an explicit power of the
variable accounting for the difference between the two matrix dimensions.
-/

namespace Matrix

open Polynomial MathlibExt.Analysis.CStarAlgebra.KadisonSinger

/-- **Weighted partition polynomial of a family of matrices.**
For each assignment of labels to indices, take the product of the characteristic polynomials
of the principal blocks: the block for label $a$ retains exactly the indices assigned to $a$
in the matrix $B_a$. Sum over assignments, weighting each by the product of its index weights.
An empty block has characteristic polynomial one.

Source: M. Ravichandran and N. Srivastava, *Asymptotically Optimal Multi-Paving*,
Int. Math. Res. Not. IMRN 2021, no. 14, 10908–10940 (https://doi.org/10.1093/imrn/rnz111),
read in [arXiv:1706.03737v2](https://arxiv.org/pdf/1706.03737v2), Definitions 4–5, p. 3
(uniform assignments), and the remark after Lemma 24, pp. 16–17 (independent nonuniform laws).
The finite sum over a commutative ring with unrestricted weights is defined here. -/
@[expose] public noncomputable def weightedPartitionCharpoly {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ι → κ → R) (B : κ → Matrix ι ι R) : R[X] :=
  ∑ c : ι → κ, (∏ j, p j (c j)) • ∏ a,
    ((B a).submatrix (Subtype.val : {j // c j = a} → ι) Subtype.val).charpoly

-- Expand one coordinate at a time, leaving all other choices independent.
private lemma expand_partition_weights {E : Type*} [Fintype E] [DecidableEq E]
    {m q : ℕ} (B : Fin m → Fin q → Matrix E E ℂ) (p : Fin m → Fin q → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) :
    mixedCharacteristicPolynomial (fun i ↦ ∑ a, (p i a : ℂ) • B i a) =
      ∑ c : Fin m → Fin q, (∏ i, (p i (c i) : ℂ)) •
        mixedCharacteristicPolynomial (fun i ↦ B i (c i)) := by
  classical
  -- Keep the function arbitrary so that fixing the first row preserves the induction hypothesis.
  have expand (n : ℕ) (F : (Fin n → Matrix E E ℂ) → Polynomial ℂ)
      (A : Fin n → Matrix E E ℂ) (C : Fin n → Fin q → Matrix E E ℂ)
      (w : Fin n → Fin q → ℂ)
      (h : ∀ x i, F (Function.update x i (A i)) =
        ∑ a, w i a • F (Function.update x i (C i a))) :
      F A = ∑ c : Fin n → Fin q, (∏ i, w i (c i)) • F (fun i ↦ C i (c i)) := by
    induction n with
    | zero =>
      simp only [Fintype.sum_unique, Fin.prod_univ_zero, one_smul]
      exact congrArg F (Subsingleton.elim _ _)
    | succ n ih =>
      let term (c : Fin (n + 1) → Fin q) := (∏ i, w i (c i)) • F (fun i ↦ C i (c i))
      have splitSum : (∑ c, term c) = ∑ a, ∑ d, term (Fin.cons a d) := by
        rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin q)).sum_comp term,
          Fintype.sum_prod_type]
        rfl
      change F A = ∑ c, term c
      rw [splitSum]
      calc
        F A = ∑ a, w 0 a • F (Fin.cons (C 0 a) (Fin.tail A)) := by
          have h₀ := h (Fin.cons (A 0) (Fin.tail A)) 0
          simp only [Fin.update_cons_zero] at h₀
          simpa only [Fin.cons_self_tail] using h₀
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          have ht := ih (fun x ↦ F (Fin.cons (C 0 a) x)) (Fin.tail A)
            (fun i ↦ C i.succ) (fun i ↦ w i.succ) (by
              intro x i
              simpa only [Fin.cons_update, Fin.tail_def] using h (Fin.cons (C 0 a) x) i.succ)
          rw [ht, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro d _
          simp only [term, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_smul]
          congr 2
          funext i
          cases i using Fin.cases <;> simp
  apply expand m mixedCharacteristicPolynomial _ B (fun i a ↦ (p i a : ℂ))
  exact fun x i ↦ mixedCharacteristicPolynomial_update_sum x i (p i) (B i) (hp i)

-- Apply the rectangular characteristic-polynomial identity once, before splitting the fibres.
private lemma charpoly_selected_columns {m q d : ℕ} (hm : m ≤ q * d)
    (F : Fin q → Matrix (Fin d) (Fin m) ℂ) (c : Fin m → Fin q) :
    let u (j : Fin m) (a : Fin q) (b : Fin q × Fin d) := if b.1 = a then F a b.2 j else 0
    (∑ j, vecMulVec (u j (c j)) (star (u j (c j)))).charpoly =
      X ^ (q * d - m) * ∏ a,
        (((F a)ᴴ * F a).submatrix (Subtype.val : {j // c j = a} → _) Subtype.val).charpoly := by
  classical
  intro u
  let U : Matrix (Fin q × Fin d) (Fin m) ℂ := fun b j => u j (c j) b
  have hsum : (∑ j, vecMulVec (u j (c j)) (star (u j (c j)))) = U * Uᴴ := by
    ext b b'
    rw [Matrix.sum_apply, Matrix.mul_apply]
    rfl
  have htri : (Uᴴ * U).BlockTriangular c := by
    intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    change star (U b i) * U b j = 0
    by_cases hi : b.1 = c i
    · have hj : b.1 ≠ c j := hi ▸ hji.ne'
      simp [U, u, hj]
    · simp [U, u, hi]
  have hblock (a : Fin q) : (Uᴴ * U).toSquareBlock c a =
      ((F a)ᴴ * F a).submatrix (Subtype.val : {j // c j = a} → _) Subtype.val := by
    ext i j
    change (Uᴴ * U) i.val j.val = ((F a)ᴴ * F a) i.val j.val
    simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [U, u, i.property, j.property]
    · intro a' _ ha'
      simp [U, u, i.property, j.property, ha']
    · simp
  rw [hsum, charpoly_mul_comm_of_le U Uᴴ (by simpa using hm), htri.charpoly]
  simp only [Fintype.card_prod, Fintype.card_fin, hblock]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro a _ ha
  have : IsEmpty {j // c j = a} :=
    ⟨fun j => ha (Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, j.property⟩)⟩
  exact charpoly_isEmpty

/-- **Mixed characteristic polynomial of independently labelled Gram columns.**
Let $F_a$ be $q$ complex $d\times m$ matrices with $m\le qd$. Place column $j$ of $F_a$ in
block $a$ of a $qd$-dimensional space, with zeros elsewhere, to obtain $u_{ja}$. For each $j$
let the real weights $p_{ja}$ sum to one. The mixed characteristic polynomial of the matrices
$\sum_a p_{ja}u_{ja}u_{ja}^*$ equals $X^{qd-m}$ times the weighted partition polynomial of the
Gram matrices $F_a^* F_a$. The exponent is determined by the dimensions, not by the ranks.

Source: M. Ravichandran and N. Srivastava, *Asymptotically Optimal Multi-Paving*,
Int. Math. Res. Not. IMRN 2021, no. 14, 10908–10940 (https://doi.org/10.1093/imrn/rnz111),
read in [arXiv:1706.03737v2](https://arxiv.org/pdf/1706.03737v2), Lemma 24, p. 16 (uniform
labels and square Gram factors), and the following remark, pp. 16–17 (independent nonuniform
labels). The rectangular exponent and extension to signed normalized weights are derived here. -/
public theorem mixedCharacteristicPolynomial_weighted_gram_partition {m q d : ℕ}
    (hd : m ≤ q * d) (F : Fin q → Matrix (Fin d) (Fin m) ℂ) (p : Fin m → Fin q → ℝ)
    (hsum : ∀ j, ∑ a, p j a = 1) :
    let u (j : Fin m) (a : Fin q) (b : Fin q × Fin d) := if b.1 = a then F a b.2 j else 0
    mixedCharacteristicPolynomial (fun j => ∑ a, (p j a : ℂ) • vecMulVec (u j a) (star (u j a))) =
      X ^ (q * d - m) * weightedPartitionCharpoly (fun j a => (p j a : ℂ))
        (fun a => (F a)ᴴ * F a) := by
  intro u
  let B j a := vecMulVec (u j a) (star (u j a))
  change mixedCharacteristicPolynomial (fun j => ∑ a, (p j a : ℂ) • B j a) = _
  rw [expand_partition_weights B p hsum, weightedPartitionCharpoly, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mixedCharacteristicPolynomial_eq_charpoly_sum_of_eq_vecMulVec (fun j => B j (c j))
    (fun j => u j (c j)) (fun j => star (u j (c j))) (fun _ => rfl)]
  have h := charpoly_selected_columns hd F c
  change (∑ j, B j (c j)).charpoly = _ at h
  rw [h, mul_smul_comm]

end Matrix

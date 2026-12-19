/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
import MathlibExt.LinearAlgebra.Matrix.CarrollIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The Pfaffian and Cayley's determinant identity

Encode a perfect matching by the partner of its least remaining vertex at each step. This
counts each matching once and does not introduce denominators. For the square identity,
Desnanot–Jacobi determines the squares of the entries of the odd tail's adjugate. Over the
universal integer polynomial ring, evaluation at an explicit alternating matrix fixes their
signs. Specialization then works over any commutative ring, including characteristic two.
-/

public section

namespace Matrix

open Finset

/-- **Perfect matchings in least-vertex order.** On $2n+2$ ordered vertices, a matching is
the index $j$ of the partner $j+1$ of vertex zero and a matching on the other $2n$ vertices,
renumbered in increasing order. The empty vertex set has a unique matching.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§0, (0.1)–(0.3), p. 1, for the perfect matchings. -/
@[expose] def PfaffianMatching : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (2 * n + 1) × PfaffianMatching n

instance (n : ℕ) : Fintype (PfaffianMatching n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n _ => exact inferInstanceAs (Fintype (_ × PfaffianMatching n))

/-- **Signed matching weight.** Pairing the first vertex with $j+1$ contributes
$(-1)^j a_{0,j+1}$ times the weight on the remaining vertices; the empty product is $1$.
Thus the sign is the sign of listing each pair together in least-vertex order.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§0, (0.1)–(0.3), p. 1. -/
@[expose] def PfaffianMatching.weight {R : Type*} [CommRing R] :
    {n : ℕ} → PfaffianMatching n → Matrix (Fin (2 * n)) (Fin (2 * n)) R → R
  | 0, _, _ => 1
  | _ + 1, (j, m), A => (-1) ^ j.val * A 0 j.succ * m.weight
      (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))

/-- **Pfaffian.** The Pfaffian of an even-order matrix is the sum, over perfect matchings,
of the signed products of its upper-triangular entries. The empty matrix has Pfaffian $1$.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§0, (0.1)–(0.3), p. 1, and (0.5), p. 2, for the empty convention. -/
@[expose] def pfaffian {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R := ∑ m : PfaffianMatching n, m.weight A

/-- **Pfaffian of the empty matrix.** The unique matching has empty product, so
$\operatorname{Pf}(A)=1$ for a matrix of order zero.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§0, (0.5), p. 2. -/
@[simp] theorem pfaffian_fin_zero {R : Type*} [CommRing R] (A : Matrix (Fin 0) (Fin 0) R) :
    pfaffian (n := 0) A = 1 := by change (∑ _ : Unit, (1 : R)) = 1; simp

/-- **First-row Pfaffian expansion.** For $2n+2$ vertices numbered from zero,
$\operatorname{Pf}(A)=\sum_{j=0}^{2n}(-1)^j a_{0,j+1}\operatorname{Pf}(A_{\hat0,\widehat{j+1}})$,
where the indicated rows and columns are deleted and the remaining indices retain their order.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§0, (0.3)–(0.5), pp. 1–2, here keeping the tail in increasing rather than cyclic order. -/
theorem pfaffian_expand_first {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) :
    A.pfaffian = ∑ j : Fin (2 * n + 1), (-1) ^ j.val * A 0 j.succ *
      (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian := by
  change (∑ m : Fin (2 * n + 1) × PfaffianMatching n, _) = _
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro j _; rw [pfaffian, mul_sum]; rfl

namespace PfaffianProof

private abbrev Mat (R : Type*) (k : ℕ) := Matrix (Fin k) (Fin k) R
private abbrev O (R : Type*) (n : ℕ) := Mat R (2 * n + 1)
private abbrev P (n : ℕ) := MvPolynomial (Fin (2 * n + 1) × Fin (2 * n + 1)) ℤ
private abbrev omitAt {R : Type*} {k : ℕ} (B : Mat R (k + 1)) (i : Fin (k + 1)) :=
  B.submatrix i.succAbove i.succAbove
private abbrev coPf {R : Type*} [CommRing R] {n : ℕ} (B : O R n) (i : Fin (2 * n + 1)) :=
  (-1 : R) ^ i.val * (omitAt B i).pfaffian

private def upper {R : Type*} [CommRing R] {k : ℕ} (f : Fin k × Fin k → R) : Mat R k :=
  of fun i j ↦ if i < j then f (i, j) else if j < i then -f (j, i) else 0

private lemma upper_skew {R : Type*} [CommRing R] {k} (f : Fin k × Fin k → R) :
    (upper f)ᵀ = -upper f := by
  ext i j; rcases lt_trichotomy i j with h | rfl | h <;> simp [upper, *, asymm]

private lemma weight_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ {n} (m : PfaffianMatching n) (A : Mat R (2 * n)), (m.weight (A.map f)) = f (m.weight A) := by
  intro n; induction n with
  | zero => intro m A; simp [PfaffianMatching.weight]
  | succ n ih =>
    rintro ⟨j, m⟩ A
    simp only [PfaffianMatching.weight, Matrix.map_apply, map_mul, map_pow, map_neg,
      map_one]
    congr 1; exact ih _ _

private lemma pf_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (A : Mat R (2 * n)) : (A.map f).pfaffian = f A.pfaffian := by simp [pfaffian, weight_map]

-- Upper entries equal to one specialize every even principal Pfaffian to one.
private lemma pf_ones {R : Type*} [CommRing R] (n : ℕ) (A : Mat R (2 * n))
    (h : ∀ i j, i < j → A i j = 1) : A.pfaffian = 1 := by
  induction n with
  | zero => change (∑ _ : Unit, (1 : R)) = 1; simp
  | succ n ih =>
    rw [pfaffian_expand_first]
    have term (j : Fin (2 * n + 1)) :
        (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian = 1 := by
      apply ih; intro k l hl; apply h
      exact Fin.succ_lt_succ_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr hl)
    simp only [term, h 0 _ (Fin.succ_pos _), mul_one]; rw [Fin.sum_neg_one_pow]; simp

private lemma sign_sq (R : Type*) [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [pow_right_comm]; simp

private lemma det_odd {n} (B : O (P n) n) (hs : Bᵀ = -B) : B.det = 0 := by
  have eq := det_transpose B; rw [hs, det_neg] at eq
  have pow : (-1 : P n) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  simp only [Fintype.card_fin, pow, neg_one_mul] at eq
  have h : (2 : P n) * B.det = 0 := by linear_combination -eq
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma cofactor_sq {n} (B : O (P n) n) (hs : Bᵀ = -B) (i j : Fin (2 * n + 1)) :
    B.adjugate i j ^ 2 = B.adjugate i i * B.adjugate j j := by
  by_cases ij : i = j
  · subst j; rw [pow_two]
  cases n with
  | zero => exfalso; exact ij (Fin.ext (by omega))
  | succ n =>
    have h := MetaMathlibExt.CarrollIdentity.carroll_identity (2 * n + 1) _ B i j ij
    rw [det_odd B hs, zero_mul] at h
    have symm : (B.submatrix j.succAbove i.succAbove).det =
        (B.submatrix i.succAbove j.succAbove).det := by
      rw [← det_transpose (B.submatrix j.succAbove i.succAbove), transpose_submatrix, hs]
      change (-(B.submatrix i.succAbove j.succAbove)).det = _
      rw [det_neg]
      simp [pow_mul]
    simp only [adjugate_fin_succ_eq_det_submatrix, pow_add, ← pow_two, sign_sq, one_mul]
    rw [mul_pow, mul_pow, sign_sq, sign_sq, one_mul, one_mul, symm]
    rw [symm] at h; linear_combination h

private lemma adj_diag {R : Type*} [CommRing R] {n} (B : O R n) (i : Fin (2 * n + 1)) :
    B.adjugate i i = (omitAt B i).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, pow_add, ← pow_two, sign_sq, one_mul]

-- For the all-ones upper triangle the difference of two consecutive rows of B is
-- supported on their two indices, with entries (1,1). Consequently its kernel vectors
-- have alternating signs along the whole column.
private lemma ones_adj {n} (j : Fin (2 * n + 1))
    (hd : (upper (fun _ : Fin (2 * n + 1) × Fin (2 * n + 1) ↦ (1 : ℤ))).adjugate j j = 1) :
    let B : O ℤ n := upper fun _ ↦ 1
    ∀ i, B.adjugate i j = (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val := by
  intro B
  have det0 : B.det = 0 := by
    have eq := det_transpose B; rw [upper_skew, det_neg] at eq
    have pow : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [Fintype.card_fin] at eq
    change (-1 : ℤ) ^ (2 * n + 1) * B.det = B.det at eq
    rw [pow, neg_one_mul] at eq; omega
  have row (k : Fin (2 * n)) : B.adjugate k.castSucc j + B.adjugate k.succ j = 0 := by
    have z (i) : ∑ l, B i l * B.adjugate l j = 0 := by
      have e := congrFun (congrFun (mul_adjugate B) i) j; simpa [det0, Matrix.mul_apply] using e
    have diff (l : Fin (2 * n + 1)) : B k.castSucc l - B k.succ l =
        (if l = k.castSucc then 1 else 0) + (if l = k.succ then 1 else 0) := by
      dsimp only [B, upper, of_apply]
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    have e : ∑ l, (B k.castSucc l - B k.succ l) * B.adjugate l j = 0 := by
      simp only [sub_mul, sum_sub_distrib, z, sub_self]
    simpa [diff, add_mul, sum_add_distrib, ite_mul] using e
  have seq (i : Fin (2 * n + 1)) : B.adjugate i j = (-1) ^ i.val * B.adjugate 0 j := by
    induction i using Fin.induction with
    | zero => simp
    | succ k ih =>
      rw [Fin.val_castSucc] at ih; rw [Fin.val_succ, pow_succ]
      linear_combination (row k) - ih
  have e := seq j; change B.adjugate j j = 1 at hd; rw [hd] at e
  intro i; rw [seq i]; have sq := sign_sq ℤ j.val
  have c : B.adjugate 0 j = (-1) ^ j.val := by
    linear_combination (-(B.adjugate 0 j)) * sq - ((-1 : ℤ) ^ j.val) * e
  rw [c]

private abbrev Alt {R : Type*} [CommRing R] {k} (A : Mat R k) := Aᵀ = -A ∧ ∀ i, A i i = 0

private lemma alt_sub {R : Type*} [CommRing R] {k l} {A : Mat R k} (h : Alt A) (f : Fin l → Fin k) :
    Alt (A.submatrix f f) := ⟨by rw [transpose_submatrix, h.1]; rfl, fun i ↦ h.2 _⟩

private lemma map_upper {S T : Type*} [CommRing S] [CommRing T] {k : ℕ} (e : S →+* T)
    (f : Fin k × Fin k → S) : (upper f).map e = upper (e ∘ f) := by
  ext i j; simp only [upper, Matrix.map_apply, of_apply, Function.comp_apply]
  split_ifs <;> simp

private lemma upper_entries {R : Type*} [CommRing R] {k : ℕ} (A : Mat R k) (h : Alt A) :
    upper (Function.uncurry A) = A := by
  ext i j; rcases lt_trichotomy i j with ij | rfl | ij
  · simp [upper, ij, Function.uncurry]
  · simp [upper, h.2, Function.uncurry]
  · have sk := congrFun (congrFun h.1 i) j
    simpa [upper, ij, ij.not_gt, Function.uncurry] using congrArg Neg.neg sk

private lemma map_coPf {S T : Type*} [CommRing S] [CommRing T] {n} (e : S →+* T) (A : O S n)
    (i : Fin (2 * n + 1)) : e (coPf A i) = coPf (A.map e) i := by
  rw [map_mul, map_pow, map_neg, map_one, ← pf_map]; rfl

private lemma map_adj_entry {S T : Type*} [CommRing S] [CommRing T] {k : ℕ}
    (e : S →+* T) (A : Mat S k) (i j : Fin k) : e (A.adjugate i j) = (A.map e).adjugate i j :=
  congrFun (congrFun (e.map_adjugate A) i) j

-- Assume Cayley at order 2n. Jacobi gives the magnitudes of all (2n)-cofactors of the
-- universal odd alternating matrix; specializing all its upper entries to one fixes the sign.
private lemma odd_adj {n : ℕ}
    (ih : ∀ (R : Type) [CommRing R] (A : Mat R (2 * n)), Alt A → A.det = A.pfaffian ^ 2)
    {R : Type*} [CommRing R] (B : O R n) (hB : Alt B) (i j : Fin (2 * n + 1)) :
    B.adjugate i j = coPf B i * coPf B j := by
  let G : O (P n) n := upper MvPolynomial.X
  have ag : Alt G := ⟨upper_skew _, fun k ↦ by simp [G, upper]⟩
  have diag (k : Fin (2 * n + 1)) : G.adjugate k k = (coPf G k) ^ 2 := by
    rw [adj_diag, ih _ _ (alt_sub ag k.succAbove), mul_pow, sign_sq, one_mul]
  have sq := cofactor_sq G ag.1 i j
  rw [diag, diag, ← mul_pow] at sq
  let e : P n →+* ℤ := MvPolynomial.eval fun _ ↦ 1
  let U : O ℤ n := upper fun _ ↦ 1
  have gu : G.map e = U := by rw [map_upper]; congr 1; funext p; simp [e]
  have one (k : Fin (2 * n + 1)) : (omitAt U k).pfaffian = 1 := by
    apply pf_ones; intro l m h
    simp [U, upper, submatrix_apply, Fin.succAbove_lt_succAbove_iff.mpr h]
  have unit (k) : e (coPf G k) = (-1 : ℤ) ^ k.val := by rw [map_coPf, gu]; simp [coPf, one]
  have central : U.adjugate j j = 1 := by
    rw [← gu, ← map_adj_entry, diag, map_pow, unit, sign_sq]
  have exactSign : G.adjugate i j = coPf G i * coPf G j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with yes | no
    · exact yes
    · exfalso; have contradiction := congrArg e no
      rw [map_adj_entry, gu, ones_adj j central i, map_neg, map_mul, unit, unit] at contradiction
      have nz : (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val ≠ 0 := by simp
      exact nz (by omega)
  let ev : P n →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (Function.uncurry B)
  have spec : G.map ev = B := by
    rw [map_upper]; apply Eq.trans _ (upper_entries B hB); congr 1; funext p; simp [ev]
  have ans := congrArg ev exactSign
  rwa [map_mul, map_adj_entry, map_coPf, map_coPf, spec] at ans

private lemma first_border {R : Type*} [CommRing R] {n : ℕ} (A : Mat R (2 * (n + 1))) (hA : Alt A) :
    let B : O R n := A.submatrix Fin.succ Fin.succ
    A.det = ∑ j : Fin (2 * n + 1), ∑ k : Fin (2 * n + 1),
      A 0 j.succ * B.adjugate j k * A 0 k.succ := by
  intro B; rw [det_succ_row_zero, Fin.sum_univ_succ]; simp only [hA.2, mul_zero, zero_mul, zero_add]
  apply sum_congr rfl; intro j _
  rw [det_succ_column_zero, Finset.mul_sum]; apply sum_congr rfl; intro k _
  have sk : A k.succ 0 = -A 0 k.succ := congrFun (congrFun hA.1 0) k.succ
  have minor : (A.submatrix Fin.succ j.succ.succAbove).submatrix k.succAbove Fin.succ =
      B.submatrix k.succAbove j.succAbove := by ext p q; simp [B, submatrix_apply]
  simp only [submatrix_apply, Fin.succ_succAbove_zero, sk, minor,
    adjugate_fin_succ_eq_det_submatrix, Fin.val_succ, pow_succ, pow_add]; ring

private lemma induction_all (n : ℕ) :
    ∀ (R : Type) [CommRing R] (A : Mat R (2 * n)), Alt A → A.det = A.pfaffian ^ 2 := by
  induction n with
  | zero =>
    intro R _ A _; let : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
    rw [det_isEmpty]; change 1 = (∑ _ : Unit, (1 : R)) ^ 2; simp
  | succ n ih =>
    intro R _ A hA
    let B : O R n := A.submatrix Fin.succ Fin.succ
    have hB : Alt B := alt_sub hA Fin.succ
    have expand : A.pfaffian = ∑ i : Fin (2 * n + 1), A 0 i.succ * coPf B i := by
      rw [pfaffian_expand_first]; apply sum_congr rfl; intro i _
      change (-1) ^ i.val * A 0 i.succ * (omitAt B i).pfaffian =
        A 0 i.succ * ((-1) ^ i.val * (omitAt B i).pfaffian); ring
    rw [first_border A hA, expand, pow_two, Finset.sum_mul]; apply sum_congr rfl; intro j _
    rw [Finset.mul_sum]; apply sum_congr rfl; intro k _
    change A 0 j.succ * B.adjugate j k * A 0 k.succ = _
    rw [odd_adj ih B hB]; ring

end PfaffianProof

open PfaffianProof in
/-- **Cayley's Pfaffian identity.** For an alternating matrix $A$ of even order over a
commutative ring, $\det A=\operatorname{Pf}(A)^2$. Here alternating means $A^T=-A$ and
$a_{ii}=0$, including in characteristic two. No invertibility hypothesis is required.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§0, (0.1)–(0.3), p. 1, and §6, (6.2) and the following sentence, p. 10, attributing the
identity to Cayley (1849). The arbitrary-ring statement with explicit zero diagonal is
proved here. -/
theorem det_eq_pfaffian_sq {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (skew : Aᵀ = -A) (diag : ∀ i, A i i = 0) : A.det = A.pfaffian ^ 2 := by
  let G : Mat (MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℤ) (2 * n) := upper MvPolynomial.X
  have hG : Alt G := ⟨upper_skew _, fun k ↦ by simp [G, upper]⟩
  let e := MvPolynomial.eval₂Hom (Int.castRingHom R) (Function.uncurry A)
  have spec : G.map e = A := by
    rw [map_upper]; apply Eq.trans _ (upper_entries A ⟨skew, diag⟩); congr 1; funext p; simp [e]
  have h := congrArg e (induction_all n _ G hG)
  rwa [RingHom.map_det, map_pow, ← pf_map, show e.mapMatrix G = A from spec, spec] at h

/-- **Cayley's identity for skew-symmetric matrices away from characteristic two.**
Over a commutative ring without zero divisors in which $2\ne0$, skew symmetry alone gives
$\det A=\operatorname{Pf}(A)^2$ in even order.

Source: D. E. Knuth, *Overlapping Pfaffians*, Electron. J. Combin. 3 (1996), R5,
[DOI](https://doi.org/10.37236/1263), [arXiv:math/9503234v1](https://arxiv.org/pdf/math/9503234v1),
§6, (6.2) and the following sentence, p. 10, attributing the identity to Cayley. -/
theorem det_eq_pfaffian_sq_of_skew {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]
    {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (skew : Aᵀ = -A) :
    A.det = A.pfaffian ^ 2 := by
  apply det_eq_pfaffian_sq A skew; intro i
  have e : A i i = -A i i := congrFun (congrFun skew i) i
  have z : (2 : R) * A i i = 0 := by linear_combination e
  exact (mul_eq_zero.mp z).resolve_left (NeZero.ne _)

end Matrix

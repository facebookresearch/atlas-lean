/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Determinants of finite banded Toeplitz matrices

The inverse of a finite upper-triangular convolution matrix contains the complete
homogeneous symmetric polynomials of the roots. Two complementary blocks give a
size reduction for Toeplitz determinants, with no assumption of distinct roots.
-/

public noncomputable section
namespace Matrix.BandedToeplitz
open Matrix Polynomial Finset
open scoped Matrix BigOperators Polynomial

private abbrev g {w} (z : Fin w → ℂ) : ℂ[X] := ∏ i, (X - C (z i))

private def coef (q : ℂ[X]) (k : ℤ) : ℂ := if 0 ≤ k then q.coeff k.toNat else 0

private abbrev h {ι} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (d : ℕ) :=
  MvPolynomial.eval z (MvPolynomial.hsymm ι ℂ d)

private def hh {ι} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then h z k.toNat else 0

/-- **Finite banded Toeplitz matrix from symbol roots.** In row $i$, column $j$ put the
coefficient $a_{i-j}$ of $a(t)=c\,t^{p-w}\prod_{k=1}^w(t-z_k)$, with zero outside the
band $p-w\le i-j\le p$. The coefficient at exponent $p$ is $c$; roots may coincide.

Source: E. A. Maximenko and M. A. Moctezuma-Salazar, *Cofactors and eigenvectors of banded
Toeplitz matrices: Trench formulas via skew Schur polynomials*,
[arXiv:1705.08067v2](https://arxiv.org/pdf/1705.08067v2) (2017; published in
Operators and Matrices 11 (2017), no. 4, [DOI](https://doi.org/10.7153/oam-2017-11-79)),
(2.1)–(2.2), p. 3.
The definition here also allows empty sizes and a zero coefficient $c$. -/
@[expose] def sectionMatrix {w : ℕ} (z : Fin w → ℂ) (c : ℂ) (p n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j ↦
    let k : ℤ := (w : ℤ) - p + i.val - j.val
    if 0 ≤ k then c * (∏ b, (X - C (z b))).coeff k.toNat else 0

private lemma section_apply {w} (z : Fin w → ℂ) (c : ℂ) (p n) (i j : Fin n) :
    sectionMatrix z c p n i j = c * coef (g z) ((w : ℤ) - p + i.val - j.val) := by
  unfold sectionMatrix coef; simp only [of_apply]; split_ifs <;> simp

private lemma gmon {w} (z : Fin w → ℂ) : (g z).Monic := monic_prod_of_monic _ _ (fun i _ ↦
  monic_X_sub_C (z i))

private lemma gdeg {w} (z : Fin w → ℂ) : (g z).natDegree = w := by
  rw [natDegree_prod_of_monic univ _ (fun i _ ↦ monic_X_sub_C (z i))]; simp

private lemma above {w} (z : Fin w → ℂ) {k : ℤ} (hk : (w : ℤ) < k) : coef (g z) k = 0 := by
  simp only [coef, ite_eq_left (show 0 ≤ k by omega)]; apply coeff_eq_zero_of_natDegree_lt
  rw [gdeg]; omega

private lemma coef_factor (a : ℂ) (q : ℂ[X]) (k : ℤ) :
    coef ((X - C a) * q) (k + 1) = coef q k - a * coef q (k + 1) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
    simp [coef, sub_mul, coeff_X_mul, coeff_C_mul, show (0 : ℤ) ≤ k + 1 by omega]
  · by_cases h : k = -1
    · subst k; simp [coef, sub_mul]
    · simp [coef, show ¬0 ≤ k + 1 by omega, hk]

private abbrev weight {ι} (z : ι → ℂ) {k} (s : Sym ι k) : ℂ := (s.val.map z).prod

private lemma hsum {ι} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (d) :
    h z d = ∑ s : Sym ι d, weight z s := by
  simp [h, MvPolynomial.hsymm, MvPolynomial.eval, weight, ← Multiset.prod_hom']

private lemma hcongr {ι κ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (z : κ → ℂ) (e : ι ≃ κ) (d) : h (z ∘ e) d = h z d := by
  rw [hsum, hsum, ← Equiv.sum_comp (Sym.equivCongr e) (weight z)]; apply sum_congr rfl
  intro i _; simp [weight, Sym.equivCongr, Sym.map, Multiset.map_map]
-- Split the multisets containing the distinguished root from those that omit it.
-- Removing one occurrence from the former gives the recurrence for complete functions.

private lemma hopt {ι} [Fintype ι] [DecidableEq ι] (z : Option ι → ℂ) (k) :
    h z (k + 1) = z none * h z k + h (z ∘ some) (k + 1) := by
  rw [hsum, hsum, hsum, ← Equiv.sum_comp symOptionSuccEquiv.symm (weight z), Fintype.sum_sum_type,
    mul_sum]
  congr 1
  · apply sum_congr rfl; intro s _; change weight z (Sym.cons none s) = _
    change (Multiset.map z (none ::ₘ s.val)).prod = _; simp [weight]
  · apply sum_congr rfl; intro s _; change weight z (s.map Function.Embedding.some) = _
    simp [weight, Sym.map, Multiset.map_map, Function.comp_def]

private lemma hstep {w} (z : Fin (w + 1) → ℂ) (k) :
    h z (k + 1) = z 0 * h z k + h (z ∘ Fin.succ) (k + 1) := by
  let e := finSuccEquiv w
  have eq := hopt (z ∘ e.symm) k
  have s : (z ∘ e.symm) ∘ some = z ∘ Fin.succ := by funext i; simp [e]
  rw [hcongr, hcongr, s] at eq; simpa [e] using eq

private lemma hzero {ι} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) : h z 0 = 1 := by simp [h]

private lemma hhstep {w} (z : Fin (w + 1) → ℂ) (k : ℤ) :
    hh z k - z 0 * hh z (k - 1) = hh (z ∘ Fin.succ) k := by
  by_cases pos : 0 < k
  · lift k to ℕ using (le_of_lt pos)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have e : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [e]; simp only [hh, Int.natCast_nonneg, ite_true, Int.toNat_natCast]; rw [hstep]; ring
  · by_cases zero : k = 0
    · subst k; simp [hh, hzero]
    · simp only [hh, ite_eq_right (show ¬0 ≤ k by omega), ite_eq_right (show ¬0 ≤ k - 1 by omega),
        mul_zero, sub_zero]

private def E {w} (z : Fin w → ℂ) (N : ℕ) := of fun (i j : Fin N) ↦ coef (g z)
  ((w : ℤ) + i.val - j.val)

private def H {w} (z : Fin w → ℂ) (N : ℕ) := of fun (i j : Fin N) ↦ hh z ((j.val : ℤ) - i.val)

private def shift (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j ↦ if i.val + 1 = j.val then 1 else 0

private lemma shift_left {N} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (shift N * M) i j = if h : i.val + 1 < N then M ⟨i.val + 1, h⟩ j else 0 := by
  simp only [Matrix.mul_apply, shift, of_apply, ite_mul, one_mul, zero_mul]; split_ifs with h
  · rw [sum_eq_single (⟨i.val + 1, h⟩ : Fin N)]; · simp
    · intro k _ ne; rw [ite_eq_right (fun e ↦ ne (Fin.ext e.symm))]
    · simp
  · apply sum_eq_zero; intro k _; rw [ite_eq_right (by have := k.isLt; omega)]

private lemma shift_right {N} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (M * shift N) i j = if h : 0 < j.val then M i ⟨j.val - 1, by omega⟩ else 0 := by
  simp only [Matrix.mul_apply, shift, of_apply, mul_ite, mul_one, mul_zero]; split_ifs with h
  · rw [sum_eq_single (⟨j.val - 1, by omega⟩ : Fin N)]; · simp [show j.val - 1 + 1 = j.val by omega]
    · intro k _ ne; rw [ite_eq_right (by intro eq; apply ne; apply Fin.ext; dsimp; omega)]
    · simp
  · apply sum_eq_zero; intro k _; rw [ite_eq_right (by omega)]

-- Adding a root multiplies E by I - zU. The complete functions satisfy precisely
-- the recurrence that cancels this factor on the left of H.

private lemma inverse {w} (z : Fin w → ℂ) (N : ℕ) : E z N * H z N = 1 := by
  induction w with
  | zero =>
    have Eg : E z N = 1 := by
      ext i j; by_cases eq : i = j
      · subst j; simp [E, coef, g]
      · rw [Matrix.one_apply_ne eq]; change coef (g z) _ = 0
        rw [show g z = 1 by simp [g] ]; by_cases h : 0 ≤ (i.val : ℤ) - j.val
        · have nz : ((i.val : ℤ) - j.val).toNat ≠ 0 := by have := Fin.val_ne_of_ne eq; omega
          unfold coef; simp only [Nat.cast_zero, zero_add, ite_eq_left h]
          exact coeff_eq_zero_of_natDegree_lt (by simp; omega)
        · simp only [coef, Nat.cast_zero, zero_add, ite_eq_right h]
    have Hg : H z N = 1 := by
      ext i j; by_cases eq : i = j
      · subst j; simp [H, hh, hzero]
      · rw [Matrix.one_apply_ne eq]; change hh z _ = 0; unfold hh; split_ifs with hk
        · have pos : 0 < ((j.val : ℤ) - i.val).toNat := by have := Fin.val_ne_of_ne eq; omega
          rw [hsum]; apply sum_eq_zero; intro s _
          obtain ⟨k, _⟩ := Multiset.card_pos_iff_exists_mem.mp (s.property.symm ▸ pos)
          exact k.elim0
        · rfl
    rw [Eg, Hg, one_mul]
  | succ w ih =>
    let y := z ∘ Fin.succ; let F := 1 - z 0 • shift N
    have Eg : E z N = E y N * F := by
      ext i j; rw [show E y N * F = E y N - z 0 • (E y N * shift N) by simp [F, mul_sub]]
      change coef (g z) ((w + 1 : ℕ) + i.val - j.val : ℤ) = _
      rw [show g z = (X - C (z 0)) * g y from Fin.prod_univ_succ _]
      rw [show ((w + 1 : ℕ) + i.val - j.val : ℤ) = ((w : ℤ) + i.val - j.val) + 1 by push_cast; ring,
        coef_factor]
      change _ = coef (g y) _ - z 0 * ((E y N * shift N) i j)
      rw [shift_right]; congr 1; congr 1
      split_ifs with hj
      · change _ = coef (g y) _; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ j.val)]; push_cast; ring
      · have zero : j.val = 0 := by omega
        apply above; rw [zero]; push_cast; omega
    have Hg : F * H z N = H y N := by
      ext i j; rw [show F * H z N = H z N - z 0 • (shift N * H z N) by simp [F, sub_mul]]
      change hh z _ - z 0 * ((shift N * H z N) i j) = hh y _
      rw [shift_left]
      rw [← hhstep z]; congr 1; congr 1; split_ifs with hi
      · change hh z _ = hh z _; congr 1; dsimp; ring
      · unfold hh; rw [ite_eq_right (by have := j.isLt; omega)]
    rw [Eg, Matrix.mul_assoc, Hg, ih]

private abbrev first {n} (p) (i : Fin n) := i.castAdd p

private abbrev last (n) {p} (i : Fin p) := Fin.natAdd n i

private def head (n) {p} (i : Fin p) : Fin (n + p) := ⟨i.val, by omega⟩

private def tail {n} (p) (i : Fin n) : Fin (n + p) := ⟨p + i.val, by omega⟩

private lemma parts {n p} (M : Matrix (Fin (n + p)) (Fin (n + p)) ℂ) :
    M.det = (fromBlocks (M.submatrix (first p) (first p)) (M.submatrix (first p) (last n))
      (M.submatrix (last n) (first p)) (M.submatrix (last n) (last n))).det := by
  let e : Fin n ⊕ Fin p ≃ Fin (n + p) := finSumFinEquiv
  rw [← det_submatrix_equiv_self e M]; congr 1; apply Matrix.ext; intro i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

private lemma rot_val {N} (i : Fin N) (l : ℕ) : ((finRotate N ^ l) i).val = (i.val + l) % N := by
  have := i.neZero
  induction l with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ l ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    change ((i.val + l) % N + (1 % N)) % N = _
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private abbrev sign (n p : ℕ) := (-1 : ℂ) ^ (p * n)

private lemma cross {n p} (M : Matrix (Fin (n + p)) (Fin (n + p)) ℂ) :
    (fromBlocks (M.submatrix (first p) (tail p)) (M.submatrix (first p) (head n))
      (M.submatrix (last n) (tail p)) (M.submatrix (last n) (head n))).det = sign n p * M.det := by
  let ρ := finRotate (n + p) ^ p; let e : Fin n ⊕ Fin p ≃ Fin (n + p) := finSumFinEquiv
  have le (i : Fin n) : ρ (first p i) = tail p i := by
    apply Fin.ext; rw [rot_val]; change (i.val + p) % (n + p) = p + i.val
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have ri (i : Fin p) : ρ (last n i) = head n i := by
    apply Fin.ext; rw [rot_val]; change (n + i.val + p) % (n + p) = i.val
    rw [show n + i.val + p = i.val + (n + p) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have mat : ((M.submatrix id ρ).submatrix e e) = fromBlocks (M.submatrix (first p) (tail p))
    (M.submatrix (first p) (head n))
      (M.submatrix (last n) (tail p)) (M.submatrix (last n) (head n)) := by
    apply Matrix.ext; intro i j; rcases i with i | i <;> rcases j with j | j <;> first
      | change M _ (ρ (first p j)) = M _ (tail p j); rw [le]; rfl
      | change M _ (ρ (last n j)) = M _ (head n j); rw [ri]; rfl
  rw [← mat, det_submatrix_equiv_self, det_permute', map_pow, sign_finRotate]
  congr 1; simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one, ← pow_mul]; unfold sign
  rcases p with _ | p
  · simp
  · have eq : (n + (p + 1) - 1) * (p + 1) = (p + 1) * n + p * (p + 1) := by
      rw [show n + (p + 1) - 1 = n + p by omega]; ring
    rw [eq, pow_add, (Nat.even_mul_succ_self p).neg_one_pow, mul_one]

private lemma detH {w} (z : Fin w → ℂ) (N) : (H z N).det = 1 := by
  have tri : (H z N).IsUpperTriangular := by
    intro i j lt; change hh z ((j.val : ℤ) - i.val) = 0
    simp only [hh, ite_eq_right (show ¬0 ≤ (j.val : ℤ) - i.val by change j < i at lt; omega)]
  rw [det_of_isUpperTriangular tri]; apply prod_eq_one; intro i _; simp [H, hh, hzero]

private abbrev smallH {w} (z : Fin w → ℂ) (p n) :=
  of fun (i j : Fin p) ↦ hh z ((n : ℤ) - i.val + j.val)
-- The last p rows of B select the first p coordinates. Switching its column blocks
-- isolates the Toeplitz determinant; multiplying by H isolates the smaller determinant.

private lemma basic_det {w} (z : Fin w → ℂ) (n p : ℕ) :
    (sectionMatrix z 1 p n).det = sign n p * (smallH z p n).det := by
  let N := n + p; let A := E z N; let C := H z N
  let B : Matrix (Fin N) (Fin N) ℂ := of fun i j ↦ Fin.addCases (fun k ↦ A (first p k) j) (fun k ↦
    if j = head n k then 1 else 0) i
  have top (i : Fin n) (j) : B (first p i) j = A (first p i) j := by simp [B, first]
  have bot (i : Fin p) (j) : B (last n i) j = if j = head n i then 1 else 0 := by simp [B, last]
  have tt : B.submatrix (first p) (tail p) = sectionMatrix z 1 p n := by
    ext i j; rw [submatrix_apply, top, section_apply, one_mul]; unfold A E; simp only [of_apply]
    congr 1; change (w : ℤ) + i.val - (p + j.val : ℕ) = (w : ℤ) - p + i.val - j.val; push_cast; ring
  have bt : B.submatrix (last n) (tail p) = 0 := by
    ext i j; rw [submatrix_apply, bot, ite_eq_right]; · rfl
    intro eq; have e := congrArg Fin.val eq; change p + j.val = i.val at e; omega
  have bb : B.submatrix (last n) (head n) = 1 := by
    ext i j; rw [submatrix_apply, bot, Matrix.one_apply]; by_cases e : i = j
    · subst j; simp
    · rw [ite_eq_right (by intro h; exact e (Fin.ext (congrArg (fun k : Fin N ↦ k.val) h).symm)),
        ite_eq_right e]
  have x := cross B; rw [tt, bt, bb, det_fromBlocks_zero₂₁, det_one, mul_one] at x
  have top' (i : Fin n) (j) : (B * C) (first p i) j = (1 : Matrix (Fin N) (Fin N) ℂ)
    (first p i) j := by
    rw [Matrix.mul_apply]; simp_rw [top]; change (A * C) _ _ = _; rw [inverse]
  have bot' (i : Fin p) (j) : (B * C) (last n i) j = C (head n i) j := by
    rw [Matrix.mul_apply]; simp [bot, ite_mul]
  have u₁ : (B * C).submatrix (first p) (first p) = 1 := by
    ext i j; rw [submatrix_apply, top', Matrix.one_apply, Matrix.one_apply]; simp [first]
  have u₂ : (B * C).submatrix (first p) (last n) = 0 := by
    ext i j; rw [submatrix_apply, top', Matrix.one_apply]
    apply ite_eq_right; intro h; have eq := congrArg Fin.val h
    change i.val = n + j.val at eq; omega
  have u₄ : (B * C).submatrix (last n) (last n) = smallH z p n := by
    ext i j; rw [submatrix_apply, bot']; change hh z _ = hh z _; congr 1; dsimp [head, last]; ring
  have hd := parts (B * C); rw [u₁, u₂, u₄, det_fromBlocks_zero₁₂, det_one, one_mul, det_mul, detH,
    mul_one] at hd
  rwa [hd] at x

/-- **Baxter–Schmidt determinant of a banded Toeplitz matrix.** Given $w$ roots,
a coefficient $c$ and a nonnegative integer $p$, the $n$-row determinant equals
$(-1)^{pn}c^n\det[h_{n-i+j}(z)]_{i,j=1}^p$. Here $h_k$ is complete homogeneous of degree
$k$, and zero for $k<0$. The roots may coincide or be zero.

Source: E. A. Maximenko and M. A. Moctezuma-Salazar, *Cofactors and eigenvectors of banded
Toeplitz matrices: Trench formulas via skew Schur polynomials*,
[arXiv:1705.08067v2](https://arxiv.org/pdf/1705.08067v2) (2017; published in
Operators and Matrices 11 (2017), no. 4, [DOI](https://doi.org/10.7153/oam-2017-11-79)),
(2.7), p. 4 and Remark 4.9,
(4.13), p. 15. They attribute (4.13) to G. Baxter and P. Schmidt, *Determinants of a certain
class of non-Hermitian Toeplitz matrices*, Math. Scand. 9 (1961), 122–128 (not read; unverified).
The cases of an empty root list, empty matrix sizes or zero top coefficient are proved here. -/
theorem det_sectionMatrix {w} (z : Fin w → ℂ) (c : ℂ) (p n : ℕ) :
    (sectionMatrix z c p n).det = (-1 : ℂ) ^ (p * n) * c ^ n * (of fun (i j : Fin p) ↦
      let k : ℤ := (n : ℤ) - i.val + j.val
      if 0 ≤ k then MvPolynomial.eval z (MvPolynomial.hsymm (Fin w) ℂ k.toNat) else 0).det := by
  have eq : sectionMatrix z c p n = c • sectionMatrix z 1 p n := by
    ext i j; simp [section_apply, smul_eq_mul]
  rw [eq, det_smul, basic_det]; simp [sign, smallH, hh, h]; ring

private def exponent (w p n : ℕ) (j : ℕ) := if j < w - p then j else j + n

private abbrev alt {w} (z : Fin w → ℂ) (n p : ℕ) := of fun (i j : Fin w) ↦
  z i ^ exponent w p n j.val

-- Coefficient determinant of the low monomials, high monomials and symbol multiples.
-- After removing the low monomials, the middle coefficient rows of the symbol
-- multiples are the Toeplitz matrix. The high monomials supply the complementary identity.

private lemma alternating {q p n} (z : Fin (q + p) → ℂ) :
    (alt z n p).det = (vandermonde z).det * (sign n p * (sectionMatrix z 1 p n).det) := by
  classical
  let w := q + p; let N := w + n
  let P (j : Fin N) : ℂ[X] := if j.val < w then X ^ exponent w p n j.val else X ^ (j.val - w) * g z
  let Cc : Matrix (Fin N) (Fin N) ℂ := of fun i j ↦ (P j).coeff i.val
  let d : Fin q ⊕ Fin (n + p) ≃ Fin N := finSumFinEquiv.trans (finCongr (by dsimp [N, w]; omega))
  let low (i : Fin q) : Fin N := ⟨i.val, by dsimp [N, w]; omega⟩
  let rem (i : Fin (n + p)) : Fin N := ⟨q + i.val, by dsimp [N, w]; omega⟩
  let K := Cc.submatrix rem rem
  have lowP (j : Fin q) : P (low j) = X ^ j.val := by
    simp only [P, low, exponent, show q + p - p = q by omega, w, ite_eq_left j.isLt,
      ite_eq_left (show j.val < q + p by omega)]
  have highP (j : Fin p) : P (rem (head n j)) = X ^ (q + j.val + n) := by
    simp only [P, rem, head, exponent, w, Nat.add_sub_cancel,
      ite_eq_left (show q + j.val < q + p by omega), ite_eq_right (show ¬q + j.val < q by omega)]
  have mulP (j : Fin n) : P (rem (tail p j)) = X ^ j.val * g z := by
    simp only [P, rem, tail, w, ite_eq_right (show ¬q + (p + j.val) < q + p by omega),
      show q + (p + j.val) - (q + p) = j.val by omega]
  have block : Cc.submatrix d d = fromBlocks 1 (Cc.submatrix low rem) 0 K := by
    apply Matrix.ext; intro i j; rcases i with i | i <;> rcases j with j | j
    · change (P (low j)).coeff i.val = (1 : Matrix (Fin q) (Fin q) ℂ) i j
      rw [lowP, coeff_X_pow, Matrix.one_apply]; simp [Fin.ext_iff]
    · rfl
    · change (P (low j)).coeff (q + i.val) = 0; rw [lowP, coeff_X_pow, ite_eq_right (by omega)]
    · rfl
  have cdet : Cc.det = K.det := by rw [← det_submatrix_equiv_self d Cc, block,
    det_fromBlocks_zero₂₁, det_one, one_mul]
  have UL : K.submatrix (first p) (tail p) = sectionMatrix z 1 p n := by
    ext i j; change (P (rem (tail p j))).coeff (q + i.val) = _
    rw [mulP, coeff_X_pow_mul', section_apply, one_mul]
    have eq : ((q + p : ℕ) : ℤ) - p + i.val - j.val = ((q + i.val : ℕ) : ℤ) - j.val := by
      push_cast; ring
    rw [eq]; by_cases le : j.val ≤ q + i.val
    · rw [ite_eq_left le]; unfold coef
      rw [ite_eq_left (show (0 : ℤ) ≤ (q + i.val : ℕ) - j.val by omega)]; congr 1; omega
    · rw [ite_eq_right le]; simp only [coef,
        ite_eq_right (show ¬(0 : ℤ) ≤ (q + i.val : ℕ) - j.val by omega)]
  have UR : K.submatrix (first p) (head n) = 0 := by
    ext i j; change (P (rem (head n j))).coeff (q + i.val) = 0
    rw [highP, coeff_X_pow, ite_eq_right (by omega)]
  have LR : K.submatrix (last n) (head n) = 1 := by
    ext i j; change (P (rem (head n j))).coeff (q + (n + i.val)) = _
    rw [highP, coeff_X_pow, Matrix.one_apply]; by_cases eq : i = j
    · subst j; simp [Nat.add_comm, Nat.add_left_comm]
    · rw [ite_eq_right (by have := Fin.val_ne_of_ne eq; omega), ite_eq_right eq]
  have kd := cross K; rw [UL, UR, LR, det_fromBlocks_zero₁₂, det_one, mul_one] at kd
  have cdet' : Cc.det = sign n p * (sectionMatrix z 1 p n).det := by
    rw [cdet, kd, ← mul_assoc, ← sq, sign, ← pow_mul, Nat.mul_comm _ 2, pow_mul]; simp
  -- Evaluate at the roots and keep the n highest coefficients, first in the
  -- ordinary monomial basis and then in the mixed family of columns above.
  let V0 := vandermonde z
  let V1 : Matrix (Fin w) (Fin n) ℂ := of fun i j ↦ z i ^ (w + j.val)
  let F : Matrix (Fin N) (Fin N) ℂ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks V0 V1 0 1)
  have fdet : F.det = V0.det := by unfold F; rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one,
    mul_one]
  have top (i : Fin w) (j : Fin N) : F (first n i) j = z i ^ j.val := by
    refine Fin.addCases ?_ ?_ j
    · intro k; change (fromBlocks V0 V1 0 1) (finSumFinEquiv.symm (first n i)) (finSumFinEquiv.symm
        (first n k)) = _; simp [first, V0, vandermonde_apply]
    · intro k; change (fromBlocks V0 V1 0 1) (finSumFinEquiv.symm (first n i)) (finSumFinEquiv.symm
        (last w k)) = _; rw [show finSumFinEquiv.symm (last w k) =
        Sum.inr k from finSumFinEquiv.symm_apply_apply (Sum.inr k)]; simp [first, V1]
  have bot (i : Fin n) (j : Fin N) : F (last w i) j = if j = last w i then 1 else 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro k; have ne : first n k ≠ last w i := by
        intro h; have t := congrArg Fin.val h; change k.val = w + i.val at t; omega
      simp [F, last, reindex_apply, submatrix_apply, ne]
    · intro k; simp [F, last, reindex_apply, submatrix_apply, Matrix.one_apply, eq_comm,
        Fin.ext_iff]
  have polydeg (j) : (P j).natDegree < N := by
    unfold P; split_ifs with hj
    · rw [natDegree_X_pow]; unfold exponent; split_ifs <;> dsimp [N] <;> omega
    · apply lt_of_le_of_lt (natDegree_mul_le ..); rw [natDegree_X_pow, gdeg]
      change j.val - w + w < N; omega
  have evals (i : Fin w) (j : Fin N) : (F * Cc) (first n i) j = (P j).eval (z i) := by
    rw [Matrix.mul_apply]; simp_rw [top]; change (∑ k : Fin N, z i ^ k.val * (P j).coeff k.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ z i ^ k * (P j).coeff k), eval_eq_sum_range' (polydeg j)]
    apply sum_congr rfl; intro k _; ring
  have coeffs (i : Fin n) (j : Fin N) : (F * Cc) (last w i) j = (P j).coeff (w + i.val) := by
    rw [Matrix.mul_apply]; simp_rw [bot]; simp [ite_mul, Cc, last]
  let B := (F * Cc).submatrix (last w) (last w)
  have ev1 (j : Fin w) : P (first n j) = X ^ exponent w p n j.val := by
    dsimp only [P, first, Fin.val_castAdd]; simp [j.isLt]
  have ev2 (j : Fin n) : P (last w j) = X ^ j.val * g z := by simp [P, last]
  have bdet : B.det = 1 := by
    have tri : B.IsUpperTriangular := by
      intro i j lt; change (F * Cc) (last w i) (last w j) = 0; rw [coeffs, ev2]
      apply coeff_eq_zero_of_natDegree_lt; apply lt_of_le_of_lt (natDegree_mul_le ..)
      rw [gdeg, natDegree_X_pow]; change j < i at lt; dsimp [w]; omega
    rw [det_of_isUpperTriangular tri]; apply prod_eq_one; intro i _
    change (F * Cc) (last w i) (last w i) = 1; rw [coeffs, ev2, coeff_X_pow_mul]
    have h := (gmon z).coeff_natDegree; rwa [gdeg] at h
  have evblock : (F * Cc).submatrix (first n) (first n) = alt z n p := by
    ext i j; rw [submatrix_apply, evals, ev1, eval_pow, eval_X]; rfl
  have zeros : (F * Cc).submatrix (first n) (last w) = 0 := by
    ext i j; rw [submatrix_apply, evals, ev2, eval_mul, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [prod_eq_zero (f := fun k ↦ z i - z k) (mem_univ i) (sub_self _), mul_zero]; rfl
  have total := parts (F * Cc); rw [evblock, zeros, det_fromBlocks_zero₁₂,
    show ((F * Cc).submatrix (last w) (last w)).det = 1 from bdet, mul_one, det_mul, fdet,
    cdet'] at total
  exact total.symm

/-- **Rectangular alternant for the banded Toeplitz determinant.** For $p\le w$, multiplying
$\det T_n$ by the Vandermonde determinant of the symbol roots gives $(-1)^{pn}c^n$ times
their alternant with ascending exponents $0,\ldots,w-p-1,n+w-p,\ldots,n+w-1$.
No division by root differences occurs in this identity.

Source: E. A. Maximenko and M. A. Moctezuma-Salazar, *Cofactors and eigenvectors of banded
Toeplitz matrices: Trench formulas via skew Schur polynomials*,
[arXiv:1705.08067v2](https://arxiv.org/pdf/1705.08067v2) (2017; published in
Operators and Matrices 11 (2017), no. 4, [DOI](https://doi.org/10.7153/oam-2017-11-79)),
Remark 4.9, (4.14), p. 15,
attributed there to W. F. Trench, *On the eigenvalue problem for Toeplitz band matrices*,
Linear Algebra Appl. 64 (1985), 199–214, Theorem 2 (not read; unverified). The cross-multiplied
version, including coincident roots, empty sizes and a zero top coefficient, is proved here. -/
theorem det_mul_vandermonde {w} (z : Fin w → ℂ) (c : ℂ) (p n : ℕ) (hp : p ≤ w) :
    (sectionMatrix z c p n).det * (vandermonde z).det = (-1 : ℂ) ^ (p * n) * c ^ n *
      (of fun i j : Fin w ↦ z i ^ (if j.val < w - p then j.val else j.val + n)).det := by
  obtain ⟨q, he⟩ := Nat.exists_eq_add_of_le hp; rw [Nat.add_comm] at he; subst w
  have h := alternating (n := n) (q := q) (p := p) z
  have eq : sectionMatrix z c p n = c • sectionMatrix z 1 p n := by
    ext i j; simp [section_apply, smul_eq_mul]
  rw [eq, det_smul, Fintype.card_fin]; change _ = sign n p * c ^ n * (alt z n p).det
  rw [h]; have s : sign n p ^ 2 = 1 := by rw [sign, ← pow_mul, Nat.mul_comm _ 2, pow_mul]; simp
  linear_combination - (c ^ n * (sectionMatrix z 1 p n).det * (vandermonde z).det) * s

/-- **Trench's quotient for a banded Toeplitz determinant.** If the $w$ roots are distinct
and $p\le w$, divide the alternant with exponents $0,\ldots,w-p-1,n+w-p,\ldots,n+w-1$
by the ordinary Vandermonde determinant and multiply by $(-1)^{pn}c^n$ to obtain $\det T_n$.

Source: E. A. Maximenko and M. A. Moctezuma-Salazar, *Cofactors and eigenvectors of banded
Toeplitz matrices: Trench formulas via skew Schur polynomials*,
[arXiv:1705.08067v2](https://arxiv.org/pdf/1705.08067v2) (2017; published in
Operators and Matrices 11 (2017), no. 4, [DOI](https://doi.org/10.7153/oam-2017-11-79)),
Remark 4.9, (4.14), p. 15,
attributed there to W. F. Trench, *On the eigenvalue problem for Toeplitz band matrices*,
Linear Algebra Appl. 64 (1985), 199–214, Theorem 2 (not read; unverified). The empty-size,
empty-root-list and zero-top-coefficient cases are proved here. -/
theorem det_eq_alternant_div {w} (z : Fin w → ℂ) (distinct : Function.Injective z)
    (c : ℂ) (p n : ℕ) (hp : p ≤ w) :
    (sectionMatrix z c p n).det = (-1 : ℂ) ^ (p * n) * c ^ n *
      (of fun i j : Fin w ↦ z i ^ (if j.val < w - p then j.val else j.val + n)).det /
      (vandermonde z).det :=
  (eq_div_iff (det_vandermonde_ne_zero_iff.mpr distinct)).mpr (det_mul_vandermonde z c p n hp)

end Matrix.BandedToeplitz

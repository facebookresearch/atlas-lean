/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Matrix.Block
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.NormNum

/-!
# The multiplicity of one in the unitary-divisor Redheffer matrix

After subtracting the identity, the matrix is a rank-one update of the strictly upper
unitary-divisibility matrix. Its powers detect chains of strict unitary divisors. The longest
chain from one to a label adds its full prime-power blocks one at a time. This gives the last
nonzero coefficient in the shifted characteristic polynomial and hence its order of vanishing.
-/

open Matrix Polynomial Finset

namespace Matrix

/-- **Redheffer matrix built from unitary divisibility.**

Rows and columns represent the labels $1,\ldots,n$. Every entry of the first column is one;
elsewhere the entry is one if the row label divides the column label and is coprime to the
quotient, and zero otherwise. The entries are taken in the rational field.

Source: O. Bordellès, *A Note on a Unitary Analog to Redheffer’s Matrix*,
[arXiv:1905.11183v2, §1, p. 1](https://arxiv.org/pdf/1905.11183v2#page=1). The positive labels
are represented here by adding one to the zero-based indices. -/
@[expose] public def unitaryDivisorRedheffer (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j ↦ if j.val = 0 ∨ ((i.val + 1) ∣ (j.val + 1) ∧
    (i.val + 1).Coprime ((j.val + 1) / (i.val + 1))) then 1 else 0

namespace UnitaryRedheffer

private abbrev label {n : ℕ} (i : Fin n) : ℕ := i.val + 1
private def ud (a b : ℕ) : Prop := a ∣ b ∧ a.Coprime (b / a)
private instance (a b : ℕ) : Decidable (ud a b) := inferInstanceAs (Decidable (_ ∧ _))
private def omegaN (a : ℕ) : ℕ := a.primeFactors.card
private def K (n : ℕ) : ℕ := Finset.univ.sup fun i : Fin n ↦ omegaN (label i)
private def T (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j ↦ if i < j ∧ ud (label i) (label j) then 1 else 0
private def u {n : ℕ} (i : Fin n) : ℚ := if i.val = 0 then 0 else 1
private noncomputable def c (n : ℕ) [NeZero n] (k : ℕ) : ℚ := ((T n ^ k) *ᵥ u) 0
private inductive Reach : ℕ → ℕ → ℕ → Prop
  | refl (a : ℕ) : Reach 0 a a
  | snoc {k a b d : ℕ} : Reach k a b → b < d → ud b d → Reach (k+1) a d

/- An entry of the `k`th power vanishes if its column is fewer than `k` steps
above its row. -/
private lemma T_pow_apply_eq_zero_of_lt (n k : ℕ) (i j : Fin n) (h : j.val < i.val + k) :
    (T n ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have hij : i ≠ j := by rintro rfl; omega
    simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hlj : l < j
    · have hl : l.val < j.val := hlj
      rw [ih i l (by omega), zero_mul]
    · simp [T, hlj]

/- The strict incidence matrix on `Fin n` has zero `n`th power. -/
private theorem T_pow_eq_zero (n : ℕ) : T n ^ n = 0 := by
  ext i j
  exact T_pow_apply_eq_zero_of_lt n n i j (by have := j.isLt; omega)

/- As `T n` is upper triangular with zero diagonal, its characteristic polynomial is `X ^ n`. -/
private theorem charpoly_T (n : ℕ) : (T n).charpoly = Polynomial.X ^ n := by
  have htri : (T n).IsUpperTriangular := by
    intro i j hji
    simp [T, not_lt_of_gt (show j < i from hji)]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  simp [T]

/- The adjugate of `X I - T` is the finite geometric sum in `T` when `T ^ n = 0`
and `T.charpoly = X ^ n`. -/
private theorem adjugate_charmatrix_of_nilpotent {n : ℕ} (T : Matrix (Fin n) (Fin n) ℚ)
    (hz : T ^ n = 0) (hc : T.charpoly = X ^ n) :
    (charmatrix T).adjugate =
      ∑ k ∈ range n, (X ^ (n - 1 - k) : ℚ[X]) • (T ^ k).map Polynomial.C := by
  let A := (C : ℚ →+* ℚ[X]).mapMatrix T
  let B := Matrix.scalar (Fin n) (X : ℚ[X])
  have hAB : Commute A B := (Matrix.scalar_commute X (Commute.all X) A).symm
  have hA (k : ℕ) : A ^ k = (C : ℚ →+* ℚ[X]).mapMatrix (T ^ k) :=
    (map_pow _ _ _).symm
  have hB (k : ℕ) : B ^ k = Matrix.scalar (Fin n) (X ^ k : ℚ[X]) :=
    (map_pow _ _ _).symm
  have hdet : (charmatrix T).det = X ^ n := hc
  have hreg : IsLeftRegular (charmatrix T).det := by
    rw [hdet]
    intro a b hab
    exact mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X : ℚ[X]) ≠ 0)) hab
  apply (Matrix.isRegular_of_isLeftRegular_det hreg).left
  change charmatrix T * _ = charmatrix T * _
  rw [Matrix.mul_adjugate, hdet]
  have hchar : B - A = charmatrix T := rfl
  have hgeom := hAB.mul_neg_geom_sum₂ n
  simp only [hchar, hA, hB, hz, map_zero, sub_zero, Matrix.scalar_apply,
    ← Matrix.smul_eq_mul_diagonal,
    RingHom.mapMatrix_apply] at hgeom
  simpa only [Matrix.smul_one_eq_diagonal] using hgeom.symm

private theorem decompose (n : ℕ) [NeZero n] :
    unitaryDivisorRedheffer n - 1 = T n + vecMulVec u (Pi.single (0 : Fin n) (1 : ℚ)) := by
  ext i j
  change (if j.val = 0 ∨ ud (label i) (label j) then (1 : ℚ) else 0) -
      (1 : Matrix (Fin n) (Fin n) ℚ) i j =
    (if i < j ∧ ud (label i) (label j) then 1 else 0) +
      u i * (Pi.single (0 : Fin n) 1 : Fin n → ℚ) j
  have self (a : Fin n) : ud (label a) (label a) := by simp [ud, label]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [self, u, hi]
  by_cases hj : j = 0
  · subst j
    have hi : i.val ≠ 0 := fun h ↦ hij (Fin.ext h)
    simp [hij, u, hi]
  have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
  by_cases hd : ud (label i) (label j)
  · have hle := Nat.le_of_dvd (Nat.succ_pos j.val) hd.1
    change i.val + 1 ≤ j.val + 1 at hle
    have hlt : i < j := lt_of_le_of_ne (Nat.le_of_succ_le_succ hle) hij
    simp [hd, hlt, hij, hj]
  · simp [hd, hij, hj', Pi.single_eq_of_ne hj]

private theorem max_bounds (n : ℕ) (hn : 2 ≤ n) : 0 < K n ∧ K n < n := by
  have htwo : omegaN 2 = 1 := by simp [omegaN, Nat.prime_two.primeFactors]
  let two : Fin n := ⟨1, by omega⟩
  have ht : omegaN 2 ≤ K n :=
    Finset.le_sup (f := fun i : Fin n ↦ omegaN (label i)) (b := two) (Finset.mem_univ _)
  rw [htwo] at ht
  refine ⟨ht, ?_⟩
  apply (Finset.sup_lt_iff (by change 0 < n; omega)).mpr
  intro i _
  have hi : (label i).primeFactors ⊆ Icc 2 (label i) := by
    intro p hp
    obtain ⟨hprime, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd⟩
  have h := Finset.card_le_card hi
  rw [Nat.card_Icc] at h
  change (label i).primeFactors.card < n
  dsimp only [label] at h ⊢
  omega

/- In the characteristic matrix the rank-one update has a minus sign. Pairing its
adjugate term with the first coordinate gives the coefficients `c n k`. -/
private theorem charpoly_comp_add_one (n : ℕ) [NeZero n]
    (hj : (charmatrix (T n)).adjugate = ∑ k ∈ range n,
      (X ^ (n - 1 - k) : ℚ[X]) • ((T n) ^ k).map C)
    (ht : (T n).charpoly = X ^ n)
    (hdecomp : unitaryDivisorRedheffer n - 1 = T n + vecMulVec u (Pi.single (0 : Fin n) 1)) :
    (unitaryDivisorRedheffer n).charpoly.comp (X + C 1) =
      X ^ n - ∑ k ∈ range n, C (c n k) * X ^ (n - 1 - k) := by
  have hmatrix : charmatrix (unitaryDivisorRedheffer n - 1) = charmatrix (T n) +
      vecMulVec (C ∘ u) (Pi.single (0 : Fin n) (-1 : ℚ[X])) := by
    rw [hdecomp]
    ext i j : 1
    by_cases h : j = 0
    · subst j
      simp [charmatrix_apply, vecMulVec_apply]
      abel
    · simp [charmatrix_apply, vecMulVec_apply, Pi.single_eq_of_ne h]
  have hcoeff : ((charmatrix (T n)).adjugate *ᵥ (C ∘ u)) 0 =
      ∑ k ∈ range n, C (c n k) * X ^ (n - 1 - k) := by
    rw [hj, sum_mulVec, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, mul_comm]
    rfl
  rw [← Matrix.charpoly_sub_scalar, map_one, Matrix.charpoly, hmatrix, Matrix.det_add_vecMulVec,
    single_dotProduct, neg_one_mul, hcoeff, ← Matrix.charpoly, ht, sub_eq_add_neg]

/- Adding the prime-power factors of `m` one at a time attains length `omegaN m`. -/
private theorem reach_attain (m : ℕ) (hm : 0 < m) : Reach (omegaN m) 1 m := by
  induction m using Nat.recOnPrimePow with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | one => simpa [omegaN] using Reach.refl 1
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : 0 < a := Nat.pos_of_ne_zero (right_ne_zero_of_mul hm.ne')
    have hc : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left n
    change Reach (p ^ n * a).primeFactors.card 1 _
    rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      Nat.primeFactors_prime_pow hn.ne' hp, Finset.card_singleton, Nat.add_comm]
    apply Reach.snoc (ih ha)
    · simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt hn.ne') ha
    · exact ⟨dvd_mul_left _ _, by simpa [Nat.mul_div_cancel _ ha] using hc.symm⟩

/- Each strict unitary step introduces at least one new prime divisor. -/
private theorem reach_upper {k m : ℕ} (h : Reach k 1 m) : k ≤ omegaN m := by
  generalize (1 : ℕ) = a at h
  induction h with
  | refl => exact Nat.zero_le _
  | @snoc k a b d _ hlt hud ih =>
    obtain ⟨⟨q, rfl⟩, hc⟩ := hud
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    have hq : 1 < q := by
      by_contra! hq
      exact hlt.not_ge (by simpa using Nat.mul_le_mul_left b hq)
    have hcop : b.Coprime q := by simpa [Nat.mul_div_cancel_left _ hb] using hc
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hq)
    unfold omegaN at ih ⊢
    rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
    omega

private theorem T_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ T n i j := by
  unfold T
  split <;> norm_num

/- Every entry of every natural power of `T` is nonnegative. -/
private theorem T_pow_nonneg (n k : ℕ) (i j : Fin n) : 0 ≤ (T n ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih i x) (T_nonneg x j)

private theorem reach_le {k a b : ℕ} (h : Reach k a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | snoc _ hlt _ ih => exact ih.trans hlt.le

private theorem reach_zero_iff {a b : ℕ} : Reach 0 a b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Reach.refl a

private theorem mul_T_pos_iff {n : ℕ} (q : ℚ) (i j : Fin n) :
    0 < q * T n i j ↔ 0 < q ∧ i < j ∧ ud (label i) (label j) := by
  by_cases h : i < j ∧ ud (label i) (label j) <;> simp [T, h]

/- A power entry is positive exactly when a chain of that length joins its labels. -/
private theorem T_pow_pos_iff (n k : ℕ) (i j : Fin n) :
    0 < (T n ^ k) i j ↔ Reach k (label i) (label j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, reach_zero_iff]
    by_cases h : i = j
    · simp [h]
    · have hv : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
      simp [h, label, hv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun x _ ↦ mul_nonneg (T_pow_nonneg n k i x) (T_nonneg x j))]
    simp only [Finset.mem_univ, true_and, mul_T_pos_iff, ih]
    constructor
    · rintro ⟨x, hp, hxj, hud⟩
      exact hp.snoc (Nat.succ_lt_succ hxj) hud
    · intro h
      cases h with
      | snoc hp hlt hud =>
        rename_i b
        have hb := reach_le hp
        have hj := j.isLt
        let x : Fin n := ⟨b - 1, by dsimp [label] at hlt; omega⟩
        have hx : label x = b := by
          change b - 1 + 1 = b
          dsimp [label] at hb
          omega
        refine ⟨x, ?_, ?_, ?_⟩
        · rwa [hx]
        · have : label x < label j := hx ▸ hlt
          exact Nat.lt_of_succ_lt_succ this
        · rwa [hx]

private theorem u_nonneg {n : ℕ} (j : Fin n) : 0 ≤ u j := by
  unfold u
  split <;> norm_num

/- The weighted sum of the first row is nonnegative. -/
private theorem c_nonneg (n : ℕ) [NeZero n] (k : ℕ) : 0 ≤ c n k := by
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (T_pow_nonneg n k 0 j) (u_nonneg j)

private theorem mul_u_pos_iff {n : ℕ} (q : ℚ) (j : Fin n) :
    0 < q * u j ↔ j.val ≠ 0 ∧ 0 < q := by
  by_cases h : j.val = 0 <;> simp [u, h]

/- The weighted row sum is positive exactly when a chain from `1` ends off the first index. -/
private theorem c_pos_iff (n : ℕ) [NeZero n] (k : ℕ) :
    0 < c n k ↔ ∃ j : Fin n, j.val ≠ 0 ∧ Reach k 1 (label j) := by
  change 0 < ∑ j : Fin n, (T n ^ k) 0 j * u j ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ ↦ mul_nonneg (T_pow_nonneg n k 0 j) (u_nonneg j))]
  have h : label (0 : Fin n) = 1 := by simp [label]
  simp only [Finset.mem_univ, true_and, mul_u_pos_iff, T_pow_pos_iff, h]

/- The last nonzero coefficient in the reversed expansion about `1` determines the
multiplicity of `1` as a root. -/
private theorem rootMultiplicity_one_of_lastCoefficient {n K : ℕ} (hk : K < n) (a : ℕ → ℚ)
    (ha : a K ≠ 0) (hz : ∀ k, K < k → a k = 0) (p : ℚ[X])
    (hp : p.comp (X + C 1) = X ^ n - ∑ k ∈ Finset.range n, C (a k) * X ^ (n - 1 - k)) :
    p.rootMultiplicity 1 = n - 1 - K := by
  let q := p.comp (X + C 1)
  have hcoeff (j : ℕ) (hj : j < n) : q.coeff j = -a (n - 1 - j) := by
    simp only [q, hp, coeff_sub, coeff_X_pow, ite_eq_right hj.ne, finsetSum_coeff,
      coeff_C_mul_X_pow, zero_sub, neg_inj]
    rw [Finset.sum_eq_single_of_mem (n - 1 - j) (Finset.mem_range.mpr (by omega))]
    · exact ite_eq_left (by omega)
    · intro k hmem hne
      have hkn := Finset.mem_range.mp hmem
      exact ite_eq_right (by omega)
  have hlast : q.coeff (n - 1 - K) ≠ 0 := by
    rw [hcoeff _ (by omega), show n - 1 - (n - 1 - K) = K by omega]
    exact neg_ne_zero.mpr ha
  rw [rootMultiplicity_eq_natTrailingDegree]
  change q.natTrailingDegree = n - 1 - K
  refine le_antisymm (natTrailingDegree_le_of_ne_zero hlast) ?_
  by_contra! h
  have hq : q ≠ 0 := fun hzero ↦ hlast (by simp [hzero])
  apply (coeff_natTrailingDegree_ne_zero.mpr hq)
  rw [hcoeff _ (by omega), hz _ (by omega), neg_zero]

/-- **Root multiplicity of one for the unitary-divisor Redheffer matrix.**

For $n\ge2$, let $K$ be the largest number of distinct prime factors of an integer between
$1$ and $n$, inclusive. The characteristic polynomial of the order-$n$ unitary-divisor
Redheffer matrix has a root of multiplicity $n-1-K$ at one, where zero multiplicity means
one is not a root. This is algebraic multiplicity, not the dimension of an eigenspace.

Source: O. Bordellès, *A Note on a Unitary Analog to Redheffer’s Matrix*,
[arXiv:1905.11183v2](https://arxiv.org/pdf/1905.11183v2#page=4), §3.1, Theorem 4 and (2),
pp. 4–5. The source gives $n-k_n$ with $k_1=0$ and $k_n=\max(k_{n-1},1+\omega(n))$ for
$n\ge2$. Its maximum form for $n\ge2$ is proved here for the rational characteristic polynomial. -/
public theorem rootMultiplicity_one {n : ℕ} (hn : 2 ≤ n) :
    (unitaryDivisorRedheffer n).charpoly.rootMultiplicity 1 =
      n - 1 - Finset.univ.sup (fun i : Fin n ↦ (i.val + 1).primeFactors.card) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hpos, hlt⟩ := max_bounds n hn
  have hlast : 0 < c n (K n) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
      Finset.univ_nonempty (fun i ↦ omegaN (label i))
    change K n = omegaN (label j) at hj
    apply (c_pos_iff n _).mpr
    refine ⟨j, ?_, hj.symm ▸ reach_attain (label j) (Nat.succ_pos _)⟩
    intro hz
    simp [omegaN, label, hz] at hj
    omega
  have hstop (k : ℕ) (hk : K n < k) : c n k = 0 := by
    apply le_antisymm _ (c_nonneg n k)
    by_contra! h
    obtain ⟨j, _, hchain⟩ := (c_pos_iff n k).mp h
    have hmax : omegaN (label j) ≤ K n :=
      Finset.le_sup (f := fun i : Fin n ↦ omegaN (label i)) (Finset.mem_univ j)
    exact hk.not_ge ((reach_upper hchain).trans hmax)
  exact rootMultiplicity_one_of_lastCoefficient hlt (c n) hlast.ne' hstop _
    (charpoly_comp_add_one n
      (adjugate_charmatrix_of_nilpotent _ (T_pow_eq_zero n) (charpoly_T n)) (charpoly_T n)
      (decompose n))

end UnitaryRedheffer

end Matrix

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Exact fibers of affine Toeplitz hashes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74. The exercise asks whether the binary affine Toeplitz construction
preserves pairwise independence and how many random bits it uses. The exact fiber counts and
higher-order behavior are proved here and not attributed to that question.
-/

open Finset Matrix Module

namespace MathlibExt.InformationTheory.AffineToeplitzFibers

/-- **Number of occupied diagonals.** A matrix with $n$ rows and $m$ columns uses $m+n-1$
diagonals when both dimensions are positive, and no diagonals when either dimension is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks how much randomness the binary family uses. This coordinate
count includes the empty-matrix cases. -/
@[expose] public def slots (m n : ℕ) := if m = 0 ∨ n = 0 then 0 else m + n - 1

/-- **Diagonal index.** For row $i<n$ and column $j<m$, the seed coordinate $i+m-1-j$
is in range. With an empty dimension there is no such pair of indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, specifies constant diagonals. This zero-based address is used here
to share each diagonal across its entries. -/
@[expose] public def diagonalIndex {m n : ℕ} (i : Fin n) (j : Fin m) : Fin (slots m n) :=
  ⟨i.val + (m - 1 - j.val), by
    have := i.isLt; have := j.isLt
    rw [slots, ite_eq_right (by omega)]; omega⟩

/-- **Toeplitz matrix indexed by diagonal data.** For $n$ output rows and $m$ input columns,
entry $(i,j)$ reads the scalar at position $i+(m-1-j)$, with indices starting at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, requires equal values along diagonals. This formula encodes those
values by a single finite vector over the chosen alphabet. -/
@[expose] public def matrix {m n : ℕ} {F : Type*} (d : Fin (slots m n) → F) :
    Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ d (diagonalIndex i j)

/-- **Seed including the shared offset.** For inputs with $m$ coordinates and outputs with
$n$, a seed consists of a vector of diagonal values in $F$ and one offset vector in $F^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3, p. 74, chooses a binary matrix and offset. This parameter type stores no
unused diagonals even when an input or output dimension vanishes. -/
public abbrev Seed (F : Type*) (m n : ℕ) := (Fin (slots m n) → F) × (Fin n → F)

/-- **Affine Toeplitz evaluation.** Over a field, multiply the input column by the matrix
of the diagonal seed and add the offset. Every input tested against this seed uses the same
offset; choosing another offset for the second output would define a different joint law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(1)–(2), p. 74, defines the binary affine action and asks about restricting the
matrix. Here evaluation is over an arbitrary field. -/
@[expose] public def hash {F : Type*} [Field F] {m n : ℕ} (s : Seed F m n) (x : Fin m → F) :=
  (matrix s.1) *ᵥ x + s.2

variable {F : Type*} [Field F] {m n : ℕ}

private theorem onto_diff (x : Fin m → F) (hx : x ≠ 0) :
    Function.Surjective (fun d : Fin (slots m n) → F ↦ matrix d *ᵥ x : _ → Fin n → F) := by
  classical
  let S := univ.filter fun j ↦ x j ≠ 0
  have hs : S.Nonempty := by
    by_contra h; apply hx; funext j; by_contra hj
    exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image id hs
  have hn := (mem_filter.mp hp).2
  let T := Matrix.of fun (i k : Fin n) ↦
    ∑ j, if diagonalIndex i j = diagonalIndex k p then x j else 0
  have diag (i : Fin n) : T i i = x p := by
    have he (j : Fin m) : diagonalIndex i j = diagonalIndex i p ↔ j = p := by
      constructor
      · intro e; apply Fin.ext; have e' := congrArg Fin.val e; dsimp [diagonalIndex] at e'; omega
      · rintro rfl; rfl
    simp [T, he]
  have tri : T.IsLowerTriangular := by
    intro i k hik; change i < k at hik
    change (∑ j, if diagonalIndex i j = diagonalIndex k p then x j else 0) = 0
    apply sum_eq_zero; intro j _; split_ifs with e
    · by_contra h
      have hle : p ≤ j := hmin j (mem_filter.mpr ⟨mem_univ _, h⟩)
      have e' := congrArg Fin.val e; dsimp [diagonalIndex] at e'; omega
    · rfl
  have ht : T.det ≠ 0 := by rw [T.det_of_isLowerTriangular tri]; simp [diag, hn]
  intro y
  obtain ⟨v, hv⟩ :=
    (Matrix.mulVec_surjective_iff_isUnit.mpr ((T.isUnit_iff_isUnit_det).mpr ht.isUnit)) y
  let d (a : Fin (slots m n)) := ∑ k : Fin n, if a = diagonalIndex k p then v k else 0
  refine ⟨d, ?_⟩; rw [← hv]; funext i
  simp only [matrix, Matrix.mulVec, dotProduct, Matrix.of_apply, d, T, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro j _
  split_ifs <;> ring

private def pairs (x y : Fin m → F) (n : ℕ) : Seed F m n →ₗ[F] (Fin n → F) × (Fin n → F) where
  toFun s := (hash s x, hash s y)
  map_add' s t := by
    ext <;> simp [hash, matrix, Matrix.mulVec, dotProduct, add_mul, sum_add_distrib] <;> ring
  map_smul' a s := by ext <;> simp [hash, matrix, Matrix.mulVec, dotProduct, mul_assoc, mul_sum]

private theorem pair_onto {x y : Fin m → F} (hne : x ≠ y) : Function.Surjective (pairs x y n) := by
  rintro ⟨a, b⟩
  obtain ⟨d, hd⟩ := onto_diff (n := n) (y - x) (sub_ne_zero.mpr (Ne.symm hne)) (b - a)
  refine ⟨(d, a - matrix d *ᵥ x), Prod.ext ?_ ?_⟩
  · change matrix d *ᵥ x + (a - matrix d *ᵥ x) = a; abel
  · change matrix d *ᵥ y + (a - matrix d *ᵥ x) = b
    change matrix d *ᵥ (y - x) = _ at hd
    rw [Matrix.mulVec_sub] at hd; linear_combination (norm := abel) hd

private theorem fiber {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    [FiniteDimensional F V] [Fintype F] [Fintype V] [DecidableEq W]
    (L : V →ₗ[F] W) (onto : Function.Surjective L) (w : W) :
    (univ.filter fun v ↦ L v = w).card = Fintype.card F ^ (finrank F V - finrank F W) := by
  classical
  obtain ⟨u, rfl⟩ := onto w
  let e : {v // L v = L u} ≃ L.ker :=
    { toFun := fun v ↦ ⟨v.val - u, by simp [LinearMap.mem_ker, v.property]⟩
      invFun := fun z ↦ ⟨z.val + u, by simp [LinearMap.mem_ker.mp z.property]⟩
      left_inv := by intro v; ext; simp
      right_inv := by intro z; ext; simp }
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    show finrank F L.ker = finrank F V - finrank F W by omega]

/-- **Exact two-output fibers.** For a finite field of order $q$, distinct $m$-symbol inputs
$x,y$ and arbitrary $n$-symbol targets $a,b$, count all diagonal-and-offset seeds sending
$x$ to $a$ and $y$ to $b$. For $n>0$ this is $q^{m-1}$; for $n=0$ it is one. Distinctness
forces $m>0$. With a uniform seed all ordered output pairs therefore have equal probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks for pairwise independence in the binary case. The exact
finite-field counts and dimension boundaries are proved here. -/
public theorem pair_count [Fintype F] [DecidableEq F] {x y : Fin m → F} (hne : x ≠ y)
    (a b : Fin n → F) : (univ.filter fun s : Seed F m n ↦ hash s x = a ∧ hash s y = b).card =
      if n = 0 then 1 else Fintype.card F ^ (m - 1) := by
  have hm : m ≠ 0 := by rintro rfl; exact hne (Subsingleton.elim _ _)
  have h := fiber (pairs x y n) (pair_onto hne) (a, b)
  simp only [pairs, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, finrank_prod,
    finrank_fin_fun] at h
  rw [h]; by_cases hn : n = 0 <;> simp [slots, hn, hm]; congr 1; omega

/-- **Adjacent entries share their seed value.** Moving one row and one column forward
preserves the matrix entry for any rectangular array of diagonal data, including at its corners.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, specifies equality on diagonals. Here this property follows from the
chosen finite indexing. -/
public theorem toeplitz {K : Type*} (d : Fin (slots (m + 1) (n + 1)) → K) (i : Fin n) (j : Fin m) :
    matrix d i.succ j.succ = matrix d i.castSucc j.castSucc := by
  apply congrArg d; apply Fin.ext; dsimp [diagonalIndex]; omega

/-- **Size of the seed and marginal fibers.** Over a $q$-element field and at any fixed
input, exactly $q^D$ seeds attain each prescribed output, among $q^{D+n}$ seeds, where
$D$ counts occupied diagonals. This covers $m=0$: on the unique input only the offset is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks about the size and independence of the binary family. Here its
one-output fibers are counted for all finite fields. -/
public theorem marginal [Fintype F] [DecidableEq F] (x : Fin m → F) (a : Fin n → F) :
    Fintype.card (Seed F m n) = Fintype.card F ^ (slots m n + n) ∧
    (univ.filter fun s : Seed F m n ↦ hash s x = a).card = Fintype.card F ^ slots m n := by
  constructor
  · simp [Seed, pow_add, Fintype.card_prod]
  · let L := (LinearMap.fst F (Fin n → F) (Fin n → F)).comp (pairs x x n)
    have onto : Function.Surjective L := fun b ↦ ⟨(0, b), by
      change matrix (0 : Fin (slots m n) → F) *ᵥ x + b = b; ext; simp [matrix, mulVec, dotProduct]⟩
    have h := fiber L onto a
    change (univ.filter fun s : Seed F m n ↦ hash s x = a).card = _ at h
    simpa [Seed, finrank_prod, finrank_fin_fun] using h

/-- **Distinct seeds give distinct affine functions.** For any field and rectangular sizes,
the output at zero fixes the entire offset. A unit input exposes one column; every occupied
diagonal meets such a column. Thus the seed count counts actual functions, not duplicate labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks for the randomness cost. The faithfulness of the seed
parametrization, including empty arrays, is proved here. -/
public theorem faithful : Function.Injective (@hash F _ m n) := by
  intro s t h
  have hoff : s.2 = t.2 := by simpa [hash] using congrFun h 0
  refine Prod.ext (funext fun a ↦ ?_) hoff
  have ha := a.isLt
  by_cases hmn : m = 0 ∨ n = 0
  · simp [slots, hmn] at ha
  have haa : a.val < m + n - 1 := by simpa only [slots, ite_eq_right hmn] using ha
  have entry (i : Fin n) (j : Fin m) : s.1 (diagonalIndex i j) = t.1 (diagonalIndex i j) := by
    have he := congrFun (congrFun h (Pi.single j 1)) i
    simpa [hash, hoff, Matrix.mulVec_single_one, matrix, Matrix.col] using he
  by_cases hlt : a.val < m
  · let j : Fin m := ⟨m - 1 - a.val, by omega⟩
    let i : Fin n := ⟨0, by omega⟩
    simpa [show diagonalIndex i j = a by apply Fin.ext; dsimp [diagonalIndex, i, j]; omega] using
      entry i j
  · let i : Fin n := ⟨a.val - (m - 1), by omega⟩
    let j : Fin m := ⟨0, by omega⟩
    simpa [show diagonalIndex i j = a by apply Fin.ext; dsimp [diagonalIndex, i, j]; omega] using
      entry i j

private def windowIndex (m n : ℕ) (i : Fin (n + 2)) : Fin (slots (m + 2) (n + 1)) :=
  ⟨m + i.val, by have := i.isLt; simp [slots]; omega⟩

private def windows (F : Type*) [Field F] (m n : ℕ) :
    Seed F (m + 2) (n + 1) →ₗ[F] (Fin (n + 1) → F) × (Fin (n + 2) → F) where
  toFun s := (s.2, s.1 ∘ windowIndex m n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Exact three-output fibers on adjacent unit inputs.** Over a field of order $q$, take
$m+2$ input and $n+1$ output coordinates. Test $0,e_0,e_1$ against targets $a,b,c$.
After subtracting the shared offset $a$, the last $n$ entries of $c-a$ must equal the first
$n$ of $b-a$. Every compatible triple has precisely $q^m$ seeds and every other triple has
none. When $n=0$ the overlap condition is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks only about pairwise independence. Here the additional
compatibility constraint and exact three-row fiber sizes are derived. -/
public theorem triple_count [Fintype F] [DecidableEq F] (m n : ℕ) (a b c : Fin (n + 1) → F) :
    (univ.filter fun s : Seed F (m + 2) (n + 1) ↦ hash s 0 = a ∧ hash s (Pi.single 0 1) = b ∧
      hash s (Pi.single 1 1) = c).card =
    if ∀ i : Fin n, c i.succ - a i.succ = b i.castSucc - a i.castSucc then
      Fintype.card F ^ m else 0 := by
  let W := windows F m n
  let v : Fin (n + 2) → F := Fin.cons (c 0 - a 0) (b - a)
  have split0 (s : Seed F (m + 2) (n + 1)) : hash s 0 = s.2 := by simp [hash]
  have action (s : Seed F (m + 2) (n + 1)) (j : Fin (m + 2)) (i) :
      hash s (Pi.single j 1) i = s.1 (diagonalIndex i j) + s.2 i := by
    simp [hash, matrix, Matrix.col]
  have e0 (i : Fin (n + 1)) : diagonalIndex (m := m + 2) i 0 = windowIndex m n i.succ := by
    apply Fin.ext; dsimp [diagonalIndex, windowIndex]; omega
  have e1 (i : Fin (n + 1)) : diagonalIndex (m := m + 2) i 1 = windowIndex m n i.castSucc := by
    apply Fin.ext; dsimp [diagonalIndex, windowIndex]
    rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]; omega
  have ev (s : Seed F (m + 2) (n + 1)) :
      (hash s 0 = a ∧ hash s (Pi.single 0 1) = b ∧ hash s (Pi.single 1 1) = c) ↔
      W s = (a, v) ∧ ∀ i : Fin n, c i.succ - a i.succ = b i.castSucc - a i.castSucc := by
    rw [split0]; constructor
    · rintro ⟨h, hb, hc⟩
      have B (i) := congrFun hb i; have C (i) := congrFun hc i
      simp only [action, h, e0, e1] at B C
      constructor
      · apply Prod.ext h; funext j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · change s.1 (windowIndex m n 0) = c 0 - a 0; exact eq_sub_of_add_eq (C 0)
        · change s.1 (windowIndex m n i.succ) = b i - a i; exact eq_sub_of_add_eq (B i)
      · intro i; have hh := C i.succ; rw [Fin.castSucc_succ] at hh
        linear_combination B i.castSucc - hh
    · rintro ⟨hw, hh⟩
      have h : s.2 = a := congrArg Prod.fst hw
      have hx (i) : s.1 (windowIndex m n i) = v i := congrFun (congrArg Prod.snd hw) i
      refine ⟨h, funext fun i ↦ ?_, funext (Fin.cases ?_ (fun i ↦ ?_))⟩
      · rw [action, h, e0, hx]; simp [v]
      · rw [action, h, e1, hx]; simp [v]
      · rw [action, h, e1, Fin.castSucc_succ, hx]; simp [v, ← hh]
  simp_rw [ev]; split_ifs with h
  · simp only [h, implies_true, and_true]
    have inj : Function.Injective (windowIndex m n) := fun i j e ↦ Fin.ext (by
      have he := congrArg Fin.val e; dsimp [windowIndex] at he; omega)
    have onto : Function.Surjective W := fun (u, w) ↦ by
      obtain ⟨t, ht⟩ := inj.surjective_comp_right w; exact ⟨(t, u), Prod.ext rfl ht⟩
    rw [fiber W onto, finrank_prod, finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
    congr 1; simp [slots]; omega
  · simp [h]

/-- **Joint point probability under the uniform seed law.** With $m$ input and $n$ output
coordinates over a finite field of order $q$, every prescribed ordered output pair at distinct
inputs has mass $1/q^{2n}$. The quotient is the exact count divided by the full seed count;
for empty output this is one, and for empty input there is no pair of distinct words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks for binary pairwise independence. The normalized finite-field
statement here follows from the simultaneous affine fibers. -/
public theorem joint [Fintype F] [DecidableEq F] {x y : Fin m → F} (hne : x ≠ y) (a b : Fin n → F) :
    ((univ.filter fun s : Seed F m n ↦ hash s x = a ∧ hash s y = b).card : ℚ) /
      Fintype.card (Seed F m n) = 1 / (Fintype.card F : ℚ) ^ (2 * n) := by
  have hm : m ≠ 0 := by rintro rfl; exact hne (Subsingleton.elim _ _)
  rw [(marginal x a).1, pair_count hne]; by_cases hn : n = 0
  · simp [hn, slots]
  · simp only [hn, ite_false, Nat.cast_pow, slots, hm, or_self]
    have hpow : m + n - 1 + n = m - 1 + 2 * n := by omega
    rw [hpow, pow_add]; field_simp

/-- **Exact binary seed length.** Each occupied diagonal and offset bit is independent.
For $m,n>0$ there are $2^{m+2n-1}$ distinct seeds; compared with $mn+n$ bits for a dense
matrix and offset this saves $(m-1)(n-1)$ bits. For $m=0$ there are only $n$ offset bits,
and for $n=0$ none. Natural subtraction is truncated at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.3(2), p. 74, asks for the number of random bits. The length, saving and
degenerate cases are verified here for this precise seed encoding. -/
public theorem binary_bits (m n : ℕ) :
    Fintype.card (Seed (ZMod 2) m n) =
      2 ^ (if m = 0 then n else if n = 0 then 0 else m + 2 * n - 1) ∧
      slots m n + n + (m - 1) * (n - 1) = m * n + n := by
  have hc : Fintype.card (Seed (ZMod 2) m n) = 2 ^ (slots m n + n) := by
    simp [Seed, Fintype.card_prod, ZMod.card, pow_add]
  rw [hc]; constructor
  · congr 1; unfold slots; split_ifs <;> omega
  · cases m <;> cases n <;> simp [slots, Nat.succ_mul, Nat.mul_succ]; omega

end MathlibExt.InformationTheory.AffineToeplitzFibers

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Equality at the binary Plotkin boundary under antipodal closure

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercises 4.13(2) and 4.14, p. 91;
The exercises ask for the q-ary Plotkin-boundary size bound and for attainment in the binary
case. Here signed Hadamard rows attain the binary bound; the reverse characterization assumes
closure under bitwise complement. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.AntipodalHadamardBoundary

open Finset Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private def sign (b : Bool) : ℤ := if b then -1 else 1

/-- **Signed binary word.**
A sign bit chooses between the binary word $x$ itself and its bitwise complement. Complementing
all bits is negation in the signed ($+1,-1$) representation, not addition of a zero word.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercises 4.13(2) and 4.14, p. 91;
The exercises ask about code size at the distance boundary, not about a sign operation. Here a
sign bit selects a word or its complement, the flips corresponding to negation of all sign
coordinates. -/
def toggle (b : Bool) (x : I → Bool) (i : I) : Bool := if b then !(x i) else x i

omit [Fintype I] [DecidableEq I] in
private lemma toggle_false (x : I → Bool) : toggle false x = x := rfl

omit [Fintype I] [DecidableEq I] in
private lemma invol (x : I → Bool) : toggle true (toggle true x) = x := by ext i; simp [toggle]

omit [DecidableEq I] in
private lemma dot (x y : I → Bool) :
    ∑ j, sign (x j) * sign (y j) = Fintype.card I - 2 * (hammingDist x y : ℤ) := by
  have he (b c : Bool) : sign b * sign c = 1 - 2 * (if b ≠ c then (1 : ℤ) else 0) := by
    cases b <;> cases c <;> decide
  simp_rw [he]; rw [sum_sub_distrib, ← mul_sum, hammingDist, card_filter]; push_cast; simp

omit [DecidableEq I] in
private lemma flip_dist (x y : I → Bool) :
    hammingDist x (toggle true y) + hammingDist x y = Fintype.card I := by
  have he : hammingDist x (toggle true y) = #{i | ¬ x i ≠ y i} := by
    unfold hammingDist; congr 1; ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy, toggle]
  rw [he, add_comm]; exact card_filter_add_card_filter_not ..

omit [DecidableEq I] in
private lemma flip_both (x y : I → Bool) :
    hammingDist (toggle true x) (toggle true y) = hammingDist x y := by
  unfold hammingDist; congr 1; ext i; simp [toggle]

/-- **Code from signed rows.**
For a square integer matrix on a finite index set, encode an entry as true exactly when it is
$-1$. Take every row and its complement. For a Hadamard matrix every entry is a sign; this
construction is a finite set, with no linearity requirement.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
the exercise asks for a binary code attaining size 2n at distance n/2. Here rows of a sign
matrix and their negatives are converted into a set of binary words, without assuming linearity.
-/
def signedCode (H : Matrix I I ℤ) : Finset (I → Bool) :=
  univ.image fun z : I × Bool ↦ toggle z.2 (fun j ↦ decide (H z.1 j = -1))

omit [DecidableEq I] in
/-- **Complement closure of the signed code.**
For any square integer matrix, complementing a member of the signed binary row set gives
another member: keep its row label and change its sign. Hadamard orthogonality is not needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
binary attainment is the exercise's goal. Here complement closure follows by switching the sign
of a matrix row, independently of whether the rows are orthogonal. -/
theorem complement_mem (H : Matrix I I ℤ) {x : I → Bool} (hx : x ∈ signedCode H) :
    toggle true x ∈ signedCode H := by
  obtain ⟨⟨i,b⟩, _, rfl⟩ := mem_image.mp hx
  apply mem_image.mpr; refine ⟨(i,!b), mem_univ _, ?_⟩
  cases b <;> simp [toggle_false, invol]

/-- **Classification of signed row distances.**
For an integer Hadamard matrix of order $n$, two encodings of the same row have distance zero
if their signs agree, and $n$ otherwise. Two different rows have twice their binary distance
equal to $n$, regardless of signs. This includes the uncomplemented rows.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
the exercise asks to attain the binary boundary. Here row orthogonality gives exact signed-word
distances: n/2 between distinct rows and either zero or n for the two signs of the same row. -/
theorem row_distance {H : Matrix I I ℤ} (hH : H.IsHadamard) (i k : I) (b c : Bool) :
    let r := fun i j ↦ decide (H i j = -1)
    let d := hammingDist (toggle b (r i)) (toggle c (r k))
    if i = k then d = if b = c then 0 else Fintype.card I else 2*d = Fintype.card I := by
  intro r d
  by_cases h : i = k
  · subst k; simp only [ite_true]
    have hh := flip_dist (r i) (r i)
    cases b <;> cases c <;> simp_all [d, toggle_false, hammingDist_comm]
  · rw [ite_eq_right h]
    have hsign i j : sign (r i j) = H i j := by
      rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with hx | hx <;>
        simp [sign, r, hx]
    have hdot : ∑ j, H i j * H k j = 0 := by
      simpa [Matrix.mul_apply, h] using congr($hH.mul_conjTranspose i k)
    have hbase := dot (r i) (r k)
    simp only [hsign, hdot] at hbase
    have hh := flip_dist (r i) (r k)
    have hh' := flip_dist (r k) (r i)
    rw [hammingDist_comm (r k) (r i), hammingDist_comm (r k) (toggle true (r i))] at hh'
    cases b <;> cases c <;> simp only [d, toggle_false, flip_both] <;> omega

private lemma inject_signed {H : Matrix I I ℤ} (hH : H.IsHadamard) (hn : 0 < Fintype.card I) :
    Function.Injective (fun z : I × Bool ↦ toggle z.2 (fun j ↦ decide (H z.1 j = -1))) := by
  rintro ⟨i,b⟩ ⟨k,c⟩ he
  have hp := row_distance hH i k b c
  dsimp only at he hp
  rw [he, hammingDist_self] at hp
  by_cases h : i = k
  · subst k; by_cases hb : b = c
    · subst c; rfl
    · simp [hb] at hp; omega
  · simp [h] at hp; omega

/-- **Exact size and attained minimum distance.**
For any integer Hadamard matrix of order $n>1$, its signed binary row code has $2n$ words.
The least distance between distinct members is $\lfloor n/2\rfloor$; the distinct-row formula
also gives $2d=n$ for a minimizing pair. No binary linear structure is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercises 4.13(2) and 4.14, p. 91;
The exercises ask for the size bound and binary tightness. Here every given order-n Hadamard
matrix with n>1 yields 2n distinct words with attained least distance n/2; existence of a matrix
at arbitrary n is not assumed. -/
theorem parameters {H : Matrix I I ℤ} (hH : H.IsHadamard) (hn : 1 < Fintype.card I) :
    (signedCode H).card = 2 * Fintype.card I ∧ IsLeast
      {d : ℕ | ∃ x ∈ signedCode H, ∃ y ∈ signedCode H, x ≠ y ∧ hammingDist x y = d}
      (Fintype.card I / 2) := by
  let f (z : I × Bool) := toggle z.2 (fun j ↦ decide (H z.1 j = -1))
  have hf : Function.Injective f := inject_signed hH (by omega)
  have hm z : f z ∈ signedCode H := mem_image_of_mem _ (mem_univ z)
  refine ⟨?_, ?_, ?_⟩
  · change (univ.image f).card = _
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  · obtain ⟨i,k,hik⟩ := Fintype.one_lt_card_iff.mp hn
    refine ⟨f (i,false), hm _, f (k,false), hm _, hf.ne (by simp [hik]), ?_⟩
    have he : 2 * hammingDist (f (i,false)) (f (k,false)) = Fintype.card I := by
      simpa only [ite_eq_right hik] using row_distance hH i k false false
    omega
  · rintro d ⟨x, hx, y, hy, hne, rfl⟩
    obtain ⟨⟨i,b⟩, _, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨k,c⟩, _, rfl⟩ := mem_image.mp hy
    have hp := row_distance hH i k b c
    dsimp only at hp hne ⊢
    split at hp
    · split at hp
      · exact (hne (hammingDist_eq_zero.mp hp)).elim
      · omega
    · omega

omit [DecidableEq I] in
/-- **Forced half-distance away from antipodes.**
In a binary code closed under complementation, assume every distinct pair has distance at least
half the length $n$ (as $2d\ge n$). Any two members that are neither equal nor complements are
then exactly $n/2$ apart: their distances to a word and its complement must sum to $n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercises 4.13(2) and 4.14, p. 91;
The exercises ask about a size bound and binary attainment. Here complement closure forces every
nonantipodal distinct pair to be exactly n/2 apart when all distinct words are at distance at
least n/2. -/
theorem forced_half (C : Finset (I → Bool)) (hc : ∀ x ∈ C, toggle true x ∈ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Fintype.card I ≤ 2 * hammingDist x y)
    {x y : I → Bool} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (hop : x ≠ toggle true y) :
    2 * hammingDist x y = Fintype.card I := by
  have := hd x hx y hy hne; have := hd x hx _ (hc y hy) hop; have := flip_dist x y; omega

/-- **Antipodal equality classification.**
Let $C$ be a complement-closed set of binary words of length $n>1$ with all distinct-pair
distances at least $n/2$. Then $|C|\le2n$, and equality holds exactly when $C$ consists of the
rows and negated rows of some order-$n$ integer Hadamard matrix in the given coordinates.
The statement makes no converse claim for codes without antipodal closure.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercises 4.13(2) and 4.14, p. 91;
The exercises ask for a q-ary size bound and binary examples at equality, not a classification.
Here for n>1 equality among complement-closed binary codes at the half-distance threshold is
equivalent to being the signed rows of a Hadamard matrix. -/
theorem converse (C : Finset (I → Bool)) (hn : 1 < Fintype.card I)
    (hc : ∀ x ∈ C, toggle true x ∈ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Fintype.card I ≤ 2 * hammingDist x y) :
    C.card ≤ 2 * Fintype.card I ∧
      (C.card = 2 * Fintype.card I ↔ ∃ H : Matrix I I ℤ, H.IsHadamard ∧ C = signedCode H) := by
  classical
  let i₀ : I := (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)).some
  let R := C.filter fun x ↦ x i₀ = false
  let e : (I → Bool) ≃ (I → Bool) := ⟨toggle true, toggle true, invol, invol⟩
  have hc' x : toggle true x ∈ C ↔ x ∈ C := ⟨fun h ↦ invol x ▸ hc _ h, hc _⟩
  have hsize : C.card = 2 * R.card := by
    have he : R.card = (C.filter fun x ↦ ¬ x i₀ = false).card := by
      apply card_equiv e; intro x
      simp only [R, mem_filter, e, Equiv.coe_fn_mk, hc']
      cases hx : x i₀ <;> simp [toggle, hx]
    have h := C.card_filter_add_card_filter_not (fun x ↦ x i₀ = false)
    change R.card + _ = C.card at h
    omega
  let A : Matrix R I ℤ := fun x j ↦ sign (x.val j)
  have hn' : (Fintype.card I : ℤ) ≠ 0 := by omega
  have hgram (x y : R) : ∑ j, A x j * A y j = if x = y then (Fintype.card I : ℤ) else 0 := by
    change (∑ j, sign (x.val j) * sign (y.val j)) = _
    rw [dot]; split
    · rename_i h; subst y; simp
    · rename_i h
      have hx := mem_filter.mp x.prop
      have hy := mem_filter.mp y.prop
      have hop : x.val ≠ toggle true y.val := fun eq ↦ by
        have hh := congrFun eq i₀
        simp [toggle, hx.2, hy.2] at hh
      have hh := forced_half C hc hd hx.1 hy.1 (Subtype.val_injective.ne h) hop
      omega
  have hm : A * Aᵀ = (Fintype.card I : ℤ) • (1 : Matrix R R ℤ) := by
    ext x y; rw [Matrix.mul_apply]; change ∑ j, A x j * A y j = _
    rw [hgram]; by_cases h : x = y <;> simp [h]
  have hr := (Matrix.rank_mul_le_left A Aᵀ).trans A.rank_le_card_width
  rw [hm, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn'),
    Matrix.rank_one, Fintype.card_coe] at hr
  refine ⟨by omega, ⟨?_, ?_⟩⟩
  · intro heq
    let f : I ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; omega)
    let H : Matrix I I ℤ := fun i j ↦ A (f i) j
    have hentry i j : H i j ∈ unitary ℤ := by
      apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      change sign _ = _ ∨ sign _ = _
      unfold sign; split <;> simp
    have hH : H.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose hentry (by
      ext i k; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      change ∑ j, A (f i) j * A (f k) j = _
      rw [hgram]; by_cases h : i = k <;> simp [h]) (IsRegular.of_ne_zero hn')
    refine ⟨H, hH, ?_⟩
    have hrow i : (fun j ↦ decide (H i j = -1)) = (f i).val := by
      ext j; change decide (sign _ = -1) = _; cases (f i).val j <;> simp [sign]
    ext x
    rw [signedCode, mem_image]; simp_rw [hrow]
    constructor
    · intro hx
      cases h₀ : x i₀ with
      | false =>
        obtain ⟨i, hi⟩ := f.surjective ⟨x, mem_filter.mpr ⟨hx,h₀⟩⟩
        exact ⟨(i,false), mem_univ _, by simp [hi, toggle_false]⟩
      | true =>
        have hy : toggle true x ∈ R := mem_filter.mpr ⟨hc x hx, by simp [toggle, h₀]⟩
        obtain ⟨i, hi⟩ := f.surjective ⟨_, hy⟩
        exact ⟨(i,true), mem_univ _, by simp [hi, invol]⟩
    · rintro ⟨⟨i,b⟩, _, rfl⟩
      have hx := (mem_filter.mp (f i).prop).1
      cases b <;> first | exact hx | exact hc _ hx
  · rintro ⟨H,hH,rfl⟩; exact (parameters hH hn).1

open scoped Kronecker

/-- **Sylvester matrices on power-of-two lengths.**
Starting at the order-one sign matrix, tensor with the two-by-two sign matrix whose only
negative entry is in the last row and last column. Reindex the product to obtain an explicit
square integer matrix on $2^k$ ordinary coordinates at every natural depth $k$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
the exercise asks for binary examples attaining the size bound. Here an explicit sign-matrix
family is defined at powers of two by iterating the two-by-two Sylvester construction. -/
def sylvester : (k : ℕ) → Matrix (Fin (2^k)) (Fin (2^k)) ℤ
  | 0 => fun _ _ ↦ 1
  | k+1 =>
    let e := finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)
    let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    Matrix.reindex e e (sylvester k ⊗ₖ B)

/-- **An unconditional infinite family of sharp binary codes.**
At every natural depth $k$ the Sylvester matrix of order $2^k$ is Hadamard. At positive depth
the signed-row construction therefore gives length $2^k$, cardinality $2^{k+1}$, and minimum
distance $2^k/2$ by the signed-row parameter theorem.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
the exercise asks to witness binary tightness. Here the recursively constructed Sylvester matrix
is proved Hadamard at each depth, giving an infinite family without an assumption about other
matrix orders. -/
theorem sylvester_hadamard (k : ℕ) : (sylvester k).IsHadamard := by
  induction k with
  | zero =>
    constructor
    · intro i j; exact one_mem _
    · decide +kernel
    · decide +kernel
  | succ k ih =>
    let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    have hB : B.IsHadamard := by
      constructor
      · intro i j; apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr; dsimp [B]; split <;> simp
      · dsimp [B]; decide +kernel
      · dsimp [B]; decide +kernel
    exact (ih.kronecker hB).reindex _ _

/-- **Parameters at every positive Sylvester depth.**
For each $k\ge0$, at depth $k+1$ the binary signed-row code has length $2^{k+1}$, size
$2^{k+2}$ and least distance $2^k$. In particular the half-length threshold is actually attained
for every length in this infinite family.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
the exercise asks for a distance-n/2 code with 2n words. Here positive recursion depth k+1 gives
the exact triple of length 2^(k+1), size 2^(k+2) and distance 2^k. -/
theorem power_two_codes (k : ℕ) : let C := signedCode (sylvester (k+1))
    C.card = 2 ^ (k+2) ∧ IsLeast {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d}
      (2^k) := by
  have hn : 1 < Fintype.card (Fin (2^(k+1))) := by simp
  have h := parameters (sylvester_hadamard (k+1)) hn
  simpa [Fintype.card_fin, pow_succ, Nat.mul_comm 2] using h

end MathlibExt.Combinatorics.Coding.AntipodalHadamardBoundary

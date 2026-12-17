/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial residue codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(1), pp. 109–110. The exercise defines a
finite-field residue code with m<k≤n and asks for its rate and symbol-distance bound. Here the
distance argument works over arbitrary fields, and the finite-field size and rate calculation
permits k≤nm.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.PolynomialResidueCode
open Polynomial Finset Real
variable {F : Type*} [Field F] {n k m : ℕ}

/-- **Polynomial residue encoder.** A message $u\in F^k$ specifies the coefficients of a
polynomial $f$ of degree below $k$. Coordinate $i$ records the first $m$ coefficients of its
Euclidean remainder modulo $E_i$. These determine the remainder when $\deg E_i=m$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(1), pp. 109–110. The book defines symbols by
taking polynomial remainders and labeling the possible remainders over a finite field. Here
each symbol is represented by its m coefficients, without needing a field structure on the
block alphabet. -/
noncomputable def encode (m : ℕ) (E : Fin n → F[X]) (u : Fin k → F) (i : Fin n) (j : Fin m) : F :=
  (((degreeLTEquiv F k).symm u : F[X]) % E i).coeff j

private lemma agree_iff {E : Fin n → F[X]} (i : Fin n) (hm : 0 < m) (hE : (E i).natDegree = m)
    (u v : Fin k → F) : encode m E u i = encode m E v i ↔
      E i ∣ (((degreeLTEquiv F k).symm u : F[X]) - ((degreeLTEquiv F k).symm v : F[X])) := by
  let f (a : Fin k → F) : F[X] := (degreeLTEquiv F k).symm a
  have hne : E i ≠ 0 := by intro h; simp [h] at hE; omega
  have hb a : f a % E i ∈ degreeLT F m := mem_degreeLT.mpr (by
    rw [← hE, ← degree_eq_natDegree hne]; exact degree_mod_lt _ hne)
  have he (a) : encode m E a i = degreeLTEquiv F m ⟨f a % E i, hb a⟩ := rfl
  rw [he, he, (degreeLTEquiv F m).injective.eq_iff, Subtype.mk.injEq,
    ← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, sub_eq_zero]

private lemma agree_mul_lt [DecidableEq F] (E : Fin n → F[X]) (hm : 0 < m)
    (hE : ∀ i, (E i).natDegree = m) (hcop : Pairwise fun i j ↦ IsCoprime (E i) (E j))
    {u v : Fin k → F} (huv : u ≠ v) :
    #{i | encode m E u i = encode m E v i} * m < k := by
  let S := univ.filter fun i ↦ encode m E u i = encode m E v i
  let f := (degreeLTEquiv F k).symm u
  let g := (degreeLTEquiv F k).symm v
  have hn : (f : F[X]) - g ≠ 0 := sub_ne_zero.mpr fun h ↦
    huv ((degreeLTEquiv F k).symm.injective (Subtype.ext h))
  have hdvd : (∏ i ∈ S, E i) ∣ ((f : F[X]) - g) := prod_dvd_of_coprime (hcop.set_pairwise S)
    fun i hi ↦ (agree_iff i hm (hE i) u v).mp (mem_filter.mp hi).2
  have hne i : E i ≠ 0 := by intro h; have h' := hE i; simp [h] at h'; omega
  have hprod : (∏ i ∈ S, E i).natDegree = S.card * m := by
    rw [natDegree_prod _ _ (fun i _ ↦ hne i)]; simp [hE]
  have hdeg : ((f : F[X]) - g).natDegree < k := by
    have h := mem_degreeLT.mp ((degreeLT F k).sub_mem f.prop g.prop)
    rw [degree_eq_natDegree hn] at h; exact_mod_cast h
  exact hprod ▸ (natDegree_le_of_dvd hdvd hn).trans_lt hdeg

/-- **Distance bound.** Over a field $F$, pairwise coprime moduli of degree $m>0$ give distinct
messages symbol distance at least $\max\{n-\lfloor(k-1)/m\rfloor,0\}$. Distance counts differing
remainders, not differing scalar coefficients. Neither finiteness of $F$ nor monicity is needed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(1), pp. 109–110, for finite fields and $m<k\le
n$. The separation estimate here also holds over arbitrary fields and without this restriction
on $k$. -/
theorem distance_bound [DecidableEq F] (E : Fin n → F[X]) (hm : 0 < m)
    (hE : ∀ i, (E i).natDegree = m)
    (hcop : Pairwise fun i j ↦ IsCoprime (E i) (E j)) {u v : Fin k → F} (huv : u ≠ v) :
    n - (k-1)/m ≤ hammingDist (encode m E u) (encode m E v) := by
  have h := agree_mul_lt E hm hE hcop huv
  have ha : #{i | encode m E u i = encode m E v i} ≤ (k - 1) / m :=
    (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hsum := univ.card_filter_add_card_filter_not (fun i ↦ encode m E u i = encode m E v i)
  change #{i | encode m E u i = encode m E v i} + hammingDist (encode m E u) (encode m E v) =
    _ at hsum
  simp only [card_univ, Fintype.card_fin] at hsum; omega

/-- **Size and rate.** Let the moduli be pairwise coprime of degree $m>0$. For $k\le nm$ the
encoder is injective. Over a field of size $q$ its image has $q^k$ words, so its rate, measured
per symbol of the alphabet $F^m$, is $k/(nm)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(1), pp. 109–110 (size and rate, extended to
$k\le nm$). -/
theorem size_and_rate [Fintype F] [DecidableEq F] (E : Fin n → F[X]) (hm : 0 < m)
    (hE : ∀ i, (E i).natDegree = m) (hcop : Pairwise fun i j ↦ IsCoprime (E i) (E j))
    (hk : k ≤ n * m) :
    let C := univ.image (encode m E (k := k))
    Function.Injective (encode m E (k := k)) ∧ C.card = Fintype.card F ^ k ∧
      logb (Fintype.card (Fin m → F)) C.card / n = (k : ℝ) / (n*m) := by
  have hi : Function.Injective (encode m E (k := k)) := by
    intro u v h
    by_contra hne
    have h' := agree_mul_lt E hm hE hcop hne
    have hn : n*m < k := by simpa [h] using h'
    exact hk.not_gt hn
  have hcard : (univ.image (encode m E (k := k))).card = Fintype.card F ^ k := by
    rw [card_image_of_injective _ hi]; simp
  refine ⟨hi, hcard, ?_⟩
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, logb, log_pow, log_pow]
  have hl : log (Fintype.card F) ≠ 0 := (log_pos (by exact_mod_cast Fintype.one_lt_card)).ne'
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

end MathlibExt.Combinatorics.Coding.PolynomialResidueCode

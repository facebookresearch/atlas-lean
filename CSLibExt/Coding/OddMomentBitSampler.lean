/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Sampling independent bits from odd powers of binary field elements

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter
k-wise-independent bit sampler using the BCH redundancy bound; here odd-power coordinates give
exact fibres with sm seed bits at strength 2s and sm+1 at strength 2s+1. -/

@[expose] public section

namespace Cslib.CodingTheory.OddMomentSampler

open Module LinearMap Matrix Finset

local notation "B" => ZMod 2
variable {E : Type*} [Field E] [Algebra B E] {m s h n : ℕ}

/-- **Odd-power binary feature vector.**
Let $E$ be a field with a binary linear coordinate bijection $\phi:E\simeq\mathbb F_2^m$.
Given a natural $s$ and a field label $x$, concatenate the binary coordinates of
$x,x^3,\ldots,x^{2s-1}$ (the list is empty for $s=0$). The dot product of this vector with a
uniform $sm$-bit seed evaluates a uniform binary linear functional on the features.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter
k-wise-independent bit sampler using the BCH redundancy bound; here x,x³,…,x^(2s−1) are expanded
in an m-dimensional binary coordinate basis to define the features. -/
def feature (φ : E ≃ₗ[B] (Fin m → B)) (s : ℕ) (x : E) (p : Fin s × Fin m) : B :=
  φ (x ^ (2 * p.1.val + 1)) p.2

/-- **Evaluate the same seeded functional at every label.**
Given a binary coordinate bijection $\phi$ of a field $E$ of dimension $m$, use $s$ blocks of
$m$ seed bits as the coefficients of a binary linear functional on the odd-power features.
At label $x\in E$, return that functional plus a common shift bit $b$. Setting $b=0$ gives the
even-strength sampler; drawing $b$ independently gives its odd-strength extension.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter
k-wise-independent bit sampler using the BCH redundancy bound; here the same seeded binary
functional is used at all labels; the odd-strength variant adds one shared independent fair bit.
-/
def sample (φ : E ≃ₗ[B] (Fin m → B)) (z : Fin s × Fin m → B) (b : B) (x : E) : B :=
  b + feature φ s x ⬝ᵥ z

-- A binary relation among feature rows forces all positive moments through exponent 2s to vanish.
private lemma all_powers (φ : E ≃ₗ[B] (Fin m → B)) (x : Fin h → E) (c : Fin h → B)
    (rel : ∑ i, c i • feature φ s (x i) = 0) {d : ℕ} (hd : 0 < d) (hds : d ≤ 2 * s) :
    ∑ i, algebraMap B E (c i) * x i ^ d = 0 := by
  have hodd (j : Fin s) : ∑ i, algebraMap B E (c i) * x i ^ (2 * j.val + 1) = 0 := by
    apply φ.injective
    rw [map_zero]
    funext l
    have he := congrFun rel (j, l)
    simp only [Finset.sum_apply, Pi.smul_apply, feature, Pi.zero_apply] at he
    simp only [← Algebra.smul_def, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    exact he
  have hb (b : B) : algebraMap B E b ^ 2 = algebraMap B E b := by
    rw [← map_pow, show b ^ 2 = b from (by decide : ∀ z : B, z ^ 2 = z) b]
  have : CharP E 2 := (Algebra.charP_iff B E 2).mp (ZMod.charP 2)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases even : d % 2 = 0
    · have he := congrArg (frobenius E 2) (ih (d / 2) (by omega) (by omega) (by omega))
      rw [map_zero, map_sum] at he
      simpa only [_root_.frobenius_def, mul_pow, hb, ← pow_mul,
        show d / 2 * 2 = d by omega] using he
    · have ho := hodd ⟨d / 2, by omega⟩
      simpa only [show 2 * (d / 2) + 1 = d by omega] using ho

private lemma eval_count {I : Type*} [Fintype I] (A : Matrix (Fin h) I B)
    (ha : LinearIndependent B A.row) (b : Fin h → B) :
    h ≤ Fintype.card I ∧ Nat.card {z : I → B // A *ᵥ z = b} = 2 ^ (Fintype.card I - h) := by
  classical
  let L := A.mulVecLin
  have hsur : Function.Surjective L := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (A.rank_eq_finrank_span_row.trans (finrank_span_eq_card ha))
  obtain ⟨z₀, hz₀⟩ := hsur b
  have hd := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_fin_fun, finrank_pi] at hd
  have he : {z : I → B // A *ᵥ z = b} ≃ L.ker := by
    subst b
    exact L.toAddMonoidHom.fiberEquivKer z₀
  refine ⟨by omega, ?_⟩
  rw [Nat.card_congr he, Module.natCard_eq_pow_finrank (K := B), Nat.card_zmod]
  congr 1; omega

/-- **Exact joint uniformity at even strength.**
Fix binary linear coordinates $\phi$ of dimension $m$ on a field $E$. Label $n$ positions
injectively by nonzero elements of $E$ (so $n\le 2^m-1$). Use one common uniform binary seed on
$s$ blocks of $m$ bits; at each position output its dot product with the odd-power features.
For every ordered selection of $h\le2s$ distinct positions and every target bit vector, the
number of seeds yielding that target is exactly $2^{sm-h}$. The seed length satisfies $h\le sm$,
so the exponent is nonnegative and every pattern has probability $2^{-h}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter
k-wise-independent bit sampler using the BCH redundancy bound; here any h≤2s distinct nonzero
labels and any h-bit pattern have exactly 2^(sm−h) seeds, hence probability 2^(−h). -/
theorem even_fibers (φ : E ≃ₗ[B] (Fin m → B)) (labels : Fin n ↪ Eˣ) (sel : Fin h ↪ Fin n)
    (hs : h ≤ 2 * s) (b : Fin h → B) :
    h ≤ s * m ∧ Nat.card {z : Fin s × Fin m → B //
      (fun i ↦ sample φ z 0 (labels (sel i))) = b} = 2 ^ (s * m - h) := by
  let x (i : Fin h) : E := labels (sel i)
  let A : Matrix (Fin h) (Fin s × Fin m) B := fun i ↦ feature φ s (x i)
  have hi : LinearIndependent B A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hzero := eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (Units.val_injective.comp (labels.injective.comp sel.injective)) (v := fun l ↦
        algebraMap B E (c l) * x l) (fun j : Fin h ↦ by
          have hy := all_powers φ x c hc (d := j.val + 1) (by omega) (by omega)
          change ∑ l, (algebraMap B E (c l) * x l) * x l ^ j.val = 0
          simpa only [pow_succ', ← mul_assoc] using hy)
    have hv := congrFun hzero i
    change algebraMap B E (c i) * x i = 0 at hv
    exact (algebraMap B E).injective ((mul_eq_zero.mp hv).resolve_right (labels (sel i)).ne_zero
      |>.trans (map_zero _).symm)
  simp only [sample, zero_add]
  change h ≤ s * m ∧ Nat.card {z // A *ᵥ z = b} = _
  simpa only [Fintype.card_prod, Fintype.card_fin] using eval_count A hi b

/-- **A common fair bit raises the strength by one.**
Fix a field $E$ with $m$ binary linear coordinates $\phi$. For $s\ge0$, any $n$ distinct labels
in $E$, now including zero if desired, may be sampled with $sm+1$ independent seed bits. Index
the seed by an optional feature coordinate: `none` holds a shared fair bit and `some` holds one
of the $sm$ ordinary bits. Prepending a constant one to every feature vector adds the shared
bit to every output. Every assignment on $h\le2s+1$ distinct positions has exactly
$2^{sm+1-h}$ preimages, hence probability $2^{-h}$. Here $h\le sm+1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.11(4)–(5), p. 105, and Exercise 5.15, p. 107; the former asks for the
parity-augmented BCH bound, the latter for a sampling construction; here a shared fair bit gives
exactly 2^(sm+1−h) seeds per h-bit pattern for h≤2s+1; distinct labels may now include zero. -/
theorem odd_fibers (φ : E ≃ₗ[B] (Fin m → B)) (labels : Fin n ↪ E) (sel : Fin h ↪ Fin n)
    (hs : h ≤ 2 * s + 1) (b : Fin h → B) :
    h ≤ s * m + 1 ∧ Nat.card {z : Option (Fin s × Fin m) → B //
      (fun i ↦ sample φ (z ∘ some) (z none) (labels (sel i))) = b} = 2 ^ (s * m + 1 - h) := by
  let row (i : Fin h) (j : Option (Fin s × Fin m)) := j.elim 1 (feature φ s (labels (sel i)))
  let x := labels ∘ sel
  have hi : LinearIndependent B row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hr : ∑ l, c l • feature φ s (x l) = 0 := by
      funext j
      simpa only [row, Finset.sum_apply, Pi.smul_apply, Option.elim_some, Pi.zero_apply, x,
        Function.comp_apply] using congrFun hc (some j)
    have hz : ∑ l, c l = 0 := by
      simpa only [row, Finset.sum_apply, Pi.smul_apply, Option.elim_none, smul_eq_mul, mul_one,
        Pi.zero_apply] using congrFun hc none
    have hzero := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (labels.injective.comp sel.injective)
      (v := fun l ↦ algebraMap B E (c l)) (fun j : Fin h ↦ by
        by_cases hj : j.val = 0
        · simp only [hj, pow_zero, mul_one, ← map_sum, hz, map_zero]
        · exact all_powers φ x c hr (by omega) (by omega))
    exact (algebraMap B E).injective ((congrFun hzero i).trans (map_zero _).symm)
  have unpack (z : Option (Fin s × Fin m) → B) (i : Fin h) :
      sample φ (z ∘ some) (z none) (labels (sel i)) = (Matrix.of row *ᵥ z) i := by
    change _ = ∑ j, row i j * z j
    rw [Fintype.sum_option]; simp [row, sample, dotProduct]
  simp_rw [unpack]
  simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using
    eval_count (Matrix.of row) hi b

/-- **Finite field size for the nonzero label set.**
For any positive output length $n$, a field of order $2^m$ has at least $n$ nonzero labels
exactly when $m\ge\lceil\log_2(n+1)\rceil$. At that least integer degree there exists a
binary linear coordinate bijection and an injective assignment of $n$ nonzero labels, as
needed for the even-strength sampler. The natural difference $2^m-1$ counts the nonzero
field elements, with $2^m\ge1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.15, p. 107; the exercise asks for the binary seed length as a function of
output length and independence order; here n>0 nonzero field labels require exactly
m≥⌈log₂(n+1)⌉, and coordinates and labels exist at that least degree. -/
theorem rounded_labels (n : ℕ) (hn : 0 < n) :
    let m := Nat.clog 2 (n + 1)
    let E := GaloisField 2 m
    (∀ d : ℕ, n ≤ 2 ^ d - 1 ↔ m ≤ d) ∧
      Nonempty (E ≃ₗ[B] (Fin m → B)) ∧ Nonempty (Fin n ↪ Eˣ) := by
  intro m E
  have hm : 0 < m := Nat.clog_pos (by decide) (by omega)
  have hnq : n + 1 ≤ 2 ^ m := Nat.le_pow_clog (b := 2) (by decide) (n + 1)
  refine ⟨fun d ↦ ?_, ⟨(finBasisOfFinrankEq B E (GaloisField.finrank 2 hm.ne')).equivFun⟩, ?_⟩
  · rw [Nat.clog_le_iff_le_pow (by decide)]; omega
  · let := Fintype.ofFinite Eˣ
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_units, GaloisField.card 2 m hm.ne']
    omega

end Cslib.CodingTheory.OddMomentSampler

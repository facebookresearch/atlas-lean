/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Odd moment syndromes and one-bit parity augmentation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(2),(4), p. 105, asks for improved dimension of
the full-length RS subfield subcode and an even-distance global-parity variant. Here odd-moment
kernels are treated directly, without proving equality to that RS-defined code.
-/

@[expose] public section

namespace Cslib.CodingTheory.BCHMoment

open Finset Module Matrix LinearCode

local notation "B" => ZMod 2
variable {E : Type*} [Field E] [Algebra B E] {n : ℕ}

/-- **Binary moment evaluated in an extension field.**
Let $E$ be an extension of the binary field and assign a nonzero label $a_i\in E$ to each of
$n$ coordinates. At natural exponent $j$ the syndrome of a binary word $c$ is the sum of
$a_i^j$ over its nonzero positions, equivalently $\sum_i c_i a_i^j$ with each bit embedded in
$E$. It is a binary linear map, without a distinctness requirement on the labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(2), p. 105, hints that some of the full-length
binary BCH parity checks are redundant. Here individual moments are defined for any list of nonzero
labels, not necessarily distinct or exhaustive. -/
def moment (a : Fin n → Eˣ) (j : ℕ) : (Fin n → B) →ₗ[B] E :=
  ∑ i, (LinearMap.proj (R := B) (φ := fun _ : Fin n ↦ B) i).smulRight ((a i : E) ^ j)

private lemma moment_support (a : Fin n → Eˣ) (j : ℕ) (c : Fin n → B) :
    moment a j c = ∑ i ∈ univ.filter (fun i ↦ c i ≠ 0), (a i : E) ^ j := by
  rw [moment, LinearMap.sum_apply, sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ b : B, b = 0 ∨ b = 1 by decide) (c i) with h | h <;>
    simp [LinearMap.smulRight_apply, h]

/-- **Doubling the exponent squares the binary syndrome.**
For nonzero labels $a_i$ in any extension of the binary field, any length-$n$ binary word $c$,
and any natural $j$, the moment of exponent $2j$ is the square in the extension field of the
moment of exponent $j$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(2), p. 105, asks for the better dimension bound
and hints at binary redundancy. The exponent-doubling identity is proved here for arbitrary
nonzero labels in a binary extension. -/
theorem moment_double (a : Fin n → Eˣ) (j : ℕ) (c : Fin n → B) :
    moment a (2 * j) c = moment a j c ^ 2 := by
  have : CharP E 2 := (Algebra.charP_iff B E 2).mp (ZMod.charP 2)
  rw [moment_support, moment_support, ← frobenius_def, map_sum]
  simp only [frobenius_def, ← pow_mul, mul_comm j 2]

/-- **Odd-check binary BCH moment code.**
Given $n$ nonzero labels $a_i$ in an extension field of the binary field and a natural
designed distance $d$, send a binary word to its extension-valued syndromes at exponents
$1,3,\ldots<d$. The code is the kernel of this tuple of $\lfloor d/2\rfloor$ linear checks.
This is a moment-check presentation, not a definition by intersection with a Reed–Solomon code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(2), p. 105, concerns the full-length RS
subfield subcode. The kernel using only odd moments is the presentation defined here and is not
identified here with that subfield subcode. -/
def oddCode (a : Fin n → Eˣ) (d : ℕ) : LinearCode B (Fin n) :=
  (LinearMap.pi fun j : Fin (d / 2) ↦ moment a (2 * j.val + 1)).ker

/-- **All positive moment checks follow from the odd ones.**
For any list of $n$ nonzero labels $a_i$ in a binary extension field, a binary word $c$ is in
the odd-check code of natural designed distance $d$ precisely when its syndrome vanishes at
every positive exponent less than $d$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(2), p. 105, hints at redundant parity checks.
Their reduction to positive odd exponents below $d$ is proved here for the more general label
lists. -/
theorem mem_oddCode_iff (a : Fin n → Eˣ) (d : ℕ) (c : Fin n → B) :
    c ∈ oddCode a d ↔ ∀ j, 0 < j → j < d → moment a j c = 0 := by
  constructor
  · intro hc j
    change (fun i : Fin (d / 2) ↦ moment a (2 * i.val + 1) c) = 0 at hc
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hjd
      by_cases h : j % 2 = 0
      · rw [show j = 2 * (j / 2) by omega, moment_double,
          ih (j / 2) (by omega) (by omega) (by omega)]
        simp
      · have hodd := congrFun hc ⟨j / 2, by omega⟩
        change moment a (2 * (j / 2) + 1) c = 0 at hodd
        rwa [show 2 * (j / 2) + 1 = j by omega] at hodd
  · intro hc
    apply LinearMap.mem_ker.mpr
    funext i
    exact hc (2 * i.val + 1) (by omega) (by have := i.isLt; omega)

private lemma distance_bound (a : Fin n → Eˣ) (ha : Function.Injective a) (d : ℕ) :
    (d : ℕ∞) ≤ (oddCode a d).minDist := by
  rw [minDist_eq_minWeight, le_minWeight_iff]
  intro c hc hn
  suffices d ≤ hammingNorm c by exact_mod_cast this
  by_contra! hsmall
  let S := univ.filter (fun i ↦ c i ≠ 0)
  let e := (S.orderIsoOfFin rfl).toEquiv
  let x (l : Fin S.card) : E := a (e l)
  have hinj : Function.Injective x :=
    Units.val_injective.comp (ha.comp (Subtype.val_injective.comp e.injective))
  have hz : x = 0 := eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun j ↦ by
    have hj : j.val + 1 < d := by change S.card < d at hsmall; omega
    have h := (mem_oddCode_iff a d c).mp hc (j.val + 1) (by omega) hj
    rw [moment_support, ← sum_coe_sort S] at h
    calc (∑ l, x l * x l ^ j.val) = ∑ l, x l ^ (j.val + 1) := by simp [pow_succ']
         _ = ∑ l : S, (a l.val : E) ^ (j.val + 1) :=
           Equiv.sum_comp e (fun l : S ↦ (a l.val : E) ^ (j.val + 1))
         _ = 0 := h
  have hpos : 0 < S.card := hammingNorm_pos_iff.mpr hn
  exact (a (e ⟨0, hpos⟩)).ne_zero (congrFun hz ⟨0, hpos⟩)

private lemma codim_bound {V : Type*} [AddCommGroup V] [Module B V] [Module.Finite B V]
    (L : (Fin n → B) →ₗ[B] V) : n ≤ finrank B L.ker + finrank B V := by
  have h := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at h
  have := L.range.finrank_le
  omega

/-- **Dimension and distance from odd BCH moments.**
For $n$ distinct nonzero labels in a degree-$m$ extension of the binary field, impose the
odd checks with exponents below a natural cutoff $d$. Each nonzero codeword then has weight
at least $d$, while the binary codimension is at most $m\lfloor d/2\rfloor$. With the usual
infinite distance for a code with fewer than two words, the distance bound also holds there.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1)–(2), p. 105, asks for distance and dimension
bounds for the length-$2^m-1$ BCH subfield subcode. Here the analogous bounds are proved for
moment kernels at any distinct nonzero labels in a degree-$m$ binary extension.
-/
theorem oddCode_parameters [FiniteDimensional B E] (a : Fin n → Eˣ) (ha : Function.Injective a)
    (d : ℕ) : (d : ℕ∞) ≤ (oddCode a d).minDist ∧
      n ≤ finrank B (oddCode a d) + finrank B E * (d / 2) := by
  refine ⟨distance_bound a ha d, ?_⟩
  have h := codim_bound (LinearMap.pi fun j : Fin (d / 2) ↦ moment a (2 * j.val + 1))
  change n ≤ finrank B (oddCode a d) + finrank B (Fin (d / 2) → E) at h
  simpa only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_comm (d / 2)] using h

private def parity (n : ℕ) : (Fin n → B) →ₗ[B] B := ∑ i, LinearMap.proj i

/-- **Even designed distance with one binary parity bit.**
Use $n$ distinct nonzero labels in a degree-$m$ binary extension. For a natural $s$, retain
the first $s$ positive odd moment checks and require the binary sum of all coordinates to
vanish. The resulting code has distance bounded below by $2s+2$; its binary codimension is
at most $ms+1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(4), p. 105, asks for even distance $d$ by a
global parity condition on a BCH code. Here the corresponding estimates (distance at least
$2s+2$, codimension at most $ms+1$, the source’s bounds at $n=2^m-1$) are proved directly for
moment checks at arbitrary distinct nonzero labels. -/
theorem even_parameters [FiniteDimensional B E] (a : Fin n → Eˣ) (ha : Function.Injective a)
    (s : ℕ) :
    let C := oddCode a (2 * s + 1) ⊓ (∑ i : Fin n, LinearMap.proj (R := B) (φ := fun _ ↦ B) i).ker
    ((2 * s + 2 : ℕ) : ℕ∞) ≤ C.minDist ∧ n ≤ finrank B C + finrank B E * s + 1 := by
  intro C
  let L := LinearMap.pi fun j : Fin ((2 * s + 1) / 2) ↦ moment a (2 * j.val + 1)
  have hker : (L.prod (parity n)).ker = C := LinearMap.ker_prod _ _
  have hdim := codim_bound (L.prod (parity n))
  rw [hker, finrank_prod, finrank_pi_fintype, finrank_self] at hdim
  constructor
  · rw [minDist_eq_minWeight, le_minWeight_iff]
    intro c hc hn
    have h := distance_bound a ha (2 * s + 1)
    rw [minDist_eq_minWeight, le_minWeight_iff] at h
    have hw : 2 * s + 1 ≤ hammingNorm c := by exact_mod_cast h c hc.1 hn
    have hpari : (∑ i, c i) = 0 := by
      have hp := LinearMap.mem_ker.mp hc.2
      rwa [LinearMap.sum_apply] at hp
    have hcnum : (∑ i, c i) = (hammingNorm c : B) := by
      rw [hammingNorm, card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      exact (show ∀ b : B, b = ((if b ≠ 0 then 1 else 0 : ℕ) : B) by decide) _
    have heven := (ZMod.natCast_eq_zero_iff _ 2).mp (hcnum ▸ hpari)
    exact_mod_cast (show 2 * s + 2 ≤ hammingNorm c by omega)
  · have half : (2 * s + 1) / 2 = s := by omega
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, half,
      Nat.mul_comm s, Nat.add_assoc] using hdim

end Cslib.CodingTheory.BCHMoment

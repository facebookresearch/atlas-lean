/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Distance amplification by all ordered tuples

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(4)–(5), p. 48, asks for existence of two codes
with amplified distance, the second for odd arity. Here explicit ordered-tuple and parity maps
give pairwise as well as code-level formulas.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.TupleDistanceAmplification

open Finset Module LinearCode

variable {n m d : ℕ} {A : Type*}

/-- **Full-tuple encoder.**
For a word of length $n$ on any alphabet and any natural $m$, the symbol at ordered tuple $u$
is the $m$-tuple of letters read at $u(0),\ldots,u(m-1)$. Indices may repeat. There are $n^m$
output positions and, on an alphabet of size $q$, $q^m$ possible output symbols.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(4), p. 48, asks for the parameters at $m\ge1$.
Reading every ordered tuple with repetition is the construction used here, also defined at zero
arity. -/
def tuple (m : ℕ) (x : Fin n → A) (u : Fin m → Fin n) : Fin m → A := x ∘ u

private lemma tuple_inj (hm : 0 < m) : Function.Injective (tuple (n := n) (A := A) m) := by
  intro x y h
  funext i
  exact congrFun (congrFun h (fun _ ↦ i)) ⟨0, hm⟩

/-- **Pairwise distance of full tuples.**
For any two length-$n$ words over an alphabet with decidable equality, let $h$ count their
differing positions and put $a=\max\{n-h,0\}$. For any natural $m$, two tuple encodings differ
on exactly $\max\{n^m-a^m,0\}$ ordered coordinate tuples. This includes arity zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(4), p. 48, asks for code distance after
amplification. Here the stronger pairwise count $n^m-(n-h)^m$ is proved, including $m=0$. -/
theorem tuple_distance [DecidableEq A] (m : ℕ) (x y : Fin n → A) :
    hammingDist (tuple m x) (tuple m y) = n ^ m - (n - hammingDist x y) ^ m := by
  let E := univ.filter fun i ↦ x i = y i
  have hc (a b : Fin n → A) : #{i | a i = b i} + hammingDist a b = n := by
    simpa only [card_univ, Fintype.card_fin, hammingDist] using
      univ.card_filter_add_card_filter_not (fun i ↦ a i = b i)
  have he : E.card = n - hammingDist x y := by have := hc x y; dsimp [E]; omega
  have hp : univ.filter (fun u ↦ tuple m x u = tuple m y u) =
      Fintype.piFinset (fun _ : Fin m ↦ E) := by ext u; simp [tuple, E, funext_iff]
  have h := univ.card_filter_add_card_filter_not (fun u ↦ tuple m x u = tuple m y u)
  rw [hp, Fintype.card_piFinset_const, he, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h
  exact Nat.eq_sub_of_add_eq' h

/-- **Distances realized by distinct codewords.**
For a finite code on a finite coordinate set, collect all Hamming distances between distinct
members. A code with fewer than two words has no realized distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(4), p. 48, asks for code parameters. The finite
set of attained distances and empty-set convention are introduced here. -/
def distances {I : Type*} [Fintype I] [DecidableEq A] (C : Finset (I → A)) : Set ℕ :=
  {k | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = k}

/-- **Full-tuple code size and minimum distance.**
Fix a finite set of length-$n$ codewords over an alphabet with decidable equality. For $m>0$,
reading all length-$m$ ordered coordinate tuples preserves its cardinality. If its smallest
attained distance is $d$, set $a=\max\{n-d,0\}$. The smallest distance attained by two
distinct encoded words is $\max\{n^m-a^m,0\}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(4), p. 48, asks for a code on the enlarged
alphabet from a linear input. Here cardinality and smallest attained distance are proved for
any finite input code when $m>0$. -/
theorem tuple_parameters [DecidableEq A] (hm : 0 < m) (C : Finset (Fin n → A)) :
    (C.image (tuple m)).card = C.card ∧
      ∀ d, IsLeast (distances C) d →
        IsLeast (distances (C.image (tuple m))) (n ^ m - (n - d) ^ m) := by
  refine ⟨card_image_of_injective _ (tuple_inj hm), fun d hd ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, he⟩ := hd.1
  constructor
  · exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, (tuple_inj hm).ne hxy,
      (tuple_distance m x y).trans (by rw [he])⟩
  · rintro k ⟨a, ha, b, hb, hab, rfl⟩
    obtain ⟨a, hca, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hcb, rfl⟩ := mem_image.mp hb
    have hh := hd.2 (show hammingDist a b ∈ distances C from
      ⟨a, hca, b, hcb, fun h ↦ hab (congrArg _ h), rfl⟩)
    rw [tuple_distance]
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left hh _) _) _

/-- **Parity encoder.**
For a binary word of length $n$ and natural $m$, form a new binary word indexed by all $n^m$
ordered coordinate tuples. Each symbol is the sum modulo two of the $m$ sampled bits. This is
a linear map over the two-element field, including when positions repeat.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(5), p. 48, asks for binary linear parameters at
odd arity. Summing each ordered tuple modulo two is the linear map defined here for all
arities. -/
def parity (n m : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] ((Fin m → Fin n) → ZMod 2) where
  toFun x u := ∑ j, x (u j)
  map_add' x y := by funext u; simp [sum_add_distrib]
  map_smul' a x := by funext u; simp [Finset.mul_sum]

private def sign (a b : ZMod 2) : ℤ := if a = b then 1 else -1

private lemma sign_add (a b c d : ZMod 2) : sign (a + c) (b + d) = sign a b * sign c d := by
  decide +revert

private lemma sign_parity (x y : Fin n → ZMod 2) (u : Fin m → Fin n) :
    sign (parity n m x u) (parity n m y u) = ∏ j, sign (x (u j)) (y (u j)) := by
  suffices h : ∀ s : Finset (Fin m), sign (∑ j ∈ s, x (u j)) (∑ j ∈ s, y (u j)) =
      ∏ j ∈ s, sign (x (u j)) (y (u j)) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert i s hi ih => simp only [sum_insert hi, prod_insert hi, sign_add, ih]

private lemma sign_sum {I : Type*} [Fintype I] (x y : I → ZMod 2) :
    ∑ i, sign (x i) (y i) = (Fintype.card I : ℤ) - 2 * hammingDist x y := by
  have he i : sign (x i) (y i) = 1 - 2 * (if x i ≠ y i then 1 else 0 : ℤ) := by
    by_cases h : x i = y i <;> simp [sign, h]
  simp_rw [he, sum_sub_distrib, ← mul_sum]
  simp [hammingDist, sum_ite]

/-- **Exact signed distance formula for parity.**
For two length-$n$ binary words at distance $h$ and any natural $m$, twice the Hamming distance
of their parity encodings equals $n^m-(n-2h)^m$ in the integers. In particular the sign of the
base $n-2h$ is retained when $h>n/2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(5), p. 48, asks for an odd-arity minimum
distance. The signed pairwise formula for every natural arity is proved here. -/
theorem parity_distance (m : ℕ) (x y : Fin n → ZMod 2) :
    2 * (hammingDist (parity n m x) (parity n m y) : ℤ) =
      (n : ℤ) ^ m - ((n : ℤ) - 2 * hammingDist x y) ^ m := by
  have h := calc
    ∑ u, sign (parity n m x u) (parity n m y u) = ∑ u, ∏ j, sign (x (u j)) (y (u j)) :=
      sum_congr rfl fun u _ ↦ sign_parity x y u
    _ = ∏ _ : Fin m, ∑ i, sign (x i) (y i) :=
      (Fintype.prod_sum (fun (_ : Fin m) (i : Fin n) ↦ sign (x i) (y i))).symm
    _ = ((n : ℤ) - 2 * hammingDist x y) ^ m := by simp [sign_sum]
  rw [sign_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at h
  omega

/-- **Odd parity preserves strict distance comparisons.**
For two pairs of binary words of the same length $n$ and any odd arity $m$, the first pair is
closer than the second after parity encoding exactly when it was closer before encoding.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(5), p. 48, asks for the odd-arity code
parameters. Preservation and reflection of strict pairwise distance order is an auxiliary
result here. -/
theorem parity_distance_lt_iff (hm : Odd m) (x y a b : Fin n → ZMod 2) :
    hammingDist (parity n m x) (parity n m y) < hammingDist (parity n m a) (parity n m b) ↔
      hammingDist x y < hammingDist a b := by
  have h₁ := parity_distance m x y
  have h₂ := parity_distance m a b
  have hpow := hm.pow_lt_pow (a := (n : ℤ) - 2 * hammingDist a b)
    (b := (n : ℤ) - 2 * hammingDist x y)
  omega

private lemma parity_inj (hm : Odd m) : Function.Injective (parity n m) := by
  intro x y he
  have h := parity_distance m x y
  rw [he, hammingDist_self] at h
  have heq : (n : ℤ) ^ m = ((n : ℤ) - 2 * hammingDist x y) ^ m := by omega
  have := hm.strictMono_pow.injective heq
  apply eq_of_hammingDist_eq_zero; omega

/-- **Parameters of the odd-arity binary linear code.**
For odd $m$, the image of a binary linear code under parity encoding has the same cardinality
and dimension. If distinct words of the original code have minimum Hamming distance $d$,
the image has a finite minimum distance $D$ with $2D=n^m-(n-2d)^m$ in the integers. For the
zero code only the size and dimension assertions apply.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(5), p. 48 (linear code parameters). -/
theorem parity_parameters (hm : Odd m) (C : LinearCode (ZMod 2) (Fin n)) :
    let C' : LinearCode (ZMod 2) (Fin m → Fin n) := C.map (parity n m)
    Nat.card C' = Nat.card C ∧ finrank (ZMod 2) C' = finrank (ZMod 2) C ∧
      ∀ d : ℕ, C.minDist = d → ∃ D : ℕ, C'.minDist = D ∧
        2 * (D : ℤ) = (n : ℤ) ^ m - ((n : ℤ) - 2 * d) ^ m := by
  intro C'
  let e := C.equivMapOfInjective (parity n m) (parity_inj hm)
  refine ⟨(Nat.card_congr e.toEquiv).symm, e.finrank_eq.symm, fun d hd ↦ ?_⟩
  have hatt : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d := by
    by_contra! hn
    have hlow : (↑(d + 1 : ℕ) : ℕ∞) ≤ C.minDist := le_minDist_iff.mpr fun x hx y hy hxy ↦ by
      have hl := minDist_le hx hy hxy
      rw [hd, Nat.cast_le] at hl
      exact_mod_cast (by have := hn x hx y hy hxy; omega : d + 1 ≤ hammingDist x y)
    rw [hd, Nat.cast_le] at hlow; omega
  obtain ⟨x, hx, y, hy, hxy, hdxy⟩ := hatt
  let D := hammingDist (parity n m x) (parity n m y)
  have hD : 2 * (D : ℤ) = (n : ℤ) ^ m - ((n : ℤ) - 2 * d) ^ m := by
    simpa only [hdxy] using parity_distance m x y
  have hu : C'.minDist ≤ D :=
    minDist_le (C := C') ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((parity_inj hm).ne hxy)
  refine ⟨D, le_antisymm hu ?_, hD⟩
  apply le_minDist_iff.mpr
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hl := minDist_le ha hb (fun h ↦ hab (congrArg _ h))
  rw [hd, Nat.cast_le] at hl
  have hpow := hm.pow_le_pow.mpr (show (n : ℤ) - 2 * hammingDist a b ≤ (n : ℤ) - 2 * d by omega)
  have hh := parity_distance m a b
  exact_mod_cast (by omega : D ≤ hammingDist (parity n m a) (parity n m b))

end Cslib.CodingTheory.TupleDistanceAmplification

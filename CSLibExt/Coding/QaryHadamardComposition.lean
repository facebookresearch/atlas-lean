/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.Tactic

/-!
# Symbol counts of the full q-ary Hadamard code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.22, p. 49, asks for the length, dimension and
distance of the full q-ary Hadamard code. Although it calls the displayed matrix a parity
check, the stated parameters are those of its row space, the convention proved here.
-/

@[expose] public section
namespace Cslib.CodingTheory.QaryHadamard

open Finset Matrix LinearCode Module
variable {F : Type*} [Field F] {r : ℕ}

/-- **Full column table.** For an alphabet $F$ and a natural number $r$, column $x$ of this
array is the entire tuple $x\in F^r$, including the zero tuple. Over a field its rows generate
the evaluation words of homogeneous linear forms.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.22, p. 49, lists one column for every field tuple,
including zero, and calls the array a parity check. Here the array is used as a generator to
obtain the parameters requested by the exercise. -/
def generator (F : Type*) (r : ℕ) : Matrix (Fin r) (Fin r → F) F := fun i x ↦ x i

/-- **Homogeneous evaluation code.** For a field $F$ and $r$ input coordinates, take the
$F$-linear space of all tables $x\mapsto\sum_i a_ix_i$ indexed by every $x\in F^r$.
The coefficients $a_i$ vary freely, but there is no constant term.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.22, p. 49, calls the array a parity check but asks
for dimension $r$. Here the code is its row space of homogeneous linear evaluations, not the
kernel of the displayed array. -/
def code (F : Type*) [Field F] (r : ℕ) : LinearCode F (Fin r → F) := ofGenerator (generator F r)

private lemma inj : Function.Injective (encode (generator F r)) := by
  intro a b h
  funext i
  exact (dotProduct_single_one a i).symm.trans
    ((congrFun h (Pi.single i 1)).trans (dotProduct_single_one b i))

/-- **Uniform symbol composition of a nonzero message.** Let $F$ have $q$ elements, with
finite enumeration and decidable equality. For $r+1$ coefficients $a$ not all zero, each
specified field element occurs exactly $q^r$ times in the evaluation table of the form
$x\mapsto\sum_i a_ix_i$. In particular the zero symbol has the same count as any other.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.22, p. 49, asks in part (3) for the minimum
distance. For the row-generated code, the stronger count for each individual field symbol of a
nonzero homogeneous form is proved here. -/
theorem symbol_count [Fintype F] [DecidableEq F] (a : Fin (r + 1) → F) (ha : a ≠ 0) (b : F) :
    (univ.filter (fun x ↦ encode (generator F (r + 1)) a x = b)).card = Fintype.card F ^ r := by
  classical
  let f : (Fin (r + 1) → F) →+ F := {
    toFun x := a ⬝ᵥ x
    map_zero' := dotProduct_zero _
    map_add' := dotProduct_add a }
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hai : a i ≠ 0 := hi
  have sur : Function.Surjective f := fun z ↦ ⟨Pi.single i (z / a i), by
    change a ⬝ᵥ Pi.single i (z / a i) = z
    rw [dotProduct_single, mul_comm, div_mul_cancel₀ _ hai]⟩
  have counts (z : F) : (univ.filter (fun x ↦ f x = z)).card = Fintype.card f.ker := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective sur z)
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin (r + 1) → F)) (univ : Finset F) f
  have h' : Fintype.card F * Fintype.card f.ker = Fintype.card F ^ (r + 1) := by
    simpa [counts] using h
  change (univ.filter (fun x ↦ f x = b)).card = _
  rw [counts]; apply Nat.mul_right_cancel (Fintype.card_pos (α := F))
  rw [← pow_succ, Nat.mul_comm]; exact h'

/-- **Distance between two q-ary evaluation words.** Over a finite field $F$ of size $q$
with decidable equality, distinct messages in $F^{r+1}$ give tables disagreeing at exactly
$(q-1)q^r$ inputs. Their difference assumes each of the $q$ field values exactly $q^r$ times.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.22, p. 49, asks in part (3) for minimum distance
$(1-1/q)q^r$. For the row-generated evaluation code, here every distinct message pair has
exactly that distance, and each field value in the difference is counted. -/
theorem pair_distance [Fintype F] [DecidableEq F] (a b : Fin (r + 1) → F) (hab : a ≠ b) :
    hammingDist (encode (generator F _) a) (encode (generator F _) b) =
      (Fintype.card F - 1) * Fintype.card F ^ r := by
  have H := symbol_count (a - b) (sub_ne_zero.mpr hab) 0
  have hlin : encode (generator F _) (a - b) =
      encode (generator F _) a - encode (generator F _) b :=
    sub_vecMul (generator F _) a b
  simp only [hlin, Pi.sub_apply, sub_eq_zero] at H
  have he := univ.card_filter_add_card_filter_not
    (fun x ↦ encode (generator F _) a x = encode (generator F _) b x)
  rw [H, card_univ, Fintype.card_fun, Fintype.card_fin, pow_succ'] at he
  change _ + hammingDist _ _ = _ at he
  rw [Nat.sub_mul, Nat.one_mul]; omega

/-- **Parameters of the full q-ary Hadamard code.** Let $F$ be a finite field with $q$
elements and decidable equality. On the complete grid of $r+1$ variables, evaluation of all
homogeneous linear forms yields length $q^{r+1}$, dimension $r+1$, and minimum distance
$(q-1)q^r$. In particular the relative distance is $1-1/q$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.22, p. 49, asks in parts (1)–(3) for length $q^r$,
dimension $r$ and distance $(1-1/q)q^r$. These are proved with the book’s positive number of
variables indexed here as $r+1$ and with the full table as a generator, not as the parity check
named in the printed definition. -/
theorem parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :
    Fintype.card (Fin (r + 1) → F) = Fintype.card F ^ (r + 1) ∧
      finrank F (code F (r + 1)) = r + 1 ∧
        (code F (r + 1)).minDist = ((Fintype.card F - 1) * Fintype.card F ^ r : ℕ) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [code, ofGenerator, LinearMap.finrank_range_of_inj (f := (generator F _).vecMulLinear) inj,
      finrank_fintype_fun_eq_card, Fintype.card_fin]
  · let G := generator F (r + 1)
    have hne : (1 : Fin (r + 1) → F) ≠ 0 := fun he ↦ one_ne_zero (congrFun he 0 : (1 : F) = 0)
    apply le_antisymm
    · have h := minDist_le (encode_mem_ofGenerator G 1) (encode_mem_ofGenerator G 0) (inj.ne hne)
      rwa [pair_distance 1 0 hne] at h
    · apply le_minDist_iff.mpr
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
      have hab : a ≠ b := fun he ↦ h (he ▸ rfl)
      change _ ≤ (hammingDist (encode G a) (encode G b) : ℕ∞)
      exact_mod_cast (pair_distance a b hab).ge

end Cslib.CodingTheory.QaryHadamard

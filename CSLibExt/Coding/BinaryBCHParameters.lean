/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Basic parameters of a binary BCH code

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1), p. 105.
-/

public section

namespace Cslib.CodingTheory.BinaryBCH

open Module LinearCode

variable (F : Type*) [Field F] [Finite F]

/-- **Nonzero evaluation points.** Enumerating the units and forgetting their inverses puts
each nonzero field element in exactly one coordinate of the evaluation table.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, setup of Exercise 5.11, p. 105, enumerates all nonzero
elements of a field of order $2^m$. The units enumeration used here works for any finite field. -/
noncomputable def points : Fin (Nat.card Fˣ) ↪ F :=
  (Finite.equivFin Fˣ).symm.toEmbedding.trans ⟨(↑), Units.val_injective⟩

/-- **Evaluation set.** For a finite field $F$, the range of the evaluation points excludes zero
and includes every other element of $F$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1), p. 105 (the exercise uses the nonzero elements
of a field of order $2^m$; the range identity here holds for every finite field). -/
theorem range_points : Set.range (points F) = {x : F | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Finite.equivFin Fˣ).symm i).ne_zero
  · intro hx
    refine ⟨Finite.equivFin Fˣ (Units.mk0 x hx), ?_⟩
    change (((Finite.equivFin Fˣ).symm (Finite.equivFin Fˣ (Units.mk0 x hx)) : Fˣ) : F) = x
    simp

private noncomputable abbrev ambientRS (k : ℕ) := ReedSolomon.code (points F) k

variable [Algebra (ZMod 2) F]

private noncomputable def binaryCheck (k : ℕ) :=
  ((ambientRS F k).mkQ.restrictScalars (ZMod 2)).comp
    ((Algebra.linearMap (ZMod 2) F).compLeft (Fin (Nat.card Fˣ)))

/-- **Binary BCH code.** Let $F$ be a finite field of characteristic $2$. A binary word of
length $|F|-1$ is retained precisely when, viewed over $F$, it is the table of a polynomial of
degree less than $k$ on the nonzero points.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, setup of Exercise 5.11, p. 105, defines the binary BCH code
as the binary subfield subcode of Reed–Solomon for $0\le k\le |F|-1$. The kernel definition
here uses any natural $k$; the link to that subfield condition is proved below. -/
noncomputable def code (k : ℕ) : LinearCode (ZMod 2) (Fin (Nat.card Fˣ)) :=
  (binaryCheck F k).ker

/-- **Membership via the extension field.** Applying the canonical binary embedding at each
coordinate turns the BCH membership test into Reed–Solomon membership.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1), p. 105 (the exercise takes $0\le k\le |F|-1$;
the membership equivalence here holds for every natural $k$). -/
theorem mem_code_iff {k : ℕ} (w : Fin (Nat.card Fˣ) → ZMod 2) :
    w ∈ code F k ↔ (fun i ↦ algebraMap (ZMod 2) F (w i)) ∈ ReedSolomon.code (points F) k := by
  change (ambientRS F k).mkQ (fun i ↦ algebraMap (ZMod 2) F (w i)) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

/-- **Binary BCH block length.** An extension of degree $m$ supplies $2^m-1$ nonzero
evaluation points.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1), p. 105. -/
theorem length_eq : Nat.card Fˣ = 2 ^ finrank (ZMod 2) F - 1 := by
  rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]

/-- **Binary BCH distance bound.** Let $F$ be a finite field of characteristic $2$, let $n=|F|-1$,
and let $k$ be a natural number. Two distinct words of the binary BCH code differ on at least
$n-k+1$ coordinates if $k\le n$, and on at least one coordinate if $k>n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1), p. 105, asks to prove distance at least
$n-k+1$ for $k\le n$. This proves that bound; for $k>n$ the clipped natural difference gives
only the lower bound one. -/
theorem le_minDist_code (k : ℕ) : ((Nat.card Fˣ - k + 1 : ℕ) : ℕ∞) ≤ (code F k).minDist := by
  classical
  apply le_minDist_iff.mpr
  intro u hu v hv hne
  let f := algebraMap (ZMod 2) F
  have hne' : f ∘ u ≠ f ∘ v := fun h ↦ hne (funext fun i ↦ f.injective (congrFun h i))
  have h := (LinearCode.le_minDist_iff.mp
    (ReedSolomon.le_minDist_code (k := k) (points F).injective))
    _ ((mem_code_iff F u).mp hu) _ ((mem_code_iff F v).mp hv) hne'
  have he : hammingDist (f ∘ u) (f ∘ v) = hammingDist u v :=
    hammingDist_comp (fun _ ↦ f) (fun _ ↦ f.injective)
  exact h.trans (le_of_eq (congrArg (fun a : ℕ ↦ (a : ℕ∞)) he))

/-- **Binary BCH dimension bound.** Let $F$ be a finite field of characteristic $2$, of degree
$m$ over $\mathbb{F}_2$, let $n=|F|-1$, and suppose $k\le n$.
The binary code has dimension at least $n-m(n-k)$, interpreted as zero if the subtraction
would give a negative number.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.11(1), p. 105 (basic dimension estimate). -/
theorem le_finrank_code (k : ℕ) (hk : k ≤ Nat.card Fˣ) :
    Nat.card Fˣ - finrank (ZMod 2) F * (Nat.card Fˣ - k) ≤ finrank (ZMod 2) (code F k) := by
  let D := ambientRS F k
  let W := (Fin (Nat.card Fˣ) → F) ⧸ D
  have hdim : finrank F W = Nat.card Fˣ - k := by
    rw [show finrank F W = _ from D.finrank_quotient (R := F), finrank_fintype_fun_eq_card,
      Fintype.card_fin]
    rw [show finrank F D = k from ReedSolomon.finrank_code (points F).injective hk]
  have hcod : finrank (ZMod 2) W = finrank (ZMod 2) F * (Nat.card Fˣ - k) := by
    rw [← finrank_mul_finrank (ZMod 2) F W, hdim]
  have hr := (binaryCheck F k).range.finrank_le
  change _ ≤ finrank (ZMod 2) W at hr
  rw [hcod] at hr
  have hnull := (binaryCheck F k).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  change _ ≤ finrank (ZMod 2) (binaryCheck F k).ker
  omega

end Cslib.CodingTheory.BinaryBCH

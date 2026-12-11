/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Linarith

/-!
# Correcting a permanent oracle on a random line

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, Theorem 24.4.5, pp. 472–473.
-/

public section

namespace MathlibExt.InformationTheory.PermanentLineCorrection
open Finset Polynomial Cslib.CodingTheory.ReedSolomon

variable {F : Type*} [Field F] {n : ℕ}
private abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F

private noncomputable def linePoly (A B : Mat n F) : F[X] :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, (C (A (σ i) i) + X * C (B (σ i) i))

private lemma eval_line (A B : Mat n F) (u : F) :
    (linePoly A B).eval u = (A + u • B).permanent := by
  simp only [linePoly, Matrix.permanent, eval_finsetSum, eval_prod, eval_add, eval_mul, eval_X,
    eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma degree_line (A B : Mat n F) : (linePoly A B).degree < (↑(n+1) : WithBot ℕ) := by
  have h : (linePoly A B).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le; intro σ _
    calc _ ≤ _ := natDegree_prod_le _ _
         _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ ↦ (natDegree_add_le ..).trans
              (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))
         _ = _ := by simp
  exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)

variable [Fintype F] [DecidableEq F]

private noncomputable def param (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : Fin (Fintype.card F - 1)) : F :=
  ((Fintype.equivFinOfCardEq (α := Fˣ) (Fintype.card_units F)).symm i : Fˣ)

/-- **Line correction for the permanent.** Fix square matrices $A,B$ of size $n$ over a finite
field of $q$ elements with decidable equality, and a function $O$ from such matrices to field
elements. Query $O(A+uB)$ at all $L=\max\{q-1,0\}$ nonzero field values $u$. Run the
Reed–Solomon decoder for polynomials of degree at most $n$ with budget $\lfloor L/3\rfloor$,
using a key-equation solver chosen by classical choice. On success return its value at zero;
otherwise return no value.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, proof of Theorem 24.4.5, pp. 472–473, invokes a Reed–Muller
local corrector over a prime field. Here the random-line step is defined by querying all $q-1$
nonzero parameters and using an RS solver with budget $\lfloor(q-1)/3\rfloor$; no complexity
bound on the choice-based solver is asserted. -/
noncomputable def correct (oracle : Matrix (Fin n) (Fin n) F → F) (A B : Matrix (Fin n) (Fin n) F) :
    Option F :=
  (decode (KeySolver.ofChoice (param F) (n+1) ((Fintype.card F - 1)/3))
    (fun i ↦ oracle (A + param F i • B))).map (fun p ↦ p.eval 0)

private lemma correct_of_few (oracle : Mat n F → F) (A B : Mat n F) (hn : 0 < n)
    (hq : 30 * n ≤ Fintype.card F)
    (he : #{i | oracle (A + param F i • B) ≠ (A + param F i • B).permanent} ≤
      (Fintype.card F - 1) / 3) :
    correct oracle A B = some A.permanent := by
  have hinj : Function.Injective (param F) := Units.val_injective.comp
    (Fintype.equivFinOfCardEq (α := Fˣ) (Fintype.card_units F)).symm.injective
  let e := (Fintype.card F - 1)/3
  have hr : 2*e + (n+1) ≤ Fintype.card F - 1 := by dsimp [e]; omega
  let y i := oracle (A + param F i • B)
  have hy : hammingDist y (encode (param F) (linePoly A B)) ≤ e := by
    simpa only [y, hammingDist, encode, eval_line] using he
  have h := (decode_eq_some_iff hinj hr (KeySolver.ofChoice _ _ _) (p := linePoly A B) (y := y)).mpr
    ⟨degree_line .., hy⟩
  unfold correct; rw [h]; simp [eval_line]

/-- **Success for each target matrix.** For $n\ge1$, fix a finite field $F$ of size
$q\ge30n$ with decidable equality. A deterministic oracle on $n$-by-$n$ matrices disagrees
with their permanent on at most a tenth of all matrices. For every target $A$, uniform
sampling of the direction $B$ makes the line decoder return the permanent of $A$ with
probability at least $2/3$. It uses the oracle at every nonzero parameter, or $q-1$ queries.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, Theorem 24.4.5 and proof, pp. 472–473. The book gives a
polynomial-time implication for primes $30n\le p\le60n$, using an oracle with at most one tenth
error. Here any finite field of size $q\ge30n$ is allowed, and the conclusion is a per-target
success probability of at least $2/3$ with $q-1$ queries, not a runtime classification. -/
theorem correct_two_thirds (oracle : Matrix (Fin n) (Fin n) F → F) (hn : 0 < n)
    (hq : 30 * n ≤ Fintype.card F)
    (herr : 10 * #{Y | oracle Y ≠ Y.permanent} ≤ Fintype.card (Matrix (Fin n) (Fin n) F))
    (A : Matrix (Fin n) (Fin n) F) :
    2 * Fintype.card (Matrix (Fin n) (Fin n) F) ≤
      3 * #{B | correct oracle A B = some A.permanent} := by
  classical
  let L := Fintype.card F - 1
  let N := Fintype.card (Mat n F)
  let e := #{Y | oracle Y ≠ Y.permanent}
  let errs (B : Mat n F) := #{i | oracle (A + param F i • B) ≠ (A + param F i • B).permanent}
  have mean : ∑ B, errs B = L*e := by
    simp only [errs, card_filter]; rw [sum_comm]
    have fixU (i) : ∑ B, (if oracle (A + param F i • B) ≠ (A + param F i • B).permanent
        then 1 else 0 : ℕ) = e := by
      let u := param F i
      have hu : u ≠ 0 := Units.ne_zero _
      let perm : Mat n F ≃ Mat n F :=
        { toFun B := A + u • B
          invFun Y := u⁻¹ • (Y-A)
          left_inv B := by simp [smul_smul, hu]
          right_inv Y := by simp [smul_smul, hu] }
      exact (perm.sum_comp (fun Y ↦ if oracle Y ≠ Y.permanent then 1 else 0)).trans
        (card_filter ..).symm
    simp_rw [fixU]; simp [L]
  let bad := univ.filter fun B ↦ correct oracle A B ≠ some A.permanent
  have hbad (B) (hB : B ∈ bad) : L/3+1 ≤ errs B := by
    by_contra! hh
    exact (mem_filter.mp hB).2 (correct_of_few oracle A B hn hq (by change errs B ≤ L/3; omega))
  have budget : bad.card*(L/3+1) ≤ L*e := calc
    _ = ∑ _B ∈ bad, (L/3+1) := by simp
    _ ≤ ∑ B ∈ bad, errs B := sum_le_sum hbad
    _ ≤ ∑ B, errs B :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
    _ = _ := mean
  have h10 : 10*bad.card ≤ 3*N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (L/3))
    calc 10 * bad.card * (L/3+1) ≤ 10*(L*e) := by
           simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 10 budget
         _ = L*(10*e) := by ring
         _ ≤ L*N := Nat.mul_le_mul_left _ herr
         _ ≤ (3*(L/3+1))*N := Nat.mul_le_mul_right _ (by omega)
         _ = 3*N*(L/3+1) := by ac_rfl
  have hsum := univ.card_filter_add_card_filter_not (fun B ↦ correct oracle A B = some A.permanent)
  change #{B | correct oracle A B = some A.permanent} + bad.card = _ at hsum
  rw [card_univ] at hsum; change 2*N ≤ _; change _ + _ = N at hsum
  omega

end MathlibExt.InformationTheory.PermanentLineCorrection

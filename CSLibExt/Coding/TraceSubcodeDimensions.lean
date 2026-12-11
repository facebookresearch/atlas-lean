/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Dimensions of the trace image and the subfield subcode

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.3(2), pp. 263–264.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Module Submodule LinearMap

variable (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] [Finite E] {n : ℕ}

private noncomputable abbrev tr (C : LinearCode E (Fin n)) :=
  ((Algebra.trace K E).compLeft (Fin n)).comp (C.subtype.restrictScalars K)

private abbrev incl := (Algebra.linearMap K E).compLeft (Fin n)

private lemma trace_lower (C : LinearCode E (Fin n)) :
    finrank E C ≤ finrank K (tr K C).range := by
  classical
  let m := finrank K E
  let b := finBasis K E
  let T := tr K C
  -- Read every trace-dual coordinate of every symbol. Multiplying by a basis element stays in C.
  let read (j : Fin m) := T.rangeRestrict.comp (DistribSMul.toLinearMap K C (b j))
  let L := LinearMap.pi read
  have hi : Function.Injective L := by
    intro x y h
    apply Subtype.ext; funext i
    apply b.traceDual.ext_elem
    intro j
    have he := congrFun (congrArg Subtype.val (congrFun h j)) i
    change Algebra.trace K E (b j * x.val i) = Algebra.trace K E (b j * y.val i) at he
    simpa only [Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm _ (b j)] using he
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  have hK := finrank_mul_finrank K E C
  rw [← hK, finrank_pi_fintype] at hdim
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id] at hdim
  exact Nat.le_of_mul_le_mul_left hdim finrank_pos

private lemma subfield_upper (C : LinearCode E (Fin n)) :
    finrank K ((C.restrictScalars K).comap (incl K)) ≤ finrank E C := by
  classical
  let S := (C.restrictScalars K).comap (incl K)
  let b := finBasis K S
  let v (j : Fin (finrank K S)) : Fin n → K := (b j).val
  have hv : LinearIndependent K v := b.linearIndependent.map' S.subtype
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let w (j : Fin (finrank K S)) : C := ⟨(algebraMap K E) ∘ v j, (b j).property⟩
  have hw : LinearIndependent E w := LinearIndependent.of_comp C.subtype
    (linearIndependent_algebraMap_comp_iff.mpr hv)
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

/-- **Dimension bounds for the trace image and the subfield subcode.**
Let $E/K$ be an extension of finite fields, $m$ its degree, and $C$ an
$E$-linear code of dimension $k$ on $n$ coordinates. Take the trace of each entry of each word
of $C$ and let $T$ be the resulting $K$-linear image. Let $S$ consist of the words over $K$
whose coordinatewise embeddings in $E$ belong to $C$. Then $k\le\dim_K T\le\min(n,mk)$ and
$n-m(n-k)\le\dim_K S\le k$. The lower subfield bound is written as $n\le\dim_K S+m(n-k)$;
$k\le n$ because $C$ is a subspace of $E^n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.3(2), pp. 263–264 asks for the trace and
subfield-subcode dimension intervals, with trace upper bound $mk$. Here the ambient bound $n$
is also included, and the lower subfield bound is stated without subtraction. -/
theorem trace_subfield_dimensions (C : LinearCode E (Fin n)) :
    let m := finrank K E
    let k := finrank E C
    let T := (((Algebra.trace K E).compLeft (Fin n)).comp (C.subtype.restrictScalars K)).range
    let S := (C.restrictScalars K).comap ((Algebra.linearMap K E).compLeft (Fin n))
    k ≤ finrank K T ∧ finrank K T ≤ min n (m * k) ∧
      n ≤ finrank K S + m * (n - k) ∧ finrank K S ≤ k := by
  intro m k T S
  refine ⟨trace_lower K C, le_min ?_ ?_, ?_, subfield_upper K C⟩
  · simpa only [finrank_fin_fun] using T.finrank_le
  · exact (tr K C).finrank_range_le.trans_eq (finrank_mul_finrank K E C).symm
  · let Q := (C.mkQ.restrictScalars K).comp (incl K)
    have hker : Q.ker = S := by ext x; exact (Submodule.Quotient.mk_eq_zero C)
    have hdim := Q.finrank_range_add_finrank_ker
    rw [hker, finrank_fin_fun] at hdim
    have hc : finrank K ((Fin n → E) ⧸ C) = m * (n - k) := by
      rw [← finrank_mul_finrank K E, C.finrank_quotient, finrank_fin_fun]
    have hr := Q.range.finrank_le
    rw [hc] at hr
    omega

end Cslib.CodingTheory.LinearCode

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.Data.Finset.Sum

/-!
# Systematic information sets and square parity minors

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.3, Proposition 5.3.3, pp. 101–102, gives the k-coordinate projection property; §19.6,
Exercise 19.4, p. 388, asks for full support of the parity vectors in (19.2), p. 381. Here
arbitrary systematic parity blocks are characterized by all square minors. -/

public section

namespace Cslib.CodingTheory.SystematicMinors

open Matrix Module LinearCode Finset

variable {F : Type*} [Field F] {k r : ℕ}

/-- **Observe a selected set of systematic and parity symbols.**
Over a field $F$, take a $k$-by-$r$ matrix $A$ and the systematic generator $[I_k\mid A]$.
For a subset $S$ of the $k+r$ positions, this linear map sends a message to just the coordinates
of its encoding indexed by $S$. A left index names a data symbol, a right index a parity symbol.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.3, Definition 5.3.2 and Proposition 5.3.3, pp. 101–102; §19.3, eq. (19.2), p. 381: the book
projects codewords and separates data from parity. Here restriction of the [I|A] encoding is
defined as a linear map for any retained set. -/
@[expose] def observe (A : Matrix (Fin k) (Fin r) F) (S : Finset (Fin k ⊕ Fin r)) :
    (Fin k → F) →ₗ[F] (S → F) :=
  (LinearMap.funLeft F F Subtype.val).comp (Matrix.fromCols 1 A).vecMulLinear

private def extend (I : Finset (Fin k)) (u : I → F) : Fin k → F :=
  fun i ↦ if h : i ∈ I then u ⟨i, h⟩ else 0

private lemma parity_of_support (A : Matrix (Fin k) (Fin r) F) (I : Finset (Fin k))
    (J : Finset (Fin r)) (e : I ≃ J) (x : Fin k → F) (hx : ∀ i ∉ I, x i = 0) (j : I) :
    (x ᵥ* A) (e j) = ((fun i : I ↦ x i) ᵥ* A.submatrix Subtype.val (Subtype.val ∘ e)) j := by
  change ∑ i, x i * A i (e j) = ∑ i : I, x i * A i (e j)
  rw [← sum_subset (subset_univ I) (fun i _ hi ↦ by rw [hx i hi, zero_mul])]
  exact sum_coe_sort I _ |>.symm

private lemma zero_obs (A : Matrix (Fin k) (Fin r) F) (I : Finset (Fin k)) (J : Finset (Fin r))
    (x : Fin k → F) : observe A (Iᶜ.disjSum J) x = 0 ↔
      (∀ i ∉ I, x i = 0) ∧ ∀ j ∈ J, (x ᵥ* A) j = 0 := by
  have apply_obs (u : Iᶜ.disjSum J) : observe A (Iᶜ.disjSum J) x u =
      Sum.elim x (x ᵥ* A) u.val := by
    change (x ᵥ* (Matrix.fromCols 1 A)) u.val = _
    rw [vecMul_fromCols, vecMul_one]
  constructor
  · intro h
    exact ⟨fun i hi ↦ (apply_obs ⟨Sum.inl i, by simpa using hi⟩).symm.trans (congrFun h _),
      fun j hj ↦ (apply_obs ⟨Sum.inr j, by simpa using hj⟩).symm.trans (congrFun h _)⟩
  · rintro ⟨hl, hr⟩
    funext u
    rw [apply_obs]
    obtain ⟨i | j, hm⟩ := u
    · exact hl i (by simpa using hm)
    · exact hr j (by simpa using hm)

private lemma injective_test {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V]
    [Module F V] (f : U →ₗ[F] V) : Function.Injective f ↔ ∀ x, f x = 0 → x = 0 :=
  LinearMap.ker_eq_bot.symm.trans LinearMap.ker_eq_bot'

/-- **A mixed erasure pattern is recoverable precisely when its parity minor is invertible.**
Let $A$ be a $k$-by-$r$ parity block over a field. Erase data positions $I$, retain parity
positions $J$, retain every data position outside $I$, and erase the other parity positions.
Choose any bijection $e:I\simeq J$ (so the numbers erased and retained on the respective sides
agree). Every assignment of the retained symbols determines exactly one original message if and
only if the determinant of $(A_{i,e(j)})_{i,j\in I}$ is nonzero. The empty minor is allowed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.3, Proposition 5.3.3, pp. 101–102, gives the information-set property of MDS codes. The iff
for one mixed pattern is proved here: with missing data I and retained parity J of equal size,
the projection is bijective exactly when the corresponding reindexed minor is nonsingular,
including the empty minor. -/
theorem mixed_erasures_iff (A : Matrix (Fin k) (Fin r) F) (I : Finset (Fin k))
    (J : Finset (Fin r)) (e : I ≃ J) :
    Function.Bijective (observe A (Iᶜ.disjSum J)) ↔
      (A.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0 := by
  let O := observe A (Iᶜ.disjSum J)
  let B : Matrix I I F := A.submatrix Subtype.val (Subtype.val ∘ e)
  have hIJ : I.card = J.card := by simpa using Fintype.card_congr e
  have hdim : finrank F (Fin k → F) = finrank F (Iᶜ.disjSum J → F) := by
    rw [finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_coe, card_disjSum, card_compl,
      Fintype.card_fin, ← hIJ]
    exact (Nat.sub_add_cancel (by simpa using card_le_univ I)).symm
  have hinj : Function.Bijective O ↔ Function.Injective O :=
    ⟨fun hb ↦ hb.1, fun h ↦
      ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp h⟩⟩
  rw [hinj, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← vecMul_injective_iff_isUnit]
  change Function.Injective O ↔ Function.Injective B.vecMulLinear
  rw [injective_test, injective_test]
  constructor
  · intro hin u hu
    let x := extend I u
    have hoff (i) (h : i ∉ I) : x i = 0 := by simp [x, extend, h]
    have hon (i : I) : x i = u i := by simp [x, extend]
    have hz : O x = 0 := (zero_obs A I J x).mpr ⟨hoff, fun j hj ↦ by
      let l := e.symm ⟨j, hj⟩
      have h := parity_of_support A I J e x hoff l
      rw [show (fun i : I ↦ x i) = u from funext hon] at h
      exact (show (e l).val = j by simp [l]) ▸ h.trans (congrFun hu l)⟩
    exact funext fun i ↦ (hon i).symm.trans (congrFun (hin x hz) i.val)
  · intro hin x hx
    obtain ⟨hoff, hp⟩ := (zero_obs A I J x).mp hx
    have h := hin (fun i : I ↦ x i) (funext fun i ↦
      (parity_of_support A I J e x hoff i).symm.trans (hp (e i) (e i).property))
    funext i
    by_cases hi : i ∈ I
    · exact congrFun h ⟨i, hi⟩
    · exact hoff i hi

/-- **Systematic MDS information sets and all square parity minors.**
For a systematic generator $[I_k\mid A]$ over a field, where the parity block has $r$ columns,
every set of $k$ coordinates is an information set (projection of encoded messages is bijective)
if and only if every square minor of $A$ is nonsingular. Rows and columns of a minor are freely
selected and paired by any bijection. In particular, under the information-set property every
entry of $A$ is nonzero: each parity column uses all $k$ data symbols.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.3, Proposition 5.3.3, pp. 101–102; §19.6, Exercise 19.4, p. 388: the proposition concerns all
k-coordinate projections, and the exercise asks only for support in (19.2). Here the all-minors
equivalence is proved for arbitrary systematic generators, with full support following from
1-by-1 minors. -/
theorem information_sets_iff_minors (A : Matrix (Fin k) (Fin r) F) :
    let P := ∀ S : Finset (Fin k ⊕ Fin r), S.card = k → Function.Bijective (observe A S)
    (P ↔ ∀ (I : Finset (Fin k)) (J : Finset (Fin r)) (e : I ≃ J),
      (A.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0) ∧ (P → ∀ i j, A i j ≠ 0) := by
  intro P
  have heq : P ↔ ∀ (I : Finset (Fin k)) (J : Finset (Fin r)) (e : I ≃ J),
      (A.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0 := by
    constructor
    · intro hp I J e
      apply (mixed_erasures_iff A I J e).mp
      apply hp
      have hIJ : I.card = J.card := by simpa using Fintype.card_congr e
      rw [card_disjSum, card_compl, Fintype.card_fin, ← hIJ]
      exact Nat.sub_add_cancel (by simpa using card_le_univ I)
    · intro h S hS
      let I := S.toLeftᶜ
      let J := S.toRight
      have hsz := S.card_toLeft_add_card_toRight
      have hIJ : I.card = J.card := by
        change S.toLeftᶜ.card = S.toRight.card
        rw [card_compl, Fintype.card_fin]; omega
      let e : I ≃ J := Fintype.equivOfCardEq (by simpa using hIJ)
      have hh := (mixed_erasures_iff A I J e).mpr (h I J e)
      change Function.Bijective (observe A ((S.toLeftᶜ)ᶜ.disjSum S.toRight)) at hh
      rwa [compl_compl, toLeft_disjSum_toRight] at hh
  refine ⟨heq, fun hp i j ↦ ?_⟩
  let I : Finset (Fin k) := {i}
  let J : Finset (Fin r) := {j}
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [I, J])
  have hu := heq.mp hp I J e
  have : Unique I := inferInstanceAs (Unique ↥({i} : Finset (Fin k)))
  rw [det_unique] at hu
  have hi : (default : I).val = i := mem_singleton.mp (default : I).property
  have hj : (e default).val = j := mem_singleton.mp (e default).property
  simpa only [Matrix.submatrix_apply, Function.comp_apply, hi, hj] using hu

/-- **Parity columns of a systematic MDS code have full support.**
Let $A$ be a $k$-by-$r$ matrix over a field with decidable equality. If the minimum Hamming
distance of the linear code generated by $[I_k\mid A]$ is at least $r+1$, every set of $k$
coordinates determines the message bijectively, and every entry in every parity column is
nonzero. This is the Singleton distance at positive dimension; the assertion also covers the
message space of dimension zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.3, Proposition 5.3.3, pp. 101–102, proves the projection property for MDS codes; §19.6,
Exercise 19.4, p. 388, asks for support of the d−1 parity vectors in the systematic MDS encoding
(19.2), p. 381. Here distance ≥r+1 implies both properties over any field, also covering
dimension zero. -/
theorem full_support_of_mds [DecidableEq F] (A : Matrix (Fin k) (Fin r) F)
    (hd : ((r + 1 : ℕ) : ℕ∞) ≤ (ofGenerator ((1 : Matrix (Fin k) (Fin k) F).fromCols A)).minDist) :
    (∀ S : Finset (Fin k ⊕ Fin r), S.card = k → Function.Bijective (observe A S)) ∧
      ∀ i j, A i j ≠ 0 := by
  suffices h : ∀ S : Finset (Fin k ⊕ Fin r), S.card = k → Function.Bijective (observe A S) from
    ⟨h, (information_sets_iff_minors A).2 h⟩
  intro S hS
  have hin : Function.Injective (observe A S) := by
    intro x y he
    let G := (1 : Matrix (Fin k) (Fin k) F).fromCols A
    have hwords : encode G x = encode G y := by
      by_contra hne
      have h := hd.trans (minDist_le (encode_mem_ofGenerator G x) (encode_mem_ofGenerator G y) hne)
      have hc : hammingDist (encode G x) (encode G y) ≤ Sᶜ.card := by
        apply card_le_card
        intro i hi
        exact mem_compl.mpr fun hs ↦ (mem_filter.mp hi).2 (congrFun he ⟨i, hs⟩)
      rw [card_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hS] at hc
      have hh : r + 1 ≤ hammingDist (encode G x) (encode G y) := by exact_mod_cast h
      omega
    funext i
    exact (encode_fromCols_one_inl A x i).symm.trans
      ((congrFun hwords (.inl i)).trans (encode_fromCols_one_inl A y i))
  refine ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hin⟩
  simp only [finrank_pi, Fintype.card_fin, Fintype.card_coe, hS]

end Cslib.CodingTheory.SystematicMinors

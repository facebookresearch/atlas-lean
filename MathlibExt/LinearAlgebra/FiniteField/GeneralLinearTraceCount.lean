/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trace fibers of the general linear group over a finite field

Count invertible matrices with each prescribed trace. In a matrix bordered by one row and
one column, a row shear pairs the different trace fibers when the upper part of the last
column is nonzero. In the remaining block-triangular matrices the trace forces the last
diagonal entry. Subtracting the two counts gives a recurrence in the dimension.
-/

namespace Matrix.GLTraceCount

private abbrev Fiber (ι : Type*) [Fintype ι] [DecidableEq ι] (K : Type*) [CommRing K] (t : K) :=
  {A : Matrix ι ι K // A.det ≠ 0 ∧ A.trace = t}

private def HasTail {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K) :
    Prop := ∃ i : Fin n, A (.inl i) (.inr ()) ≠ 0

variable {n : ℕ} {K : Type*} [Field K]

private abbrev Block (n : ℕ) (K : Type*) := Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K

/-- Only the bottom row changes, so applying a second shear chooses the very same pivot. -/
private noncomputable def shear (A : Block n K) (h : HasTail A) (d : K) : Block n K :=
  Sum.elim (fun i => A (.inl i)) (fun _ =>
    A (.inr ()) + (d / A (.inl h.choose) (.inr ())) • A (.inl h.choose))

private theorem det_shear (A : Block n K) (h : HasTail A) (d : K) :
    (shear A h d).det = A.det := by
  have heq : shear A h d = A.updateRow (.inr ())
      (A (.inr ()) + (d / A (.inl h.choose) (.inr ())) • A (.inl h.choose)) := by
    ext i j
    cases i <;> simp [shear]
  rw [heq]
  exact A.det_updateRow_add_smul_self (by simp) _

private theorem trace_blocks (A : Block n K) :
    A.trace = (∑ i : Fin n, A (.inl i) (.inl i)) + A (.inr ()) (.inr ()) := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private theorem trace_shear (A : Block n K) (h : HasTail A) (d : K) :
    (shear A h d).trace = A.trace + d := by
  rw [trace_blocks, trace_blocks A]
  simp [shear, div_mul_cancel₀ _ h.choose_spec, add_assoc]

private theorem shear_neg (A : Block n K) (h : HasTail A) (d : K) :
    shear (shear A h d) h (-d) = A := by
  ext i j
  cases i with
  | inl i => rfl
  | inr u => simp [shear, neg_div, add_assoc]

private abbrev TailFiber (n : ℕ) (K : Type*) [Field K] (s : K) :=
  {a : Fiber (Fin n ⊕ Unit) K s // HasTail a.1}

private noncomputable def changeTrace {s : K} (t : K) (a : TailFiber n K s) : TailFiber n K t := by
  refine ⟨⟨shear a.1.1 a.2 (t - s), ?_, ?_⟩, a.2⟩
  · simpa only [det_shear] using a.1.2.1
  · rw [trace_shear, a.1.2.2]
    abel

private theorem changeTrace_back {s : K} (t : K) (a : TailFiber n K s) :
    changeTrace s (changeTrace t a) = a := by
  apply Subtype.ext
  apply Subtype.ext
  change shear (shear a.1.1 a.2 (t - s)) a.2 (s - t) = a.1.1
  simpa only [neg_sub] using shear_neg a.1.1 a.2 (t - s)

private theorem tail_count (K : Type*) [Field K] (n : ℕ) (s t : K) :
    Nat.card {a : Fiber (Fin n ⊕ Unit) K s // HasTail a.1} =
      Nat.card {a : Fiber (Fin n ⊕ Unit) K t // HasTail a.1} :=
  Nat.card_congr
    { toFun := changeTrace t
      invFun := changeTrace s
      left_inv := changeTrace_back t
      right_inv := changeTrace_back s }

private def zeroTailBlock {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (d : K) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
  fromBlocks A 0 (of fun _ => c) (of fun _ _ => d)

private theorem zeroTailBlock_det {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (d : K) : (zeroTailBlock A c d).det = A.det * d := by
  rw [zeroTailBlock, det_fromBlocks_zero₁₂, det_unique (n := Unit), of_apply]

private theorem noTail_count (K : Type*) [Field K] [Finite K] (n : ℕ) (t : K) :
    Nat.card {a : Fiber (Fin n ⊕ Unit) K t // ¬ HasTail a.1} =
      Nat.card K ^ n * (Nat.card {A : Matrix (Fin n) (Fin n) K // A.det ≠ 0} -
        Nat.card (Fiber (Fin n) K t)) := by
  classical
  let G := {A : Matrix (Fin n) (Fin n) K // A.det ≠ 0}
  let p : G → Prop := fun a => a.1.trace = t
  let build (x : (Fin n → K) × {a : G // ¬ p a}) :
      {a : Fiber (Fin n ⊕ Unit) K t // ¬ HasTail a.1} := by
    rcases x with ⟨c, ⟨⟨A, hA⟩, ht⟩⟩
    refine ⟨⟨zeroTailBlock A c (t - A.trace), ?_, ?_⟩, ?_⟩
    · rw [zeroTailBlock_det]
      exact mul_ne_zero hA (sub_ne_zero.mpr (Ne.symm ht))
    · rw [trace_blocks]
      change A.trace + (t - A.trace) = t
      rw [add_comm, sub_add_cancel]
    · rintro ⟨i, hi⟩
      exact hi rfl
  have hb : Function.Bijective build := by
    constructor
    · rintro ⟨c, A⟩ ⟨c', A'⟩ h
      have he := congrArg (fun a => a.val.val) h
      apply Prod.ext
      · exact funext fun j => congrArg (fun M => M (.inr ()) (.inl j)) he
      · apply Subtype.ext
        apply Subtype.ext
        exact Matrix.ext fun i j => congrArg (fun M => M (.inl i) (.inl j)) he
    · rintro ⟨⟨M, hdet, htr⟩, htail⟩
      let A := M.toBlocks₁₁
      let c := fun j : Fin n => M (.inr ()) (.inl j)
      let d := M (.inr ()) (.inr ())
      have hM : zeroTailBlock A c d = M := by
        ext (i | ⟨⟩) (j | ⟨⟩)
        · rfl
        · exact (not_ne_iff.mp (fun h => htail ⟨i, h⟩)).symm
        · rfl
        · rfl
      have hprod : A.det * d ≠ 0 := by
        rwa [← zeroTailBlock_det A c d, hM]
      have ht : A.trace + d = t := (trace_blocks M).symm.trans htr
      have hd : t - A.trace = d := by rw [← ht, add_sub_cancel_left]
      have hne : A.trace ≠ t := by
        intro h
        exact (right_ne_zero_of_mul hprod) (by rw [← hd, h, sub_self])
      refine ⟨⟨c, ⟨⟨A, left_ne_zero_of_mul hprod⟩, hne⟩⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change zeroTailBlock A c (t - A.trace) = M
      rwa [hd]
  have ef : {a : G // p a} ≃ Fiber (Fin n) K t :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun A : Matrix (Fin n) (Fin n) K => A.det ≠ 0)
      (fun A => A.trace = t)
  let _ := Fintype.ofFinite K
  have hc : Nat.card {a : G // ¬ p a} = Nat.card G - Nat.card (Fiber (Fin n) K t) := by
    rw [← Nat.card_congr ef]
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_compl p
  rw [Nat.card_congr (Equiv.ofBijective build hb).symm, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, hc]

private theorem fin_succ_count (K : Type*) [Field K] (n : ℕ) (t : K) :
    Nat.card (Fiber (Fin (n + 1)) K t) = Nat.card (Fiber (Fin n ⊕ Unit) K t) := by
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit := finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)
  apply Nat.card_congr
  refine (Matrix.reindex e e).subtypeEquiv ?_
  intro A
  have htr : (Matrix.reindex e e A).trace = A.trace := e.symm.sum_comp (fun i => A i i)
  rw [Matrix.det_reindex_self, htr]

private theorem gl_count (K : Type*) [Field K] (n : ℕ) (t : K) :
    Nat.card {A : Matrix.GeneralLinearGroup (Fin n) K // (A : Matrix (Fin n) (Fin n) K).trace = t} =
      Nat.card (Fiber (Fin n) K t) := by
  apply Nat.card_congr
  exact {
    toFun := fun A => ⟨A.val.val, GeneralLinearGroup.det_ne_zero A.val, A.property⟩
    invFun := fun A => ⟨GeneralLinearGroup.mkOfDetNeZero A.val A.property.1, A.property.2⟩
    left_inv := fun _ => Subtype.ext (Units.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }

private theorem empty_count (K : Type*) [Field K] [DecidableEq K] (t : K) :
    Nat.card (Fiber (Fin 0) K t) = if t = 0 then 1 else 0 := by
  split_ifs with ht
  · subst t
    have : Nonempty (Fiber (Fin 0) K 0) := ⟨⟨1, by simp⟩⟩
    exact Nat.card_unique
  · have : IsEmpty (Fiber (Fin 0) K t) :=
      ⟨fun A => ht (A.property.2.symm.trans (Matrix.trace_eq_zero_of_isEmpty A.val))⟩
    exact Nat.card_of_isEmpty

private theorem fiber_le (K : Type*) [Field K] [Finite K] (n : ℕ) (t : K) :
    Nat.card (Fiber (Fin n) K t) ≤ Nat.card {A : Matrix (Fin n) (Fin n) K // A.det ≠ 0} := by
  apply Nat.card_le_card_of_injective (fun a => ⟨a.1, a.2.1⟩)
  intro x y h
  apply Subtype.ext
  exact congrArg (fun a : {A : Matrix (Fin n) (Fin n) K // A.det ≠ 0} => a.val) h

private theorem split_count (K : Type*) [Field K] [Finite K] (n : ℕ) (t : K) :
    Nat.card (Fiber (Fin n ⊕ Unit) K t) =
      Nat.card {a : Fiber (Fin n ⊕ Unit) K t // HasTail a.1} +
      Nat.card {a : Fiber (Fin n ⊕ Unit) K t // ¬ HasTail a.1} := by
  classical
  exact (Nat.card_congr (Equiv.sumCompl (fun a : Fiber (Fin n ⊕ Unit) K t =>
    HasTail a.1))).symm.trans Nat.card_sum

private theorem difference_succ (K : Type*) [Field K] [Finite K] (n : ℕ) (s t : K) :
    (Nat.card (Fiber (Fin n ⊕ Unit) K s) : ℤ) - Nat.card (Fiber (Fin n ⊕ Unit) K t) =
      -(Nat.card K : ℤ) ^ n *
        ((Nat.card (Fiber (Fin n) K s) : ℤ) - Nat.card (Fiber (Fin n) K t)) := by
  rw [split_count K n s, split_count K n t, tail_count K n s t, noTail_count, noTail_count]
  push_cast [Nat.cast_sub (fiber_le K n s), Nat.cast_sub (fiber_le K n t)]
  ring

private theorem difference_zero (K : Type*) [Field K] [Finite K] (n : ℕ) (t : K) (ht : t ≠ 0) :
    (Nat.card (Fiber (Fin n) K 0) : ℤ) - Nat.card (Fiber (Fin n) K t) =
      (-1 : ℤ) ^ n * (Nat.card K : ℤ) ^ n.choose 2 := by
  classical
  induction n with
  | zero => simp [empty_count, ht]
  | succ n ih =>
    rw [fin_succ_count, fin_succ_count, difference_succ, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add, pow_succ (-1 : ℤ)]
    ring

private theorem total_count {K X : Type*} [Zero K] [Finite K] [Finite X] [DecidableEq K]
    (f : X → K) (D : ℤ)
    (hd : ∀ t : K, t ≠ 0 → (Nat.card {x // f x = 0} : ℤ) - Nat.card {x // f x = t} = D)
    (t : K) : (Nat.card K : ℤ) * Nat.card {x // f x = t} = (Nat.card X : ℤ) +
      (if t = 0 then (Nat.card K : ℤ) - 1 else -1) * D := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite X
  let n (s : K) : ℤ := Nat.card {x // f x = s}
  have hsum : ∑ s, n s = (Nat.card X : ℤ) := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Fintype.card_sigma] at h
    simpa only [n, Nat.card_eq_fintype_card, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) h
  have hf (s : K) : n s = (n 0 - D) + (if s = 0 then D else 0) := by
    by_cases hs : s = 0
    · simp [hs]
    · have h : n 0 - n s = D := hd s hs
      simp [hs, ← h]
  have htotal : (Nat.card K : ℤ) * (n 0 - D) + D = Nat.card X := calc
    _ = ∑ s : K, ((n 0 - D) + (if s = 0 then D else 0)) := by
      simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card, mul_sub]
    _ = ∑ s, n s := Finset.sum_congr rfl fun s _ => (hf s).symm
    _ = _ := hsum
  change (Nat.card K : ℤ) * n t = _
  by_cases ht : t = 0
  · subst t
    simp only [ite_true, eq_self]
    linear_combination htotal
  · rw [hf t]
    simp only [ht, ↓reduceIte, add_zero]
    linear_combination htotal

end Matrix.GLTraceCount

namespace Matrix.GeneralLinearGroup

open Matrix.GLTraceCount

/-- **Signed difference of invertible-matrix trace counts.** Let $K$ be a finite field of order
$q$, let $n$ be a natural number, and let $t$ be nonzero in $K$. Write $N_x$ for the number of
invertible $n \times n$ matrices over $K$ with trace $x$. Then
$N_0-N_t=(-1)^n q^{\binom{n}{2}}$, as an equality of integers. This includes $n=0$.

Source: Y. Li and S. Hu, *Gauss sums over some matrix groups*, Journal of Number Theory 132
(2012), 2967–2976, [DOI](https://doi.org/10.1016/j.jnt.2012.06.010), read in
[arXiv:1105.4513v1](https://arxiv.org/pdf/1105.4513v1), Theorem 2.1 (p. 5) and §3,
(3.1)–(3.3) and Theorem 3.1 (p. 7), give the trace counts in positive dimension. The signed
difference formulation and the empty-matrix case are proved here. -/
public theorem natCard_trace_zero_sub_of_ne_zero (K : Type*) [Field K] [Finite K] (n : ℕ)
    (t : K) (ht : t ≠ 0) :
    (Nat.card {A : GeneralLinearGroup (Fin n) K // (A : Matrix (Fin n) (Fin n) K).trace = 0} : ℤ) -
      Nat.card {A : GeneralLinearGroup (Fin n) K // (A : Matrix (Fin n) (Fin n) K).trace = t} =
        (-1 : ℤ) ^ n * (Nat.card K : ℤ) ^ n.choose 2 := by
  rw [gl_count, gl_count, difference_zero K n t ht]

/-- **Uniformity among nonzero traces.** Over a finite field $K$, any two nonzero elements
$s,t$ occur equally often as the trace of an invertible $n \times n$ matrix, including $n=0$.

Source: Y. Li and S. Hu, *Gauss sums over some matrix groups*, Journal of Number Theory 132
(2012), 2967–2976, [DOI](https://doi.org/10.1016/j.jnt.2012.06.010), read in
[arXiv:1105.4513v1](https://arxiv.org/pdf/1105.4513v1), §3, between (3.1) and (3.2), p. 7,
state equality of the counts for nonzero traces. The empty-matrix case is proved here. -/
public theorem natCard_trace_eq_of_ne_zero (K : Type*) [Field K] [Finite K] (n : ℕ)
    (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    Nat.card {A : GeneralLinearGroup (Fin n) K // (A : Matrix (Fin n) (Fin n) K).trace = s} =
      Nat.card {A : GeneralLinearGroup (Fin n) K // (A : Matrix (Fin n) (Fin n) K).trace = t} := by
  have h₁ := natCard_trace_zero_sub_of_ne_zero K n s hs
  have h₂ := natCard_trace_zero_sub_of_ne_zero K n t ht
  omega

open Classical in
/-- **Number of invertible matrices of prescribed trace.** Let $K$ be a finite field of order $q$,
let $n$ be a natural number, and let $t$ be in $K$. Write $G=\prod_{i=0}^{n-1}(q^n-q^i)$ and
$D=(-1)^n q^{\binom{n}{2}}$. The number $N_t$ of invertible $n\times n$ matrices with trace $t$
satisfies $qN_t=G+(q-1)D$ when $t=0$, and $qN_t=G-D$ otherwise. This includes $n=0$.

Source: Y. Li and S. Hu, *Gauss sums over some matrix groups*, Journal of Number Theory 132
(2012), 2967–2976, [DOI](https://doi.org/10.1016/j.jnt.2012.06.010), read in
[arXiv:1105.4513v1](https://arxiv.org/pdf/1105.4513v1), §3, (3.2) and Theorem 3.1 (p. 7),
give the zero and nonzero trace counts in positive dimension. The displayed product form and
the empty-matrix case are proved here. -/
public theorem card_mul_natCard_trace_eq (K : Type*) [Field K] [Finite K] (n : ℕ) (t : K) :
    (Nat.card K : ℤ) *
      Nat.card {A : GeneralLinearGroup (Fin n) K // (A : Matrix (Fin n) (Fin n) K).trace = t} =
        (↑(∏ i : Fin n, (Nat.card K ^ n - Nat.card K ^ i.val)) : ℤ) +
          (if t = 0 then (Nat.card K : ℤ) - 1 else -1) *
            ((-1 : ℤ) ^ n * (Nat.card K : ℤ) ^ n.choose 2) := by
  classical
  let _ := Fintype.ofFinite K
  have h := total_count
    (fun A : GeneralLinearGroup (Fin n) K => (A : Matrix (Fin n) (Fin n) K).trace) _
    (natCard_trace_zero_sub_of_ne_zero K n) t
  simpa only [Matrix.card_GL_field, Nat.card_eq_fintype_card (α := K)] using h

end Matrix.GeneralLinearGroup

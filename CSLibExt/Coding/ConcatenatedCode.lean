/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Parameters of a concatenated linear code -/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open Module Finset

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {N n : ℕ}

/-- **Blockwise linear encoder.** For a length-$N$ outer code $A$ over an extension $E/F$
and an $F$-linear bijection $e$ from $E$ to a length-$n$ inner code, the output at $(i,j)$
on input $x\in A$ is $e(x_i)_j$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.1, p. 189, defines concatenation by applying the inner encoder
to each outer symbol under an alphabet/message bijection. Here the block encoder is an
$F$-linear map using a field extension and a linear bijection onto the inner code. -/
def concatMap (outer : LinearCode E (Fin N)) {inner : LinearCode F (Fin n)}
    (e : E ≃ₗ[F] inner) : outer →ₗ[F] (Fin N × Fin n → F) where
  toFun x ij := (e (x.val ij.1)).val ij.2
  map_add' x y := by ext ⟨i, j⟩; simp
  map_smul' a x := by ext ⟨i, j⟩; simp

private theorem concatMap_injective (outer : LinearCode E (Fin N)) {inner : LinearCode F (Fin n)}
    (e : E ≃ₗ[F] inner) : Function.Injective (concatMap outer e) := by
  intro x y h
  ext i
  apply e.injective
  ext j
  exact congrFun h (i, j)

/-- **Concatenated linear code.** Given a field extension $E/F$, a length-$N$ outer linear code
$A$ over $E$, and an $F$-linear bijection $e$ from $E$ onto a length-$n$ inner code over $F$,
the concatenation consists of the words with coordinates $e(x_i)_j$ for $x\in A$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.1, p. 189, defines a concatenated encoding for general
finite-alphabet codes. Here its image is defined as a linear subspace using an $F$-linear
identification of the extension alphabet with the inner code. -/
def concatenate (outer : LinearCode E (Fin N)) {inner : LinearCode F (Fin n)}
    (e : E ≃ₗ[F] inner) : LinearCode F (Fin N × Fin n) :=
  LinearMap.range (concatMap outer e)

omit [Field F] in
private theorem dist_blocks [DecidableEq F] (x y : Fin N × Fin n → F) :
    hammingDist x y = ∑ i, hammingDist (fun j ↦ x (i, j)) (fun j ↦ y (i, j)) := by
  simp only [hammingDist, card_filter, Fintype.sum_prod_type]

/-- **Parameters of concatenated linear codes.** Let $F$ be a finite field and
choose an $F$-linear identification of an extension field $E$ with $F^k$, where $k\ge1$.
Let the outer code over $E$ have length $N$, dimension $K$ and positive minimum Hamming
distance $D$. Choose a linear encoder from $F^k$ bijectively onto an inner code over $F$ of
length $n$ and positive distance $d$. Concatenating its encodings of the outer symbols gives
an $F$-linear code of length $Nn$, dimension $Kk$ and minimum distance $\Delta\ge Dd$.
Its rate is $(K/N)(k/n)$ and its relative distance is at least $(D/N)(d/n)$.
The bound does not require finiteness of $F$, which is retained in this formulation.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.1, Theorem 10.1.1 and its proof, pp. 189–190, give length and
rate products and prove distance at least $Dd$. Here dimension and rate are exact for the
linear image with the stated field identifications; minimum distance need not equal $Dd$. -/
theorem concatenate_parameters [_hF : Finite F] [DecidableEq F] [DecidableEq E]
    {K : ℕ} {k D d : ℕ+} (outer : LinearCode E (Fin N)) (inner : LinearCode F (Fin n))
    (φ : E ≃ₗ[F] (Fin k → F)) (enc : (Fin k → F) ≃ₗ[F] inner)
    (hK : finrank E outer = K) (hD : outer.minDist = (D : ℕ)) (hd : inner.minDist = (d : ℕ)) :
    let C := concatenate outer (φ.trans enc)
    finrank F C = K * k ∧ ∃ Δ : ℕ, C.minDist = Δ ∧ (D : ℕ) * d ≤ Δ ∧
      (finrank F C : ℝ) / (N * n) = (K / N : ℝ) * (k / n : ℝ) ∧
      (D / N : ℝ) * (d / n : ℝ) ≤ (Δ : ℝ) / (N * n) := by
  intro C
  let e := φ.trans enc
  let f := concatMap outer e
  have hf : Function.Injective f := concatMap_injective ..
  have hdim : finrank F C = K * k := by
    change finrank F (LinearMap.range f) = _
    rw [LinearMap.finrank_range_of_inj hf, ← finrank_mul_finrank F E outer, φ.finrank_eq,
      finrank_fin_fun, hK, mul_comm]
  have hbound : ((D : ℕ) * (d : ℕ) : ℕ) ≤ C.minDist := by
    apply le_minDist_iff.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy : x.val ≠ y.val := fun h ↦ hne (congrArg f (Subtype.ext h))
    have hout := minDist_le x.property y.property hxy
    rw [hD] at hout
    have ho : (D : ℕ) ≤ hammingDist x.val y.val := by exact_mod_cast hout
    suffices h : (D : ℕ) * d ≤ hammingDist (f x) (f y) by exact_mod_cast h
    apply (Nat.mul_le_mul_right (d : ℕ) ho).trans
    rw [dist_blocks, hammingDist, card_filter, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : x.val i = y.val i
    · simp [hi]
    · have hi' : (e (x.val i)).val ≠ (e (y.val i)).val := fun h ↦ hi (e.injective (Subtype.ext h))
      have hh := minDist_le (e (x.val i)).property (e (y.val i)).property hi'
      rw [hd] at hh
      simpa [hi, f, concatMap] using (show (d : ℕ) ≤ hammingDist (e (x.val i)).val
        (e (y.val i)).val by exact_mod_cast hh)
  have hnottop : ¬ (⊤ : ℕ∞) ≤ outer.minDist := by simp [hD]
  rw [le_minDist_iff] at hnottop
  push Not at hnottop
  obtain ⟨x, hx, y, hy, hxy, -⟩ := hnottop
  let a : outer := ⟨x, hx⟩
  let b : outer := ⟨y, hy⟩
  have hab : f a ≠ f b := fun h ↦ hxy (congrArg Subtype.val (hf h))
  have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (minDist_le
    (C := C) (LinearMap.mem_range_self f a) (LinearMap.mem_range_self f b) hab)
  have hΔ := ENat.natCast_toNat hfin
  have hprod : (D : ℕ) * d ≤ C.minDist.toNat := by exact_mod_cast hbound.trans_eq hΔ.symm
  refine ⟨hdim, _, hΔ.symm, hprod, ?_, ?_⟩
  · rw [hdim, Nat.cast_mul, div_mul_div_comm]
  · rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hprod

end Cslib.CodingTheory.LinearCode

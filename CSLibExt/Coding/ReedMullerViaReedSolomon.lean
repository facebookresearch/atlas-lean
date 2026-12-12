/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Decoding low-degree Reed–Muller tables using Reed–Solomon decoding

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Propositions 13.3.4–13.3.5 and Corollary 13.3.6, pp.
282–284, reduce low-degree Reed–Muller decoding to Reed–Solomon decoding strictly below half
the minimum distance. Here the degree upper bound suffices and the key-equation solver is
supplied; no sharpness or time bound is proved.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Finset Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L] {m r : ℕ}

omit [Fintype L] in
private lemma coordinate_substitution [Finite L] (Φ : L ≃ₗ[K] (Fin m → K)) :
    ∃ Q : Fin m → L[X], (∀ i, (Q i).natDegree ≤ Fintype.card K ^ (m-1)) ∧
      ∀ i z, (Q i).eval z = algebraMap K L (Φ z i) := by
  let u (i : Fin m) : Dual K L := (LinearMap.proj i).comp Φ.toLinearMap
  let w (i : Fin m) := ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).symm (u i)
  let q := Fintype.card K
  refine ⟨fun i ↦ ∑ j ∈ range m, monomial (q^j) ((w i)^(q^j)), ?_, ?_⟩
  · intro i
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.pow_le_pow_right Fintype.card_pos
      (Nat.le_pred_of_lt (mem_range.mp hj)))
  · intro i z
    have ht : Algebra.trace K L (w i * z) = Φ z i := LinearMap.BilinForm.apply_toDual_symm_apply
      (B := Algebra.traceForm K L) (hB := traceForm_nondegenerate K L) (u i) z
    rw [← ht, FiniteField.algebraMap_trace_eq_sum_pow, Φ.finrank_eq, finrank_fin_fun,
      Nat.card_eq_fintype_card, eval_finsetSum]
    simp only [q, eval_monomial, mul_pow]

omit [Fintype L] in
private lemma lift_table [Finite L] (Φ : L ≃ₗ[K] (Fin m → K)) (f : MvPolynomial (Fin m) K)
    (hf : f.totalDegree ≤ r) :
    ∃ P : L[X], P.natDegree ≤ r * Fintype.card K ^ (m-1) ∧
      ∀ z, P.eval z = algebraMap K L (MvPolynomial.eval (Φ z) f) := by
  obtain ⟨Q, hdeg, hval⟩ := coordinate_substitution Φ
  let h : K →+* L[X] := C.comp (algebraMap K L)
  refine ⟨MvPolynomial.eval₂ h Q f, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq]
    apply natDegree_sum_le_of_forall_le
    intro d hd
    apply (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc (∑ i ∈ d.support, ((Q i) ^ d i).natDegree) ≤
          ∑ i ∈ d.support, d i * Fintype.card K ^ (m-1) := sum_le_sum fun i _ ↦
            (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdeg i)))
         _ = (d.sum fun _ e ↦ e) * Fintype.card K ^ (m-1) := (sum_mul ..).symm
         _ ≤ _ := Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree hd).trans hf)
  · intro z
    simp only [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq, h, RingHom.comp_apply, eval_finsetSum,
      eval_mul, eval_C, eval_prod, eval_pow, hval, map_sum, map_mul, map_prod, map_pow]

/-- **Reed–Solomon recovery of a Reed–Muller table.** Let $K$ be a field with $q$ elements and
$L$ a finite extension. Fix a linear bijection $\Phi:L\to K^m$, so $m=[L:K]\ge1$. Let $f$ be a
polynomial in $m$ variables over $K$ whose total degree is at most the natural number $r<q$.
Set $b=rq^{\max\{m-1,0\}}$. A univariate polynomial $P$ over $L$ of natural degree at most $b$
has value $f(\Phi(z))$ embedded in $L$ at each input $z$ (zero has natural degree zero).
Enumerate all of $L$ in any order. If a received table on $K^m$ differs from the evaluations of
$f$ in at most $e$ entries, with $2e<\max\{q^m-b,0\}$, the Reed–Solomon decoder of dimension
$b+1$ and budget $e$, supplied with any solver of its key equations, returns $P$ on the
reindexed, embedded table. Evaluation through $\Phi^{-1}$ recovers the original symbols.
Since $r<q$, the subtraction $q^m-b$ is positive.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Propositions 13.3.4–5 and Corollary 13.3.6, pp. 282–284.
This states the extension-degree upper bound and the resulting decoding guarantee, not a time
bound. -/
theorem exists_rs_lift_decode [DecidableEq K] [DecidableEq L] (Φ : L ≃ₗ[K] (Fin m → K))
    (f : MvPolynomial (Fin m) K) (hf : f.totalDegree ≤ r) (hr : r < Fintype.card K) :
    let q := Fintype.card K
    let b := r * q ^ (m - 1)
    ∃ P : L[X], P.natDegree ≤ b ∧ P.natDegree < Fintype.card L ∧
      (∀ z, P.eval z = algebraMap K L (MvPolynomial.eval (Φ z) f)) ∧
      ∀ (α : Fin (Fintype.card L) ≃ L) (y : (Fin m → K) → K) (e : ℕ),
        hammingDist y (fun x ↦ MvPolynomial.eval x f) ≤ e → 2*e < q^m - b →
        ∀ S : ReedSolomon.KeySolver α (b+1) e,
          ReedSolomon.decode S (fun i ↦ algebraMap K L (y (Φ (α i)))) = some P := by
  intro q b
  obtain ⟨P, hd, hv⟩ := lift_table Φ f hf
  have hn : Fintype.card L = q^m := (Fintype.card_congr Φ.toEquiv).trans (Fintype.card_pi_const K m)
  have hm : m ≠ 0 := (Φ.finrank_eq.trans (finrank_fin_fun K)) ▸ (finrank_pos (R := K) (M := L)).ne'
  have hb : b < q^m := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simpa [b, hj, pow_succ'] using Nat.mul_lt_mul_of_pos_right hr (pow_pos Fintype.card_pos j)
  refine ⟨P, hd, (hd.trans_lt hb).trans_eq hn.symm, hv, fun α y e hy he S ↦ ?_⟩
  apply (ReedSolomon.decode_eq_some_iff α.injective (by omega) S).2
  refine ⟨degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd), ?_⟩
  let E := α.trans Φ.toEquiv
  have hword : ReedSolomon.encode α P = fun i ↦ algebraMap K L (MvPolynomial.eval (E i) f) :=
    funext fun i ↦ hv (α i)
  rw [hword]
  change hammingDist (fun i ↦ algebraMap K L (y (E i)))
    (fun i ↦ algebraMap K L (MvPolynomial.eval (E i) f)) ≤ e
  rw [hammingDist_comp (fun _ x ↦ algebraMap K L x) (fun _ ↦ (algebraMap K L).injective)]
  apply le_trans _ hy
  apply le_of_eq
  simpa only [hammingDist, card_filter] using
    E.sum_comp (fun x ↦ if y x ≠ MvPolynomial.eval x f then 1 else 0)

end Cslib.CodingTheory.ReedMuller

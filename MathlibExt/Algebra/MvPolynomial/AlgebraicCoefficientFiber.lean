/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Specializing a rational coefficient fibre without meeting a pole

Use the Nullstellensatz on the ideal of the original parameter tuple over the coefficient field.
A principal open condition simultaneously protects the chosen rank minor and the denominators.
-/

@[expose] public section

namespace MvPolynomial

/-- Let `t` be a finite tuple in a field extension `E/k`. Fix finitely many rational expressions
`Nᵢ/Dᵢ` over `k` taking prescribed values `βᵢ ∈ k` at `t`, with every denominator nonzero there.
If `U` is a polynomial over `k` nonzero at `t`, there is a tuple in the algebraic closure of `k`
where `U` and all the denominators remain nonzero, all the prescribed ratios are unchanged, and
**every** polynomial over `k` vanishing at `t` still vanishes. The reverse implication on
polynomial relations is not asserted.

Sources: parameter-fibre argument in Ovchinnikov, Pillay, Pogudin and Scanlon,
*Identifiable specializations for ODE models*, arXiv:2308.16273v3, §III.A, equation (5);
the simultaneous preservation of vanishing relations is derived here by the Nullstellensatz. -/
theorem exists_algebraic_point_preserving_ratios {k E σ ι : Type*} [Field k] [Field E]
    [Algebra k E] [Finite σ] [Finite ι] (t : σ → E) (N D : ι → MvPolynomial σ k) (β : ι → k)
    (U : MvPolynomial σ k) (hU : aeval t U ≠ 0) (hD : ∀ i, aeval t (D i) ≠ 0)
    (hβ : ∀ i, aeval t (N i) / aeval t (D i) = algebraMap k E (β i)) :
    ∃ a : σ → AlgebraicClosure k, aeval a U ≠ 0 ∧ (∀ i, aeval a (D i) ≠ 0) ∧
      (∀ i, aeval a (N i) / aeval a (D i) = algebraMap k _ (β i)) ∧
      ∀ p : MvPolynomial σ k, aeval t p = 0 → aeval a p = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let I := RingHom.ker (aeval t : MvPolynomial σ k →ₐ[k] E).toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let V := zeroLocus (AlgebraicClosure k) I
  let P := U * ∏ i, D i
  have ht : aeval t P ≠ 0 := by simp [P, hU, Finset.prod_ne_zero_iff, hD]
  have hnot : P ∉ vanishingIdeal k V := by
    rw [show vanishingIdeal k V = I from IsPrime.vanishingIdeal_zeroLocus I]
    exact ht
  obtain ⟨a, ha, hn⟩ : ∃ a ∈ V, aeval a P ≠ 0 := by
    by_contra h
    apply hnot
    intro a ha
    by_contra hn
    exact h ⟨a, ha, hn⟩
  have hn' : aeval a U ≠ 0 ∧ ∀ i, aeval a (D i) ≠ 0 := by
    simpa [P, Finset.prod_ne_zero_iff] using hn
  refine ⟨a, hn'.1, hn'.2, fun i => ?_, fun p hp => ha p hp⟩
  have h := ha (N i - C (β i) * D i) (show aeval t (N i - C (β i) * D i) = 0 by
    simpa [sub_eq_zero] using (div_eq_iff (hD i)).mp (hβ i))
  apply (div_eq_iff (hn'.2 i)).mpr
  simpa [sub_eq_zero] using h

end MvPolynomial

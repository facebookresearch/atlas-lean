/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Uniformization stability of a linear Markov model is equivalent to a Jordan algebra

Continuous-time Markov chains on `n` states (for example nucleotides), after
Cooper and Sumner: a linear Markov model is uniformization stable exactly when
the real span of its rate matrices is closed under the Jordan product.
The proof uses derivatives in a closed subspace for the forward implication
and the exponential series for the reverse implication.

Source: L. Cooper and J. Sumner, "Uniformization stable Markov models and
their Jordan algebraic structure", SIAM J. Matrix Anal. Appl. 44(4) (2023)
1822–1851, https://doi.org/10.1137/22M1474527; preprint
arXiv:2105.03558v2, https://arxiv.org/abs/2105.03558v2, Section 2
(Definitions 2.13, 2.15, 2.28; Lemmas 2.16, 2.17, 2.22; Theorem 2.29;
Example 2.30 in that version's numbering).
-/

@[expose] public section

namespace WantedExt.Biology.UniformizationStabilityWanted

/-- The zero row-sum matrices `ℒₙ`: real `n × n` matrices whose entries in each
row sum to `0` (that is, `Q 1 = 0`). -/
def zeroRowSum (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | ∀ i, ∑ j, Q i j = 0}

/-- A Markov model `ℒ⁺` is any subset of the rate matrices `ℒₙ⁺`
(`ProbabilityTheory.IsRateMatrix`). -/
def IsMarkovModel (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  Lplus ⊆ {Q | ProbabilityTheory.IsRateMatrix Q}

/-- A Markov model is linear when it is the intersection of a linear subspace
`ℒ ⊆ ℒₙ` with the rate matrices: `ℒ⁺ = ℒ ∩ ℒₙ⁺`. -/
def IsLinearMarkovModel (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  IsMarkovModel n Lplus ∧
    ∃ L : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
      (L : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ zeroRowSum n ∧
        Lplus = ((L : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
          {Q | ProbabilityTheory.IsRateMatrix Q})

/-- A subspace of matrices is a Jordan algebra when it is closed under the
Jordan product `A ⊙ B = A * B + B * A`. -/
def IsJordanAlgebra (n : ℕ) (J : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℝ, A ∈ J → B ∈ J → A * B + B * A ∈ J

/-- A Markov model is uniformization stable when, for every time `t ≥ 0` and
every rate matrix `Q` in the model, `e^(Qt) - Iₙ` is again a rate matrix in
the model, where `e^(Qt)` is the transition function
`ProbabilityTheory.ctmcTransition Q t`. -/
def IsUniformizationStable (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ Q ∈ Lplus,
    ∃ Qhat ∈ Lplus, ProbabilityTheory.ctmcTransition Q t - 1 = Qhat

private theorem derivative_mem (n : ℕ)
    (J : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (f : ℝ → Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ) (hd : HasDerivAt f D x) (hx : f x ∈ J)
    (hf : ∀ y, x < y → f y ∈ J) : D ∈ J := by
  let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℝ)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : x ∉ Set.Ioi x)).mp
    (hd.hasDerivWithinAt (s := Set.Ioi x))
  apply J.isClosed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact J.smul_mem _ (J.sub_mem (hf y hy) hx)

private theorem stable_square_mem (n : ℕ)
    (Lplus : Set (Matrix (Fin n) (Fin n) ℝ))
    (hs : IsUniformizationStable n Lplus)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q ∈ Lplus) :
    Q * Q ∈ Submodule.span ℝ Lplus := by
  let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℝ)
  let J := Submodule.span ℝ Lplus
  have he (t : ℝ) (ht : 0 ≤ t) : ProbabilityTheory.ctmcTransition Q t - 1 ∈ J := by
    obtain ⟨R, hR, h⟩ := hs t ht Q hQ
    rw [h]
    exact Submodule.subset_span hR
  have hd (t : ℝ) (ht : 0 ≤ t) : Q * ProbabilityTheory.ctmcTransition Q t ∈ J :=
    derivative_mem n J _ _ t
      ((ProbabilityTheory.hasDerivAt_ctmcTransition_backward Q t).sub_const
        (1 : Matrix (Fin n) (Fin n) ℝ))
      (he t ht) (fun y hy => he y (ht.trans hy.le))
  have h := derivative_mem n J _ _ 0
    ((ProbabilityTheory.hasDerivAt_ctmcTransition_backward Q 0).const_mul Q)
    (hd 0 le_rfl) (fun y hy => hd y hy.le)
  simpa using h

private theorem rate_add (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ProbabilityTheory.IsRateMatrix A) (hB : ProbabilityTheory.IsRateMatrix B) :
    ProbabilityTheory.IsRateMatrix (A + B) := by
  refine ⟨fun i j h => add_nonneg (hA.nonneg_of_ne h) (hB.nonneg_of_ne h), ?_⟩
  intro i
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hA.sum_row, hB.sum_row, add_zero]

private theorem model_add (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ))
    (hlin : IsLinearMarkovModel n Lplus)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ Lplus) (hB : B ∈ Lplus) :
    A + B ∈ Lplus := by
  obtain ⟨_, L, _, hL⟩ := hlin
  rw [hL] at hA hB ⊢
  exact ⟨L.add_mem hA.1 hB.1, rate_add n A B hA.2 hB.2⟩

private theorem stable_jordan (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ))
    (hlin : IsLinearMarkovModel n Lplus) (hs : IsUniformizationStable n Lplus) :
    IsJordanAlgebra n (Submodule.span ℝ Lplus) := by
  let J := Submodule.span ℝ Lplus
  intro A B hA hB
  refine Submodule.span_induction₂ (p := fun A B _ _ => A * B + B * A ∈ J)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · intro A B hA hB
    have h := J.sub_mem (J.sub_mem
      (stable_square_mem n Lplus hs (A + B) (model_add n Lplus hlin A B hA hB))
      (stable_square_mem n Lplus hs A hA)) (stable_square_mem n Lplus hs B hB)
    convert h using 1; noncomm_ring
  · intro B _
    simp [J.zero_mem]
  · intro A _
    simp [J.zero_mem]
  · intro A B C _ _ _ hA hB
    convert J.add_mem hA hB using 1; noncomm_ring
  · intro A B C _ _ _ hB hC
    convert J.add_mem hB hC using 1; noncomm_ring
  · intro r A B _ _ h
    simpa only [smul_mul_assoc, mul_smul_comm, ← smul_add] using J.smul_mem r h
  · intro r A B _ _ h
    simpa only [smul_mul_assoc, mul_smul_comm, ← smul_add] using J.smul_mem r h

private theorem jordan_pow_mem (n : ℕ)
    (J : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (hJ : IsJordanAlgebra n J)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q ∈ J) (k : ℕ) : Q ^ (k + 1) ∈ J := by
  induction k with
  | zero => simpa using hQ
  | succ k hk =>
    have h := J.smul_mem (2⁻¹ : ℝ) (hJ Q (Q ^ (k + 1)) hQ hk)
    simpa only [← pow_succ, ← pow_succ', ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using h

private theorem jordan_exp_sub_one_mem (n : ℕ)
    (J : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (hJ : IsJordanAlgebra n J)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q ∈ J) (t : ℝ) :
    ProbabilityTheory.ctmcTransition Q t - 1 ∈ J := by
  let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℝ)
  have hs := (hasSum_nat_add_iff' 1).mpr
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q))
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul] at hs
  exact hs.mem J.isClosed_of_finiteDimensional
    (fun k => J.smul_mem _ (jordan_pow_mem n J hJ (t • Q) (J.smul_mem t hQ) k))

private theorem transition_sub_one_rate (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ProbabilityTheory.IsRateMatrix Q) (t : ℝ) (ht : 0 ≤ t) :
    ProbabilityTheory.IsRateMatrix (ProbabilityTheory.ctmcTransition Q t - 1) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · simpa only [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero] using
      hQ.ctmcTransition_nonneg ht i j
  · simp [Matrix.sub_apply, Finset.sum_sub_distrib, hQ.sum_ctmcTransition, Matrix.one_apply]

private theorem jordan_stable (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ))
    (hlin : IsLinearMarkovModel n Lplus)
    (hJ : IsJordanAlgebra n (Submodule.span ℝ Lplus)) :
    IsUniformizationStable n Lplus := by
  obtain ⟨hmarkov, L, _, hL⟩ := hlin
  have hspan : Submodule.span ℝ Lplus ≤ L := Submodule.span_le.mpr fun Q hQ => by
    rw [hL] at hQ
    exact hQ.1
  intro t ht Q hQ
  refine ⟨ProbabilityTheory.ctmcTransition Q t - 1, ?_, rfl⟩
  rw [hL]
  exact ⟨hspan (jordan_exp_sub_one_mem n _ hJ Q (Submodule.subset_span hQ) t),
    transition_sub_one_rate n Q (hmarkov hQ) t ht⟩

/-- A linear Markov model `ℒ⁺` on `n` states is uniformization stable if and
only if the real span `span_ℝ(ℒ⁺)` is a Jordan algebra.

Source: L. Cooper and J. Sumner, "Uniformization stable Markov models and
their Jordan algebraic structure", SIAM J. Matrix Anal. Appl. 44(4) (2023)
1822–1851, https://doi.org/10.1137/22M1474527; preprint
arXiv:2105.03558v2, https://arxiv.org/abs/2105.03558v2, Section 2
(Definitions 2.13, 2.15, 2.28; Lemmas 2.16, 2.17, 2.22; Theorem 2.29;
Example 2.30 in that version's numbering). -/
public theorem isUniformizationStable_iff_span_isJordanAlgebra
    (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ))
    (hlin : IsLinearMarkovModel n Lplus) :
    IsUniformizationStable n Lplus ↔ IsJordanAlgebra n (Submodule.span ℝ Lplus)
    := by
  exact ⟨stable_jordan n Lplus hlin, jordan_stable n Lplus hlin⟩

end WantedExt.Biology.UniformizationStabilityWanted

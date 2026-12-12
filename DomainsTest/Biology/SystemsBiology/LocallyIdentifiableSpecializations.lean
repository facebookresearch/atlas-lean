/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LocallyIdentifiableSpecializations

open HiddenInputSystem MvPolynomial

-- Exercise both sides on one field. In particular, a permanently zero hidden velocity would
-- fail this test with `u=1`, even if a negative test for a specialization still succeeded.
example : HasHiddenState (coordinate 0) (coordinate 0) (coordinate 1) (coordinate 2)
    (coordinate 3) ∧ ¬HasHiddenState (coordinate 0) 1 (coordinate 1) (coordinate 2)
      (coordinate 3) :=
  ⟨generic_identity_and_obstruction.2.1, generic_identity_and_obstruction.2.2 1 isAlgebraic_one⟩

example : ∃ D : @Derivation ℚ StateField StateField _ _ _ DivisionRing.toRatAlgebra
    Semiring.toModule Algebra.toModule, D (coordinate 3) = 1 := by
  obtain ⟨D, _, _, _, _, hh⟩ := exists_generic_time_derivation 1 0
  exact ⟨D, by simpa using hh⟩

example : (X (true, 0) - X (false, 0) : MvPolynomial (Bool × ℕ) ℚ) ∉
    Ideal.span (Set.range (relation ℚ)) := by
  rw [← ker_outputJet]
  intro h
  change aeval (outputJet ℚ) _ = 0 at h
  have e := congrArg (eval (fun b : Bool => if b then (1 : ℚ) else 0)) h
  simp [outputJet] at e

-- The second equation is first order in maximum output order but degree one in the
-- order-zero leader of the second block. Its first derivative is not itself reduced.
example : IsMonicLinearBlockLeader (relation ℚ (true,0)) (true,0) ∧
    ¬ReducedAtLinearLeader (relation ℚ (true,1)) (true,0) := by
  refine ⟨block_characteristic_presentation.2.2.1, ?_⟩
  intro hr
  have hm : (true, 1) ∈ (relation ℚ (true,1)).vars := by
    simp [relation, vars_sub_of_disjoint]
  exact Nat.not_lt_zero _ (hr _ hm rfl)

example (i : ℕ) : relation ℚ (true, i) ∈ Ideal.span (Set.range (relation ℚ)) :=
  Ideal.subset_span ⟨(true, i), rfl⟩

-- Free input streams: every input derivative is a new independent indeterminate. The same
-- time derivation realizes the original system and rules out every algebraic hidden state for c=1.
private abbrev InputPoly := MvPolynomial (Bool × ℕ) StateField
private abbrev FreeField := FractionRing InputPoly
private noncomputable def jet (i : Bool × ℕ) : FreeField := algebraMap InputPoly FreeField (X i)
private noncomputable def state (i : Fin 4) : FreeField :=
  algebraMap StateField FreeField (coordinate i)

example : ∃ D : @Derivation ℚ FreeField FreeField _ _ _ DivisionRing.toRatAlgebra
    Semiring.toModule Algebra.toModule,
    D (state 0) = 0 ∧ D (state 1) = state 2 ∧ D (state 2) = 0 ∧
    D (state 3) = jet (false, 0) + state 0 * jet (true, 0) ∧
    (∀ i n, D (jet (i,n)) = jet (i,n+1)) ∧
    ∀ w : FreeField, IsAlgebraic StateField w → D w ≠ jet (false, 0) + jet (true, 0) := by
  have : Algebra.IsAlgebraic (MvPolynomial (Fin 4) ℚ) StateField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : Algebra.IsAlgebraic InputPoly FreeField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have hs : IsTranscendenceBasis ℚ coordinate :=
    (IsTranscendenceBasis.mvPolynomial (Fin 4) ℚ).algebraMap_comp
  have hj : IsTranscendenceBasis StateField jet :=
    (IsTranscendenceBasis.mvPolynomial (Bool × ℕ) StateField).algebraMap_comp
  have hall : IsTranscendenceBasis ℚ (Sum.elim jet state) := hs.sumElim_comp hj
  let vel : (Bool × ℕ) ⊕ Fin 4 → FreeField := Sum.elim (fun i => jet (i.1, i.2+1))
    ![0, state 2, 0, jet (false, 0) + state 0 * jet (true, 0)]
  obtain ⟨D, hd⟩ := hall.exists_derivation_with_values vel
  refine ⟨D, hd (.inr 0), hd (.inr 1), hd (.inr 2), hd (.inr 3),
    fun i n => hd (.inl (i,n)), fun w hw he => ?_⟩
  have hi : AlgebraicIndependent StateField (fun b => jet (b, 0)) :=
    hj.1.comp (fun b => (b, 0)) (fun _ _ h => congrArg Prod.fst h)
  have h := free_input_parameter_eq _ hi D hw (isAlgebraic_one (R := StateField))
    (hd (.inr 0)) (hd (.inr 1)) (hd (.inr 2)) (hd (.inr 3)) (by simpa using he)
  have hb : coordinate 0 = 1 :=
    (algebraMap StateField FreeField).injective (h.trans (map_one _).symm)
  exact (generic_identity_and_obstruction.1.transcendental 0) (hb ▸ isAlgebraic_one)

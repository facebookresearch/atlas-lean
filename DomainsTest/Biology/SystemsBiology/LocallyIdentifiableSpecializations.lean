/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LocallyIdentifiableSpecializations
import Mathlib.FieldTheory.RatFunc.AsPolynomial

open HiddenInputSystem MvPolynomial

example (x s h : RatFunc ℚ) : ¬HasHiddenState RatFunc.X 1 x s h := by
  apply (orderSum_counterexample (b := RatFunc.X) (c := 1) ?_ (isAlgebraic_one) x s h).2.2
  have h := RatFunc.transcendental_X (K := ℚ)
  have eqA : (RatFunc.instAlgebraOfPolynomial ℚ ℚ) =
      (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) := Subsingleton.elim _ _
  rwa [eqA] at h

example : (X (true, 0) - X (false, 0) : MvPolynomial (Bool × ℕ) ℚ) ∉
    Ideal.span (Set.range (relation ℚ)) := by
  rw [← ker_outputJet]
  intro h
  change aeval (outputJet ℚ) _ = 0 at h
  have e := congrArg (eval (fun b : Bool => if b then (1 : ℚ) else 0)) h
  simp [outputJet] at e

example (i : ℕ) : relation ℚ (true, i) ∈ Ideal.span (Set.range (relation ℚ)) :=
  Ideal.subset_span ⟨(true, i), rfl⟩

-- Recover an algebraic square root as a state: matching `y = w²` with `y = x` must do more
-- than invert a rational change of coordinates. Both systems have `y' = y`.
example {k W Ω : Type*} [Field k] [CharZero k] [Field W] [Algebra k W] [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (D : Derivation k W W) (E : Derivation k Ω Ω)
    {w : W} {x : Ω} (hx : Transcendental k x) (hw : Transcendental k (w ^ 2))
    (hdim : Algebra.trdeg k W ≤ 1) (hD : D (w ^ 2) = w ^ 2) (hE : E x = x) :
    ∃ f : W →ₐ[k] Ω, f w ^ 2 = x ∧ ∀ z, f (D z) = E (f z) := by
  let old : MvPolynomial (Fin 1) k →ₐ[k] Ω := aeval (fun _ => x)
  let sp : MvPolynomial (Fin 1) k →ₐ[k] W := aeval (fun _ => w ^ 2)
  have hinj : Function.Injective old := (algebraicIndependent_singleton_iff (0 : Fin 1)).mpr hx
  have hind : AlgebraicIndependent k ((sp ∘ X) ∘ id) :=
    (algebraicIndependent_singleton_iff (0 : Fin 1)).mpr (by simpa [sp] using hw)
  let : Algebra (MvPolynomial (Fin 1) k) Ω :=
    (aeval (R := k) ((old ∘ X) ∘ (id : Fin 1 → Fin 1))).toRingHom.toAlgebra
  obtain ⟨_, f, hf, hd⟩ := ObservableSpecialization.state_transfer_of_full_jet_rank
    old hinj sp X (id : Fin 1 → Fin 1) (fun (_ : Unit) => id) (fun _ => D) (fun _ => E)
    (fun p => isAlgebraic_algebraMap p) hind hdim
    (fun _ _ => by simpa [sp] using hD) (fun _ _ => by simpa [old] using hE)
  exact ⟨f, by simpa [sp, old] using hf 0, hd ()⟩

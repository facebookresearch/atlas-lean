/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Differential.ObservableEmbedding
import Mathlib.Algebra.MvPolynomial.Variables

open IntermediateField MvPolynomial

/-- At an empty list of sensors an algebraic state field still embeds. In particular the
observability hypothesis need not assert that the state is rational in the observations. -/
example {k W Ω : Type*} [Field k] [CharZero k] [Field W] [Algebra k W] [Algebra.IsAlgebraic k W]
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (D : Derivation k W W) (E : Derivation k Ω Ω) :
    ∃ f : W →ₐ[k] Ω, ∀ w, f (D w) = E (f w) := by
  let j : Empty → W := Empty.elim
  let y : Empty → Ω := Empty.elim
  have obs : Algebra.IsAlgebraic (adjoin k (Set.range j)) W :=
    ⟨fun w => (Algebra.IsAlgebraic.isAlgebraic (R := k) w).tower_top _⟩
  have rel (p : MvPolynomial Empty k) : aeval j p = 0 ↔ aeval y p = 0 := by
    have hp : p.vars = ∅ := Finset.eq_empty_of_forall_notMem (fun i => i.elim)
    conv_lhs => rw [MvPolynomial.vars_eq_empty_iff_eq_C.mp hp]
    conv_rhs => rw [MvPolynomial.vars_eq_empty_iff_eq_C.mp hp]
    simp
  obtain ⟨f, _, hf⟩ := Differential.exists_embedding_of_observable_jets j y
    (fun (_ : Unit) => id) (fun _ => D) (fun _ => E) rel obs
    (fun _ i => i.elim) (fun _ i => i.elim)
  exact ⟨f, hf ()⟩

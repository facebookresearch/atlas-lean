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

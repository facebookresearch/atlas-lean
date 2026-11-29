/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.LiftEigenvalues

#check @LiftEigenvalues.injective_lift_baseChange
#check @LiftEigenvalues.sub_mem_of_eigen
#check @IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq

open scoped TensorProduct

universe w

-- One endomorphism `T` with an eigenvector modulo `𝔪`: its eigenvalue lifts.
example {O M : Type*} (K : Type w) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup M] [Module O M] [Module.Free O M]
    [Module.Finite O M] (T : Module.End O M) (f : M)
    (hf : f ∉ IsLocalRing.maximalIdeal O • (⊤ : Submodule O M)) (c : O)
    (hc : T f - c • f ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O M)) :
    ∃ (K' : Type w) (_ : Field K') (O' : Subring K') (_ : IsDiscreteValuationRing O')
      (_ : Algebra O O') (f' : O' ⊗[O] M) (a' : O'), f' ≠ 0 ∧ T.baseChange O' f' = a' • f' ∧
        algebraMap O O' c - a' ∈ IsLocalRing.maximalIdeal O' := by
  obtain ⟨K', hF, -, -, -, O', hD, hA, -, -, -, -, f', hf'0, hf'⟩ :=
    IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq K {T}
      (fun S hS U hU => by rw [Set.mem_singleton_iff.1 hS, Set.mem_singleton_iff.1 hU])
      f hf (fun _ => c) (fun U hU => by rw [Set.mem_singleton_iff.1 hU]; exact hc)
  obtain ⟨a', h1, h2⟩ := hf' T rfl
  exact ⟨K', hF, O', hD, hA, f', a', hf'0, h1, h2⟩

-- The same in the `Module.End.HasEigenvector` form.
example {O M : Type*} (K : Type w) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup M] [Module O M] [Module.Free O M]
    [Module.Finite O M] (T : Module.End O M) (f : M)
    (hf : f ∉ IsLocalRing.maximalIdeal O • (⊤ : Submodule O M)) (c : O)
    (hc : T f - c • f ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O M)) :
    ∃ (K' : Type w) (_ : Field K') (O' : Subring K') (_ : IsDiscreteValuationRing O')
      (_ : Algebra O O') (f' : O' ⊗[O] M) (a' : O'),
        Module.End.HasEigenvector (T.baseChange O') a' f' ∧
          algebraMap O O' c - a' ∈ IsLocalRing.maximalIdeal O' := by
  obtain ⟨K', hF, -, -, -, O', hD, hA, -, -, -, -, f', -, hf'⟩ :=
    IsDiscreteValuationRing.exists_hasEigenvector_baseChange_residue_eq K {T}
      (fun S hS U hU => by rw [Set.mem_singleton_iff.1 hS, Set.mem_singleton_iff.1 hU])
      f hf (fun _ => c) (fun U hU => by rw [Set.mem_singleton_iff.1 hU]; exact hc)
  obtain ⟨a', h1, h2⟩ := hf' T rfl
  exact ⟨K', hF, O', hD, hA, f', a', h1, h2⟩

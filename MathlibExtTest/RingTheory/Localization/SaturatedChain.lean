/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Localization.SaturatedChain
import Mathlib.RingTheory.TensorProduct.Finite

/-! Tests for `MathlibExt.RingTheory.Localization.SaturatedChain`. -/

open TensorProduct

namespace MathlibExtTest.SaturatedChain

/-- The chain statement, in the generality of its hypotheses. -/
example {R M : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup M] [Module R M] [FiniteDimensional K (K ⊗[R] M)]
    (N : ℕ → Submodule R M) (hN : Antitone N)
    (hsat : ∀ n, Module.IsTorsionFree R (M ⧸ N n)) (hinf : ⨅ n, N n = ⊥) :
    ∃ n₀, ∀ n ≥ n₀, N n = ⊥ :=
  Submodule.exists_eq_bot_of_antitone_of_isTorsionFree_quotient K N hN hsat hinf

/-- Over `ℤ` with fraction field `ℚ`, the finiteness hypothesis on `ℤ²` is found by instance
search. -/
example (N : ℕ → Submodule ℤ (Fin 2 → ℤ)) (hN : Antitone N)
    (hsat : ∀ n, Module.IsTorsionFree ℤ ((Fin 2 → ℤ) ⧸ N n)) (hinf : ⨅ n, N n = ⊥) :
    ∃ n₀, ∀ n ≥ n₀, N n = ⊥ :=
  Submodule.exists_eq_bot_of_antitone_of_isTorsionFree_quotient ℚ N hN hsat hinf

/-- The fraction field may be any model, here `FractionRing R`. -/
example {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : ℕ → Submodule R M) (hN : Antitone N)
    (hsat : ∀ n, Module.IsTorsionFree R (M ⧸ N n)) (hinf : ⨅ n, N n = ⊥) :
    ∃ n₀, N n₀ = ⊥ := by
  obtain ⟨n₀, h⟩ :=
    Submodule.exists_eq_bot_of_antitone_of_isTorsionFree_quotient (FractionRing R) N hN hsat hinf
  exact ⟨n₀, h n₀ le_rfl⟩

/-- The saturation lemma, for the localization `LocalizedModule S M`. -/
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (S : Submonoid R)
    (P : Submodule R M) (hP : ∀ ⦃s : R⦄, s ∈ S → ∀ ⦃m : M⦄, s • m ∈ P → m ∈ P) (m : M)
    (hm : LocalizedModule.mkLinearMap S M m ∈
      P.localized' (Localization S) S (LocalizedModule.mkLinearMap S M)) : m ∈ P :=
  Submodule.mem_of_mem_localized'_of_smul_mem (Localization S) S _ hP hm

end MathlibExtTest.SaturatedChain

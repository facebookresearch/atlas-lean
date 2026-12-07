/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.AtPoint

@[expose] public section

open Filter Topology

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! At every point of `ℂⁿ`, the ring of convergent germs is a local Noetherian unique factorization
domain; in one variable it is a principal ideal domain. -/

example {n : ℕ} (a : Fin n → ℂ) (I : Ideal (holomorphicGermsAt a)) : I.FG :=
  IsNoetherian.noetherian I

example {n : ℕ} (a : Fin n → ℂ) {f : holomorphicGermsAt a} (hf : Irreducible f) : Prime f :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 hf

example {n : ℕ} (a : Fin n → ℂ) : IsLocalRing (holomorphicGermsAt a) :=
  inferInstance

example (a : Fin 1 → ℂ) (I : Ideal (holomorphicGermsAt a)) : I.IsPrincipal :=
  IsPrincipalIdealRing.principal I

/-! Translation sends the germ of `f` at `a` to the germ of `z ↦ f (z + a)` at `0`. -/

example {n : ℕ} (a : Fin (n + 1) → ℂ)
    (hf : AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ => z 0) a) :
    ((holomorphicGermsAt.equivAtZero a ⟨_, fun z => z 0, hf, rfl⟩ :
      holomorphicGerms (n + 1)) : Germ (𝓝 (0 : Fin (n + 1) → ℂ)) ℂ) =
      ((fun z => z 0 + a 0 : (Fin (n + 1) → ℂ) → ℂ) : Germ (𝓝 (0 : Fin (n + 1) → ℂ)) ℂ) :=
  holomorphicGermsAt.coe_equivAtZero_mk hf

/-! In one variable the ring of germs at any point is a discrete valuation ring, and at the origin
translation is the identity. -/

example (a : Fin 1 → ℂ) : IsDiscreteValuationRing (holomorphicGermsAt a) :=
  inferInstance

example {n : ℕ} (g : holomorphicGermsAt (0 : Fin n → ℂ)) :
    ((holomorphicGermsAt.equivAtZero 0 g : holomorphicGerms n) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = (g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) :=
  holomorphicGermsAt.coe_equivAtZero_zero g

end MathlibExtTest.SeveralComplexVariables

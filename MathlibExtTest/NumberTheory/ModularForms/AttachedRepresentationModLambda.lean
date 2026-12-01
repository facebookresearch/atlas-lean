/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationModLambda

open MetaMathlibExt.DeligneSerre67 MetaMathlibExt.CongruentForms CongruenceSubgroup
  ModularFormClass

-- `ε(p) p^(k-1)` lies in a subring containing the values of `ε`.
example (O : Subring ℂ) (ε : DirichletCharacter ℂ 4) (hε : ∀ d, ε d ∈ O) :
    ε (3 : ZMod 4) * (3 : ℂ) ^ (2 - 1) ∈ O := by
  simpa using mem_e (k := 2) hε 3

-- `heckeCoeff` when `p ∣ n`: at level `4`, `p = 3` and `n = 6`, it is `a₁₈ + ε(3) 3^(k-1) a₂`.
example {k : ℕ} (ε : DirichletCharacter ℂ 4) (f : ModularForm (Gamma1 4) (k : ℤ)) :
    heckeCoeff 4 ε f 3 6 =
      qCoeff f 18 + ε ((3 : ℕ) : ZMod 4) * ((3 : ℕ) : ℂ) ^ (k - 1) * qCoeff f 2 := by
  norm_num [heckeCoeff]

-- `heckeCoeff` when `p ∤ n`: at level `4`, `p = 3` and `n = 2`, it is `a₆` alone.
example {k : ℕ} (ε : DirichletCharacter ℂ 4) (f : ModularForm (Gamma1 4) (k : ℤ)) :
    heckeCoeff 4 ε f 3 2 = qCoeff f 6 := by
  norm_num [heckeCoeff]

-- A datum has positive weight: no form of weight `0` is one.
example (O : Subring ℂ) [IsLocalRing O] (ε : DirichletCharacter ℂ 4)
    (f : ModularForm (Gamma1 4) ((0 : ℕ) : ℤ)) (a : ℕ → IsLocalRing.ResidueField O) :
    ¬IsDatum O 4 3 0 ε f a :=
  fun h ↦ absurd h.1 (by norm_num)

-- The zero form is not a datum: a datum has a coefficient outside the maximal ideal.
example (O : Subring ℂ) [IsLocalRing O] (N ℓ k : ℕ) (ε : DirichletCharacter ℂ N)
    (a : ℕ → IsLocalRing.ResidueField O) :
    ¬IsDatum O N ℓ k ε (0 : ModularForm (Gamma1 N) (k : ℤ)) a := by
  rintro ⟨-, -, -, -, ⟨n, hn⟩, -⟩
  apply hn
  refine ⟨0, zero_mem _, ?_⟩
  simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero]

-- `k_f` contains the eigenvalue and the reduction of `ε(p)` at a good prime: `p = 5` for
-- `N = 4` and `ℓ = 3`.
example (O : Subring ℂ) [IsLocalRing O] (ε : DirichletCharacter ℂ 4) (hε : ∀ d, ε d ∈ O)
    (a : ℕ → IsLocalRing.ResidueField O) :
    a 5 ∈ kf O 4 3 ε a ∧
      IsLocalRing.residue O ⟨ε ((5 : ℕ) : ZMod 4), hε _⟩ ∈ kf O 4 3 ε a :=
  ⟨Subfield.subset_closure ⟨5, Nat.prime_five, by norm_num, Or.inl rfl⟩,
    Subfield.subset_closure ⟨5, Nat.prime_five, by norm_num, Or.inr ⟨_, rfl, rfl⟩⟩⟩

-- An attached representation has coefficient field `k_f`, and at a good prime its arithmetic
-- Frobenius elements have trace `a_p`.
example (O : Subring ℂ) [IsLocalRing O] {k : ℕ} (ε : DirichletCharacter ℂ 4)
    (a : ℕ → IsLocalRing.ResidueField O) {F : Type} [Field F] (ρ : GQ →* GL (Fin 2) F)
    (ι : F →+* IsLocalRing.ResidueField O) (h : IsAttached O 4 3 k ε a ρ ι)
    (𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (h𝔭 : 𝔭.IsMaximal)
    (h5 : 𝔭.under ℤ = Ideal.span {((5 : ℕ) : ℤ)}) (σ : GQ) (hσ : IsArithFrobAt ℤ σ 𝔭) :
    Set.range ι = kf O 4 3 ε a ∧ ι (ρ σ : Matrix (Fin 2) (Fin 2) F).trace = a 5 :=
  ⟨h.1, ((h.2.2.2 5 Nat.prime_five (by norm_num) 𝔭 h𝔭 h5).2 σ hσ).1⟩

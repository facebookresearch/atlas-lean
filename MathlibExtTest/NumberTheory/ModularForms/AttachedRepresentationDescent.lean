/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationDescent

open MetaMathlibExt.DeligneSerre67 MetaMathlibExt.CongruentForms

-- The absolute Galois group of `ℚ`, with its Krull topology.
local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

-- The map `GL₂(ℚ) → GL₂(ℝ)` is injective.
example : Function.Injective
    (Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)) :=
  glMap_injective (algebraMap ℚ ℝ)

-- The descent at level `4` and `ℓ = 3`: assuming Chebotarev, a semisimple representation over a
-- finite field with the traces and determinants of Théorème 6.7 at Frobenius elements gives a
-- representation over a field `F` with `ι(F) = k_f`, whose arithmetic Frobenius elements at `5`
-- have trace `a_5`.
example (hCheb : MetaMathlibExt.FrobeniusFillsImage.ChebotarevFrob) (O : Subring ℂ)
    [IsLocalRing O] {k : ℕ} {ε : DirichletCharacter ℂ 4} (hε : ∀ d, ε d ∈ O)
    (a : ℕ → IsLocalRing.ResidueField O) {K : Type} [Field K] [Finite K]
    (R : IsLocalRing.ResidueField O →+* K) (φ : GQ →* GL (Fin 2) K)
    [IsSemisimpleModule (MonoidAlgebra K GQ)
      (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) K).comp φ))]
    (hopen : IsOpen (φ.ker : Set GQ))
    (hφ : ∀ p : ℕ, p.Prime → ¬p ∣ 4 * 3 →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} →
        (∀ σ ∈ 𝔭.inertia GQ, φ σ = 1) ∧
        ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (φ σ : Matrix (Fin 2) (Fin 2) K).trace = R (a p) ∧
          ∃ y : O, (y : ℂ) = ε (p : ZMod 4) * (p : ℂ) ^ (k - 1) ∧
            (φ σ : Matrix (Fin 2) (Fin 2) K).det = R (IsLocalRing.residue O y)) :
    ∃ (F : Type) (_ : Field F) (ρ : GQ →* GL (Fin 2) F) (ι : F →+* IsLocalRing.ResidueField O),
      Set.range ι = kf O 4 3 ε a ∧
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {((5 : ℕ) : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          ι (ρ σ : Matrix (Fin 2) (Fin 2) F).trace = a 5 := by
  obtain ⟨F, _, ρ, ι, h⟩ := exists_isAttached_of_finite hCheb (by norm_num) hε a R φ hopen hφ
  exact ⟨F, _, ρ, ι, h.1, fun 𝔭 h𝔭 h5 σ hσ ↦
    ((h.2.2.2 5 Nat.prime_five (by norm_num) 𝔭 h𝔭 h5).2 σ hσ).1⟩

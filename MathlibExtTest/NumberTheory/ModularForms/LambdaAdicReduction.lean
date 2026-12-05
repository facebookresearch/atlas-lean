/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaAdicReduction

open MetaMathlibExt.DeligneSerre67 MetaMathlibExt.CongruentForms CongruenceSubgroup
  ModularFormClass

-- The absolute Galois group of `ℚ`, with its Krull topology.
local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

-- `toIntegralGL` maps back to the given matrix.
example {E : Type} [Field E] (OE : Subring E) (A : GL (Fin 2) E)
    (hA : A ∈ MetaMathlibExt.StableLattice.integralGL OE) :
    ((toIntegralGL OE A hA : GL (Fin 2) OE) : Matrix (Fin 2) (Fin 2) OE).map OE.subtype = A :=
  toIntegralGL_map OE A hA

-- At level `4`, `ℓ = 3` and weight `2`: the semisimplified reduction of a continuous
-- representation with the traces and determinants of (6.1.1) has open kernel, and its arithmetic
-- Frobenius elements at `5` have the reduced trace `a_5`.
example {O : Subring ℂ} [IsLocalRing O] {ε : DirichletCharacter ℂ 4} (a : ℕ → O) {E : Type}
    [Field E] [TopologicalSpace E] [IsTopologicalRing E] (OE : Subring E) [IsLocalRing OE]
    [IsPrincipalIdealRing OE] [IsFractionRing OE E] (hOE : IsOpen (OE : Set E))
    (hm : IsOpen (IsLocalRing.maximalIdeal OE : Set OE)) (j : O →+* OE) [IsLocalHom j]
    (ρ : GQ →* GL (Fin 2) E) (hρ : Continuous ρ)
    (hρp : ∀ p : ℕ, p.Prime → ¬p ∣ 4 * 3 →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} →
        (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
        ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ σ : Matrix (Fin 2) (Fin 2) E).trace = (j (a p) : E) ∧
          ∃ y : O, (y : ℂ) = ε (p : ZMod 4) * (p : ℂ) ^ (2 - 1) ∧
            (ρ σ : Matrix (Fin 2) (Fin 2) E).det = (j y : E)) :
    ∃ φ : GQ →* GL (Fin 2) (IsLocalRing.ResidueField OE), IsOpen (φ.ker : Set GQ) ∧
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {((5 : ℕ) : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (φ σ : Matrix (Fin 2) (Fin 2) _).trace =
            IsLocalRing.ResidueField.map j (IsLocalRing.residue O (a 5)) := by
  obtain ⟨φ, -, hopen, hφ⟩ :=
    exists_residual_of_lambdaAdic (N := 4) (ℓ := 3) (k := 2) a OE hOE hm j ρ hρ hρp
  exact ⟨φ, hopen, fun 𝔭 h𝔭 h5 σ hσ ↦
    ((hφ 5 Nat.prime_five (by norm_num) 𝔭 h𝔭 h5).2 σ hσ).1⟩

-- At level `4`, `ℓ = 3` and weight `2`, assuming `Deligne61` and Chebotarev: a nonzero eigenform
-- with eigenvalues in a discrete valuation ring with `3` in its maximal ideal has an attached
-- representation over a field `F` with `ι(F) = k_f`.
example (hDel : Deligne61) (hCheb : MetaMathlibExt.FrobeniusFillsImage.ChebotarevFrob)
    {ε : DirichletCharacter ℂ 4} (f : ModularForm (Gamma1 4) ((2 : ℕ) : ℤ)) (hf0 : f ≠ 0)
    (hfε : ModularForm.HasNebentypus ε f) (O : Subring ℂ) [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] (h3 : ((3 : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (hε : ∀ d, ε d ∈ O) (a : ℕ → O)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ 4 → ∀ n, heckeCoeff 4 ε f p n = a p * qCoeff f n) :
    ∃ (F : Type) (_ : Field F) (ι : F →+* IsLocalRing.ResidueField O),
      Set.range ι = kf O 4 3 ε (fun p ↦ IsLocalRing.residue O (a p)) := by
  obtain ⟨F, _, _, ι, h⟩ := exists_isAttached_of_eigenform hDel hCheb (k := 2) le_rfl f hf0 hfε
    O 3 Nat.prime_three h3 hε a ha
  exact ⟨F, _, ι, h.1⟩

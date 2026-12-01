/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CongruentDataModLambda

open MetaMathlibExt.DeligneSerre67

-- An inclusion of local subrings respecting maximal ideals is a local homomorphism.
example (O O' : Subring ℂ) [IsLocalRing O] [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) :
    IsLocalHom (Subring.inclusion hO) :=
  isLocalHom_inclusion hO hm

-- Under the residue-field embedding, for a character with values in `O`, the image of an
-- eigenvalue at a good prime (`p = 5` for `N = 4`, `ℓ = 3`) lies in the field `k_f` over `O'`.
example (O O' : Subring ℂ) [IsLocalRing O] [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) (ε : DirichletCharacter ℂ 4) (hε : ∀ d, ε d ∈ O)
    (a : ℕ → IsLocalRing.ResidueField O) :
    have := isLocalHom_inclusion hO hm
    IsLocalRing.ResidueField.map (Subring.inclusion hO) (a 5) ∈
      kf O' 4 3 ε (IsLocalRing.ResidueField.map (Subring.inclusion hO) ∘ a) := by
  intro _
  rw [← kf_map hO hm hε]
  exact Subfield.mem_map.2 ⟨a 5, Subfield.subset_closure ⟨5, Nat.prime_five, by norm_num,
    Or.inl rfl⟩, rfl⟩

-- An attached representation over `O` stays attached over `O'` through the residue-field
-- embedding, and its coefficient field is then `k_f` over `O'`.
example (O O' : Subring ℂ) [IsLocalRing O] [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) {N ℓ k : ℕ} (ε : DirichletCharacter ℂ N) (hε : ∀ d, ε d ∈ O)
    (a : ℕ → IsLocalRing.ResidueField O) {F : Type} [Field F] (ρ : GQ →* GL (Fin 2) F)
    (ι : F →+* IsLocalRing.ResidueField O) (h : IsAttached O N ℓ k ε a ρ ι) :
    have := isLocalHom_inclusion hO hm
    Set.range ((IsLocalRing.ResidueField.map (Subring.inclusion hO)).comp ι) =
      kf O' N ℓ ε (IsLocalRing.ResidueField.map (Subring.inclusion hO) ∘ a) := by
  intro _
  exact ((isAttached_map_iff hO hm hε ρ ι).1 h).1

-- A datum over `O` is a datum over `O'`, with the eigenvalues mapped to the larger residue field;
-- in particular it keeps a coefficient outside the maximal ideal of `O'`.
example (O O' : Subring ℂ) [IsLocalRing O] [IsLocalRing O'] (hO : O ≤ O')
    (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) {N ℓ k : ℕ} {ε : DirichletCharacter ℂ N}
    {f : ModularForm (CongruenceSubgroup.Gamma1 N) (k : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hD : IsDatum O N ℓ k ε f a) :
    ∃ n, ¬MetaMathlibExt.CongruentForms.InMax O' (ModularFormClass.qCoeff f n) :=
  (isDatum_map hO hm hD).2.2.2.2.1

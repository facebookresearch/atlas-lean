/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaAdicReduction
public import MathlibExt.NumberTheory.ModularForms.CongruentDataModLambda
public import MathlibExt.NumberTheory.ModularForms.EisensteinCongruentProduct
public import MathlibExt.NumberTheory.ModularForms.EigenvalueLiftModLambdaEll

/-!
# Théorème 6.7 of Deligne–Serre: representations mod `λ` of eigenforms mod `λ`

* `MetaMathlibExt.DeligneSerre67.exists_isAttached_of_isDatum`: a datum `(k, ε, f, (a_p))` mod `λ`
  has an attached representation `Gal(ℚ̄/ℚ) → GL₂(k_f)`, assuming Théorème 6.1, the Chebotarev
  density theorem.
-/

@[expose] public section


set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

open CongruentForms

theorem exists_isDatum_two_le {O : Subring ℂ} [IsLocalRing O] {N ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓO : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {k : ℕ} {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) (k : ℤ)} {a : ℕ → IsLocalRing.ResidueField O}
    (hD : IsDatum O N ℓ k ε f a) :
    ∃ f' : ModularForm (Gamma1 N) ((k + 4 * (ℓ - 1) : ℕ) : ℤ),
      IsDatum O N ℓ (k + 4 * (ℓ - 1)) ε f' a := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 := hℓ.two_le
  have hn : 3 ≤ 4 * (ℓ - 1) := by omega
  have hev : Even (4 * (ℓ - 1)) := ⟨2 * (ℓ - 1), by ring⟩
  obtain ⟨-, hmul⟩ := eisenstein_congruent_mul ℓ hn hev (dvd_mul_left _ _) O hℓO
  obtain ⟨hneb, -, hcong, -⟩ := hmul f hD.2.2.1 hD.2.2.2.1
  set g := f.mul ((ModularForm.E hn).restrict (Subgroup.map_le_range _ _))
  have hw : (k : ℤ) + ((4 * (ℓ - 1) : ℕ) : ℤ) = ((k + 4 * (ℓ - 1) : ℕ) : ℤ) := by push_cast; ring
  set f' : ModularForm (Gamma1 N) ((k + 4 * (ℓ - 1) : ℕ) : ℤ) := ModularForm.mcast hw g
  have hq : ∀ m, qCoeff f' m = qCoeff g m := fun m ↦ by
    simp only [f', qCoeff, ModularForm.coe_mcast]
  have hf' : ModularForm.HasNebentypus ε f' := by
    intro γ hγ τ
    simp only [f', ModularForm.mcast_apply]
    rw [hneb γ hγ τ]
    congr 3
  refine ⟨f', isDatum_of_congruent hD (by omega) hD.2.1 hf' (fun m ↦ ?_) fun p hp hpN ↦
    inMax_e_sub_e hℓ hℓO hD.1 (by omega) ?_ hD.2.1 hp hpN⟩
  · obtain ⟨y, hy, hyq⟩ := hcong m
    refine ⟨-y, neg_mem hy, ?_⟩
    rw [hq, Subring.coe_neg, hyq]
    ring
  · exact (Nat.modEq_iff_dvd' (by omega)).2 (by simp)

-- Suppose `ε` takes values in `O` and `ℓ` lies in the maximal ideal of `O'`. An attached
-- representation over a larger `O'` with `𝔪' ∩ O = 𝔪`, for eigenvalues reducing to the images of
-- the `a_p`, gives one over `O`.
theorem exists_isAttached_of_lift {O O' : Subring ℂ} [IsLocalRing O] [IsLocalRing O']
    (hO : O ≤ O') (hm : (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O) {N ℓ k : ℕ} {ε : DirichletCharacter ℂ N}
    (hε : ∀ d, ε d ∈ O) (hℓO : (ℓ : O') ∈ IsLocalRing.maximalIdeal O')
    {a : ℕ → IsLocalRing.ResidueField O} {a' : ℕ → IsLocalRing.ResidueField O'}
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → ∃ y : O, IsLocalRing.residue O y = a p ∧
      a' p = IsLocalRing.residue O' (Subring.inclusion hO y))
    {F : Type*} [Field F] (ρ : GQ →* GL (Fin 2) F) (ι' : F →+* IsLocalRing.ResidueField O')
    (h : IsAttached O' N ℓ k ε a' ρ ι') :
    ∃ ι : F →+* IsLocalRing.ResidueField O, IsAttached O N ℓ k ε a ρ ι := by
  have : IsLocalHom (Subring.inclusion hO) := ((IsLocalRing.local_hom_tfae _).out 5 1).mp hm
  set R := IsLocalRing.ResidueField.map (Subring.inclusion hO)
  have hε' : ∀ d, ε d ∈ O' := fun d ↦ hO (hε d)
  have ha' : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → a' p = (R ∘ a) p := fun p hp hpN ↦ by
    obtain ⟨y, hy, hy'⟩ := ha p hp hpN
    rw [hy', Function.comp_apply, ← hy, IsLocalRing.ResidueField.map_residue]
  have h1 : IsAttached O' N ℓ k ε (R ∘ a) ρ ι' :=
    ((kf_eq_and_isAttached_iff hℓO hε' hε' ha' fun p _ _ ↦
      ⟨0, Ideal.zero_mem _, by simp⟩).2 ρ ι').1 h
  have hrange : ∀ x, ι' x ∈ R.fieldRange := fun x ↦ by
    have hx : ι' x ∈ (kf O' N ℓ ε (R ∘ a) : Set _) := h1.1 ▸ Set.mem_range_self x
    rw [← kf_map hO hm hε, Subfield.coe_map] at hx
    obtain ⟨z, -, hz⟩ := hx
    exact RingHom.mem_fieldRange.2 ⟨z, hz⟩
  set ι : F →+* IsLocalRing.ResidueField O :=
    R.rangeRestrictFieldEquiv.symm.toRingHom.comp (ι'.codRestrict R.fieldRange hrange)
  have hι : R.comp ι = ι' := by
    ext x
    exact R.rangeRestrictFieldEquiv_apply_symm_apply _
  refine ⟨ι, (isAttached_map_iff hO hm hε ρ ι).2 ?_⟩
  rw [hι]
  exact h1

/-- **Théorème 6.7 of Deligne–Serre.** Let `O ⊂ ℂ` be a discrete valuation ring with finite residue
field `k_λ` of characteristic `ℓ` (for instance the valuation ring of a finite place `λ` above `ℓ`
of a number field `K ⊂ ℂ`), `N ≥ 1`, and `(k, ε, f, (a_p))` a datum (`IsDatum`): `k ≥ 1`, `ε` a
Dirichlet character mod `N` with values in `O`, `f` a modular form of type `(k, ε)` on `Γ₀(N)` with
coefficients in `O`, `f ≢ 0 (mod λ)`, and `T_p f ≡ a_p f (mod λ)` for every prime `p ∤ Nℓ`, with
`a_p ∈ k_λ`. Then there is a semisimple representation `ρ : Gal(ℚ̄/ℚ) → GL₂(k_f)`, continuous for
the discrete topology and unramified outside `Nℓ`, with `Tr ρ(Frob_p) = a_p` and
`det ρ(Frob_p) = ε(p) p^(k-1)` modulo `λ` for every `p ∤ Nℓ` (`IsAttached`), where `k_f ⊆ k_λ` is
generated by the `a_p` and the `ε(p)`.

The proof assumes Deligne–Serre's Théorème 6.1 (`Deligne61`, an existential weakening, see
`exists_isAttached_of_eigenform`) and the Chebotarev density theorem
(`FrobeniusFillsImage.ChebotarevFrob`). Following §6.8–6.12, it raises the weight with an
Eisenstein series congruent to `1` (§6.9), lifts to a true eigenform over a larger discrete
valuation ring (§6.10, `exists_eigenform_of_isDatum`), applies
`exists_isAttached_of_eigenform`, and returns to `O` and to weight `k` (§6.8).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Théorème 6.7 and §6.8–6.12, pp. 521–523. -/
theorem exists_isAttached_of_isDatum (hDel : Deligne61)
    (hCheb : FrobeniusFillsImage.ChebotarevFrob) {O : Subring ℂ}
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] {N ℓ : ℕ} [NeZero N]
    (hℓ : ℓ.Prime) (hℓO : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {k : ℕ} {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) (k : ℤ)} {a : ℕ → IsLocalRing.ResidueField O}
    (hD : IsDatum O N ℓ k ε f a) :
    ∃ (F : Type) (_ : Field F) (ρ : GQ →* GL (Fin 2) F)
      (ι : F →+* IsLocalRing.ResidueField O), IsAttached O N ℓ k ε a ρ ι := by
  have h2 := hℓ.two_le
  -- raise the weight to at least `2`
  obtain ⟨f₂, hD₂⟩ := exists_isDatum_two_le hℓ hℓO hD
  -- lift to a true eigenform
  obtain ⟨O', _, hO, hm, hfin, f', hf'ε, -, ⟨n₀, hn₀⟩, a', ha', hres⟩ :=
    exists_eigenform_of_isDatum hD₂
  have := hfin inferInstance
  have hf'0 : f' ≠ 0 := by
    rintro rfl
    exact hn₀ ⟨0, Ideal.zero_mem _, by rw [qCoeff_zero]; rfl⟩
  have hε' : ∀ d, ε d ∈ O' := fun d ↦ hO (hD.2.1 d)
  have hℓO' : (ℓ : O') ∈ IsLocalRing.maximalIdeal O' := by
    rw [← hm, Ideal.mem_comap] at hℓO
    simpa using hℓO
  -- the attached representation of the true eigenform
  obtain ⟨F, _, ρ, ι', hatt⟩ := exists_isAttached_of_eigenform hDel hCheb (by omega) f' hf'0 hf'ε
    O' ℓ hℓ hℓO' hε' a' ha'
  obtain ⟨ι, hatt₂⟩ := exists_isAttached_of_lift hO hm hD.2.1 hℓO' (fun p hp hpN ↦ by
    obtain ⟨y, hy, hya⟩ := hres p hp hpN
    exact ⟨y, hy, Ideal.Quotient.eq.2 hya⟩) ρ ι' hatt
  refine ⟨F, inferInstance, ρ, ι, ((kf_eq_and_isAttached_iff hℓO hD.2.1 hD.2.1
    (fun _ _ _ ↦ rfl) fun p hp hpN ↦ inMax_e_sub_e hℓ hℓO hD.1 (by omega) ?_ hD.2.1 hp hpN).2
      ρ ι).2 hatt₂⟩
  exact (Nat.modEq_iff_dvd' (by omega)).2 (by simp)

end MetaMathlibExt.DeligneSerre67

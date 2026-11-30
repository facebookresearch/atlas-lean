/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.NebentypusIntegralLattice
public import MathlibExt.NumberTheory.ModularForms.QCoeffExt

/-!
# Transport of `q`-expansion coefficients along additive maps

Under the integral structure `ModularForm.HasIntegralStructureGamma1 N k`, every modular form `f` of
weight `k` on `Γ₁(N)` is a combination `∑ cᵢ lᵢ` of forms `lᵢ` all of whose `Γ₀(N)`-translates have
integral `q`-expansions. For any additive map `Λ : ℂ → ℂ` the form `f_Λ = ∑ Λ(cᵢ) lᵢ` then has the
coefficients `Λ(aₙ)`, and so do its `Γ₀(N)`-translates
(`MetaMathlibExt.IntegralModelWeightOne.exists_coeffTransport`). Taking for `Λ` a ring homomorphism
`σ : ℂ →+* ℂ` gives the conjugate `σ(f)` of a Hecke eigenform of type `(k, ε)`, an eigenform of type
`(k, σ ∘ ε)` with eigenvalues `σ(a_p)`
(`MetaMathlibExt.IntegralModelWeightOne.exists_ringHom_conjugate_eigenform`).

* `MetaMathlibExt.IntegralModelWeightOne.diamondGamma0`: for `γ ∈ Γ₀(N)`, the form `f ∣[k] γ` on
  `Γ₁(N)`.
* `MetaMathlibExt.IntegralModelWeightOne.hasNebentypus_of_coeff`: transport of the type `(k, ε)`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

open scoped MatrixGroups ModularForm Pointwise

namespace MetaMathlibExt.IntegralModelWeightOne

open MetaMathlibExt.DeligneSerre67

variable {N : ℕ} {k : ℤ}

-- `Γ₀(N)` normalizes `Γ₁(N)`, as subgroups of `GL₂(ℝ)`.
theorem conjAct_smul_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) =
      ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹ •
        (Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, inv_inv,
    ConjAct.ofConjAct_toConjAct, inv_inv, ModularForm.conj_mem_map_Gamma1_iff hγ]

-- For `γ ∈ Γ₀(N)`, the form `f ∣[k] γ` on `Γ₁(N)` (the operator `R_d` of Deligne–Serre, `d` the
-- lower right entry of `γ`), for all modular forms on `Γ₁(N)`. Main's `CuspForm.diamondLinH k d`
-- uses the same normalisation (the slash action of the image in `GL₂(ℝ)` of an element of
-- `SL₂(ℤ)`), but acts on cusp forms only, for the group `GammaH M H` (built from `Γ₀(M)` and a
-- subgroup `H` of `(ZMod M)ˣ`, not syntactically `Gamma1 M`), and is indexed by `d : (ZMod M)ˣ`
-- through a chosen lift `gammaLift M d`; here the operator is indexed by `γ` itself.
noncomputable def diamondGamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (f : ModularForm (Gamma1 N) k) : ModularForm (Gamma1 N) k :=
  ModularForm.mcast rfl (ModularForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ γ))
    (hΓ := conjAct_smul_Gamma1 hγ)

theorem coe_diamondGamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (f : ModularForm (Gamma1 N) k) :
    ⇑(diamondGamma0 hγ f) = ⇑f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  ModularForm.coe_translate f _

-- The slash action of an element of `SL₂(ℤ)` commutes with complex scalars (Mathlib's
-- `ModularForm.SL_smul_slash`, for the image of `γ` in `GL₂(ℝ)`).
theorem smul_slash_mapGL (γ : SL(2, ℤ)) (c : ℂ) (F : UpperHalfPlane → ℂ) :
    (c • F) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      c • F ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  have h := ModularForm.SL_smul_slash k γ F c
  rw [ModularForm.SL_slash, ModularForm.SL_slash] at h
  exact h

-- `diamondGamma0` as a `ℂ`-linear map.
noncomputable def diamondGamma0Lin {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ModularForm (Gamma1 N) k →ₗ[ℂ] ModularForm (Gamma1 N) k where
  toFun := diamondGamma0 hγ
  map_add' f g := DFunLike.coe_injective <| by
    rw [FunLike.coe_add, coe_diamondGamma0, coe_diamondGamma0, coe_diamondGamma0,
      FunLike.coe_add, SlashAction.add_slash]
  map_smul' c f := DFunLike.coe_injective <| by
    rw [RingHom.id_apply, FunLike.coe_smul, coe_diamondGamma0, coe_diamondGamma0, FunLike.coe_smul,
      smul_slash_mapGL]

-- The `n`-th `q`-expansion coefficient, as a `ℂ`-linear functional: the coefficient of Mathlib's
-- `q`-expansion, linear by `qCoeff_add` and `qCoeff_smul`.
noncomputable def qCoeffLin (n : ℕ) : ModularForm (Gamma1 N) k →ₗ[ℂ] ℂ where
  toFun f := qCoeff f n
  map_add' f g := qCoeff_add f g n
  map_smul' c f := qCoeff_smul c f n

-- Mathlib's `CuspForm.toModularFormₗ` does not change the underlying function.
theorem coe_toModularFormₗ (h : CuspForm (Gamma1 N) k) : ⇑(CuspForm.toModularFormₗ h) = ⇑h :=
  funext (CuspForm.toModularFormₗ_apply h)

-- An additive map `Λ : ℂ → ℂ` satisfies `Λ (c * m) = Λ c * m` for integers `m`.
theorem map_mul_intCast (Λ : ℂ →+ ℂ) (c : ℂ) (m : ℤ) : Λ (c * m) = Λ c * m := by
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]

-- The forms all of whose `Γ₀(N)`-translates have integral `q`-expansions.
def IsIntegralGamma0 (F : UpperHalfPlane → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ n,
    ∃ m : ℤ, qCoeff (F ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n = m

-- The key computation: for a combination `f = ∑ cᵢ lᵢ` of integral forms and an additive `Λ`, the
-- form `∑ Λ(cᵢ) lᵢ` has the `Γ₀(N)`-translated coefficients `Λ` of those of `f`.
theorem qCoeff_slash_sum_map {m : ℕ} (c : Fin m → ℂ) (l : Fin m → ModularForm (Gamma1 N) k)
    (hl : ∀ i, IsIntegralGamma0 (N := N) (k := k) ⇑(l i)) (Λ : ℂ →+ ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (n : ℕ) :
    qCoeff (⇑(∑ i, Λ (c i) • l i) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n =
      Λ (qCoeff (⇑(∑ i, c i • l i) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n) := by
  have key : ∀ (d : Fin m → ℂ), qCoeff (⇑(∑ i, d i • l i) ∣[k]
      Matrix.SpecialLinearGroup.mapGL ℝ γ) n =
      ∑ i, d i * qCoeff (⇑(l i) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n := by
    intro d
    rw [← coe_diamondGamma0 hγ]
    change qCoeffLin n (diamondGamma0Lin hγ (∑ i, d i • l i)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [key, key, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨z, hz⟩ := hl i γ hγ n
  rw [hz, map_mul_intCast]

-- Membership in the subgroup generated by the `Λ(cᵢ)` of the coefficients of `∑ Λ(cᵢ) lᵢ`.
theorem qCoeff_sum_mem_closure {m : ℕ} (c : Fin m → ℂ) (l : Fin m → ModularForm (Gamma1 N) k)
    (hl : ∀ i, IsIntegralGamma0 (N := N) (k := k) ⇑(l i)) (n : ℕ) :
    qCoeff (⇑(∑ i, c i • l i)) n ∈ AddSubgroup.closure (Set.range c) := by
  change qCoeffLin n (∑ i, c i • l i) ∈ _
  simp only [map_sum, map_smul, smul_eq_mul]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨z, hz⟩ := hl i 1 (one_mem _) n
  rw [map_one, SlashAction.slash_one] at hz
  change c i * qCoeff (⇑(l i)) n ∈ _
  rw [hz, mul_comm, ← zsmul_eq_mul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) z

-- The coefficients of `f`, as `Γ₀(N)`-translate coefficients with `γ = 1`.
theorem qCoeff_slash_one (F : UpperHalfPlane → ℂ) (n : ℕ) :
    qCoeff (F ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℤ))) n = qCoeff F n := by
  rw [map_one, SlashAction.slash_one]

-- Transport of `q`-expansion coefficients: under the integral structure, a modular form `f` on
-- `Γ₁(N)` is a combination `∑ cᵢ lᵢ` of integral forms (cusp forms if `f` is one), and for every
-- additive `Λ : ℂ → ℂ` the form `∑ Λ(cᵢ) lᵢ` has the `Γ₀(N)`-translated coefficients `Λ` of those
-- of `f`, with coefficients in the subgroup generated by the `Λ(cᵢ)`.
theorem exists_coeffTransport (h : ModularForm.HasIntegralStructureGamma1 N k)
    (f : ModularForm (Gamma1 N) k) :
    ∃ (m : ℕ) (c : Fin m → ℂ), ∀ Λ : ℂ →+ ℂ, ∃ fΛ : ModularForm (Gamma1 N) k,
      (∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ n,
        qCoeff (⇑fΛ ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n =
          Λ (qCoeff (⇑f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n)) ∧
      (∀ n, qCoeff fΛ n ∈ AddSubgroup.closure (Set.range (Λ ∘ c))) ∧
      ((∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f) → ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑fΛ) := by
  by_cases hcusp : ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f
  · obtain ⟨g, hg⟩ := hcusp
    have hmem : g ∈ Submodule.span ℂ {f : CuspForm (Gamma1 N) k | ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
        ∀ n, ∃ m : ℤ, qCoeff (⇑f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) n =
          m} := by
      rw [h.2]; exact Submodule.mem_top
    obtain ⟨m, c, l, hcl⟩ := Submodule.mem_span_set'.mp hmem
    refine ⟨m, c, fun Λ => ?_⟩
    let l' : Fin m → ModularForm (Gamma1 N) k :=
      fun i => CuspForm.toModularFormₗ (l i : CuspForm _ k)
    have hl' : ∀ i, IsIntegralGamma0 (N := N) (k := k) ⇑(l' i) := fun i => by
      rw [show ⇑(l' i) = ⇑(l i : CuspForm (Gamma1 N) k) from coe_toModularFormₗ _]
      exact (l i).2
    have hf : f = ∑ i, c i • l' i := DFunLike.coe_injective <| by
      rw [← hg, ← hcl]
      simp only [FunLike.coe_sum, FunLike.coe_smul, l', coe_toModularFormₗ]
    refine ⟨∑ i, Λ (c i) • l' i, fun γ hγ n => ?_, fun n => ?_, fun _ => ?_⟩
    · rw [hf]; exact qCoeff_slash_sum_map c l' hl' Λ hγ n
    · exact qCoeff_sum_mem_closure (Λ ∘ c) l' hl' n
    · refine ⟨∑ i, Λ (c i) • (l i : CuspForm (Gamma1 N) k), ?_⟩
      simp only [FunLike.coe_sum, FunLike.coe_smul, l', coe_toModularFormₗ]
  · have hmem : f ∈ Submodule.span ℂ {f : ModularForm (Gamma1 N) k | ∀ γ : SL(2, ℤ),
        γ ∈ Gamma0 N → ∀ n, ∃ m : ℤ,
          qCoeff (⇑f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) n = m} := by
      rw [h.1]; exact Submodule.mem_top
    obtain ⟨m, c, l, hcl⟩ := Submodule.mem_span_set'.mp hmem
    refine ⟨m, c, fun Λ => ?_⟩
    have hl : ∀ i, IsIntegralGamma0 (N := N) (k := k) ⇑(l i : ModularForm (Gamma1 N) k) :=
      fun i => (l i).2
    refine ⟨∑ i, Λ (c i) • (l i : ModularForm (Gamma1 N) k), fun γ hγ n => ?_, fun n => ?_,
      fun hc => absurd hc hcusp⟩
    · rw [← hcl]; exact qCoeff_slash_sum_map c _ hl Λ hγ n
    · exact qCoeff_sum_mem_closure (Λ ∘ c) _ hl n

-- Transport of the type `(k, ε)`: if the `Γ₀(N)`-translated coefficients of `g` are those of `f`
-- under an additive `Λ` with `Λ(ε(d) x) = ε'(d) Λ(x)`, and `f` has type `(k, ε)`, then `g` has type
-- `(k, ε')`.
theorem hasNebentypus_of_coeff {f g : ModularForm (Gamma1 N) k} {ε ε' : DirichletCharacter ℂ N}
    (Λ : ℂ →+ ℂ) (hΛ : ∀ d x, Λ (ε d * x) = ε' d * Λ x)
    (hg : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ n,
      qCoeff (⇑g ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n =
        Λ (qCoeff (⇑f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ) n))
    (hf : ModularForm.HasNebentypus ε f) : ModularForm.HasNebentypus ε' g := by
  rw [ModularForm.hasNebentypus_iff_slash] at hf ⊢
  intro γ hγ
  have h1 : ∀ n, qCoeff g n = Λ (qCoeff f n) := fun n => by
    have := hg 1 (one_mem _) n
    rwa [qCoeff_slash_one, qCoeff_slash_one] at this
  have hd : diamondGamma0 hγ g = ε' ((γ 1 1 : ℤ) : ZMod N) • g := by
    refine ModularFormClass.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma1 N) fun n => ?_
    rw [coe_diamondGamma0, hg γ hγ n, hf γ hγ, ← FunLike.coe_smul, qCoeff_smul, qCoeff_smul, hΛ,
      h1]
  rw [← coe_diamondGamma0 hγ, hd, FunLike.coe_smul]

/-- **Galois conjugates of Hecke eigenforms on `Γ₁(N)`.** Assume the integral structure
`ModularForm.HasIntegralStructureGamma1 N k`: the modular forms and the cusp forms of weight $k$ on
$\Gamma_1(N)$ are spanned by forms all of whose $\Gamma_0(N)$-translates have integral
$q$-expansions. Let $\sigma : \mathbb{C} \to \mathbb{C}$ be a ring homomorphism (for instance an
automorphism of the field $\mathbb{C}$), and let $f = \sum a_n q^n$ be a modular form of type
$(k, \varepsilon)$ on $\Gamma_0(N)$ which is an eigenform of the Hecke operators $T_p$, $p \nmid N$,
with eigenvalues $a(p)$, in the form of its $q$-coefficients
$a_{pn} + \varepsilon(p)\,p^{k-1} a_{n/p} = a(p)\,a_n$. Then there is a modular form
$\sigma(f) = \sum \sigma(a_n) q^n$ of weight $k$ on $\Gamma_1(N)$; it has type
$(k, \sigma \circ \varepsilon)$, it is an eigenform of the $T_p$, $p \nmid N$, with eigenvalues
$\sigma(a(p))$, it is nonzero if $f$ is, and it is a cusp form if $f$ is.

Write $f = \sum c_i \ell_i$ with the $\ell_i$ integral (cusp forms when $f$ is one); then
$\sigma(f) = \sum \sigma(c_i) \ell_i$, and the same computation on the $\Gamma_0(N)$-translates
gives $\sigma(f)|R_d = \sigma(\varepsilon(d))\,\sigma(f)$ (`exists_coeffTransport`,
`hasNebentypus_of_coeff`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 2.7, (2.7.4), and its proof, p. 512. -/
theorem exists_ringHom_conjugate_eigenform (h : ModularForm.HasIntegralStructureGamma1 N k)
    (σ : ℂ →+* ℂ) {ε : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) k}
    (hf : ModularForm.HasNebentypus ε f) {a : ℕ → ℂ}
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (p : ℂ) ^ (k - 1) * (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    ∃ g : ModularForm (Gamma1 N) k, (∀ n, qCoeff g n = σ (qCoeff f n)) ∧
      ModularForm.HasNebentypus (ε.ringHomComp σ) g ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + ε.ringHomComp σ (p : ZMod N) *
        (p : ℂ) ^ (k - 1) * (if p ∣ n then qCoeff g (n / p) else 0) = σ (a p) * qCoeff g n) ∧
      (f ≠ 0 → g ≠ 0) ∧
      ((∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑g) := by
  obtain ⟨m, c, hc⟩ := exists_coeffTransport h f
  obtain ⟨g, hg, -, hcusp⟩ := hc σ.toAddMonoidHom
  have h1 : ∀ n, qCoeff g n = σ (qCoeff f n) := fun n => by
    have := hg 1 (one_mem _) n
    rwa [qCoeff_slash_one, qCoeff_slash_one] at this
  refine ⟨g, h1, hasNebentypus_of_coeff σ.toAddMonoidHom (fun d x => ?_) hg hf,
    fun p hp hpN n => ?_, fun hf0 hg0 => hf0 (ModularFormClass.eq_of_forall_qCoeff_eq
      (one_mem_strictPeriods_Gamma1 N) fun n => ?_), hcusp⟩
  · simp [MulChar.ringHomComp_apply]
  · have := congrArg σ (ha p hp hpN n)
    simp only [MulChar.ringHomComp_apply, h1]
    split_ifs with hpn
    · simpa [map_zpow₀, hpn] using this
    · simpa [hpn] using this
  · have := h1 n
    rw [hg0, qCoeff_zero] at this
    rw [qCoeff_zero]
    exact (map_eq_zero σ).mp this.symm

end MetaMathlibExt.IntegralModelWeightOne

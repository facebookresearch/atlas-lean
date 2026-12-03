/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import MathlibExt.NumberTheory.ModularForms.CuspFormDecayAtCusps
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon

/-!
# Constant terms of a modular form on `Γ₁(N)` at the cusps

For a modular form `f` of weight `k` on `Γ₁(N)` and `σ ∈ SL(2, ℤ)`, the constant term of `f` at the
cusp `σ ∞`, with scaling matrix `σ`, is `UpperHalfPlane.valueAtInfty (f ∣[k] σ)`. For `N > 0` the
function `f ∣[k] σ` has a limit at `i∞`, and the constant term is that limit.

* `ModularForm.cuspConstTerm f σ`: the value `UpperHalfPlane.valueAtInfty (f ∣[k] σ)`, defined for
  every `N`; for `N > 0` it is the limit of `f ∣[k] σ` at `i∞`, and it is linear in `f`.
* `ModularForm.cuspConstTerm_eq_of_bottomRow`: it depends only on the bottom row of `σ` modulo `N`.
* `ModularForm.cuspConstTerm_mul_of_hasNebentypus`: for `N > 0`, `f` of type `(k, ε)` and
  `γ ∈ Γ₀(N)`, the constant term at `γ σ ∞` is `ε(d_γ)` times that at `σ ∞`.
* `ModularForm.exists_cuspForm_of_cuspConstTerm_eq_zero`: for `N > 0`, a modular form whose constant
  terms at all the cusps vanish is a cusp form.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Topology

namespace ModularForm

variable {N : ℕ} {k : ℤ}

-- Slashing by an upper triangular matrix of positive determinant multiplies a limit at `i∞` by
-- `det(g)^(k-1) g₂₂^(-k)`.
theorem tendsto_slash_of_upper {F : ℍ → ℂ} {L : ℂ} (hF : Tendsto F atImInfty (𝓝 L))
    {g : GL (Fin 2) ℝ} (hg : g 1 0 = 0) (hdet : 0 < g.det.val) :
    Tendsto (F ∣[k] g) atImInfty
      (𝓝 ((g.det.val : ℂ) ^ (k - 1) * ((g 1 1 : ℝ) : ℂ) ^ (-k) * L)) := by
  have h := (hF.comp (tendsto_smul_atImInfty hg)).const_mul
    ((g.det.val : ℂ) ^ (k - 1) * ((g 1 1 : ℝ) : ℂ) ^ (-k))
  refine h.congr fun τ => ?_
  simp only [Function.comp_apply, slash_apply, σ, hdet, ite_true, denom, hg,
    Complex.ofReal_zero, zero_mul, zero_add, abs_of_pos hdet, ContinuousAlgEquiv.refl_apply]
  ring

/-- **The constant term of a modular form on `Γ₁(N)` at the cusp `σ ∞`, with scaling matrix `σ`.**
For a modular form $f$ of weight $k$ on $\Gamma_1(N)$ and $\sigma \in \mathrm{SL}_2(\mathbb{Z})$,
this is the value `UpperHalfPlane.valueAtInfty` of $f|_k\sigma$ at $i\infty$, defined for every
$N$. For $N > 0$ it is the limit of $(f|_k\sigma)(\tau)$ as $\operatorname{Im}\tau \to \infty$
(`ModularForm.tendsto_cuspConstTerm`), that is, the constant term $a_0(f|_k\sigma)$ of the
$q$-expansion of $f|_k\sigma$; for $\sigma = 1$ it is then the constant term of $f$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.2, (1.2.3), p. 508, for the expansions of the $f|_k\sigma$ at the cusps. -/
noncomputable def cuspConstTerm (f : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ)) : ℂ :=
  valueAtInfty (⇑f ∣[k] σ)

-- `f ∣[k] σ` tends to `cuspConstTerm f σ` at `i∞`.
theorem tendsto_cuspConstTerm [NeZero N] (f : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ)) :
    Tendsto (⇑f ∣[k] σ) atImInfty (𝓝 (cuspConstTerm f σ)) := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h := ModularFormClass.tendsto_atImInfty
    (translate f (Matrix.SpecialLinearGroup.mapGL ℝ σ)) hpos
    (CuspForm.natCast_mem_strictPeriods_conj N σ)
  rw [coe_translate] at h
  change Tendsto (⇑f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ σ)) atImInfty
    (𝓝 (valueAtInfty (⇑f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ σ))))
  rw [valueAtInfty, h.limUnder_eq]
  exact h

-- The value at `i∞` of a function with a limit there.
theorem valueAtInfty_eq_of_tendsto {F : ℍ → ℂ} {L : ℂ} (h : Tendsto F atImInfty (𝓝 L)) :
    valueAtInfty F = L :=
  h.limUnder_eq

-- The constant term is additive in `f`.
theorem cuspConstTerm_add [NeZero N] (f g : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ)) :
    cuspConstTerm (f + g) σ = cuspConstTerm f σ + cuspConstTerm g σ := by
  refine valueAtInfty_eq_of_tendsto ?_
  rw [FunLike.coe_add, SlashAction.add_slash]
  exact (tendsto_cuspConstTerm f σ).add (tendsto_cuspConstTerm g σ)

-- The constant term is `ℂ`-homogeneous in `f`.
theorem cuspConstTerm_smul [NeZero N] (c : ℂ) (f : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ)) :
    cuspConstTerm (c • f) σ = c * cuspConstTerm f σ := by
  refine valueAtInfty_eq_of_tendsto ?_
  rw [FunLike.coe_smul, SL_smul_slash]
  exact (tendsto_cuspConstTerm f σ).const_mul c

-- `f ∣[k] γ = f` for `γ ∈ Γ₁(N)`.
theorem slash_eq_self_of_mem_Gamma1 (f : ModularForm (Gamma1 N) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) : ⇑f ∣[k] γ = ⇑f := by
  funext τ
  rw [SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ τ, mul_comm, ← mul_assoc,
    ← zpow_add₀ (denom_ne_zero _ τ), neg_add_cancel, zpow_zero, one_mul]

-- The constant term at `γ σ ∞`, `γ ∈ Γ₁(N)`, is the one at `σ ∞`.
theorem cuspConstTerm_mul_left (f : ModularForm (Gamma1 N) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) (σ : SL(2, ℤ)) : cuspConstTerm f (γ * σ) = cuspConstTerm f σ := by
  rw [cuspConstTerm, cuspConstTerm, SlashAction.slash_mul, slash_eq_self_of_mem_Gamma1 f hγ]

-- The constant term at `σ Tᵐ ∞` is the one at `σ ∞`: `Tᵐ` translates by `m`.
theorem cuspConstTerm_mul_T_zpow [NeZero N] (f : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ))
    (m : ℤ) : cuspConstTerm f (σ * ModularGroup.T ^ m) = cuspConstTerm f σ := by
  refine valueAtInfty_eq_of_tendsto ?_
  have e : ∀ i j, (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m) :
      Matrix (Fin 2) (Fin 2) ℝ) i j = (((ModularGroup.T ^ m : SL(2, ℤ)) i j : ℤ) : ℝ) := by
    intro i j
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rfl
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m)).det.val = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.det_coe]
  have h := tendsto_slash_of_upper (k := k) (tendsto_cuspConstTerm f σ)
    (g := Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m))
    (by rw [e, ModularGroup.coe_T_zpow]; simp) (by rw [hdet]; exact one_pos)
  rw [hdet, e, ModularGroup.coe_T_zpow] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_one, Complex.ofReal_one, one_zpow, one_mul] at h
  rw [SlashAction.slash_mul]
  exact h

-- For `f` of type `(k, ε)` and `γ ∈ Γ₀(N)`, `f ∣[k] γ = ε(d_γ) f`, so the constant term at
-- `γ σ ∞` is `ε(d_γ)` times the one at `σ ∞`.
theorem cuspConstTerm_mul_of_hasNebentypus [NeZero N] {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) k} (hf : HasNebentypus ε f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (σ : SL(2, ℤ)) :
    cuspConstTerm f (γ * σ) = ε ((γ 1 1 : ℤ) : ZMod N) * cuspConstTerm f σ := by
  have hslash : ⇑f ∣[k] γ = ε ((γ 1 1 : ℤ) : ZMod N) • ⇑f := by
    funext τ
    have hd : denom γ τ = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
      simp [denom]
    have hD : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := hd ▸ denom_ne_zero _ τ
    rw [SL_slash_apply, hf γ hγ τ, Pi.smul_apply, smul_eq_mul, hd, zpow_neg]
    field_simp
  refine valueAtInfty_eq_of_tendsto ?_
  rw [SlashAction.slash_mul, hslash, SL_smul_slash]
  exact (tendsto_cuspConstTerm f σ).const_mul _

-- Two elements of `SL(2, ℤ)` with the same bottom row modulo `N` differ by an element of `Γ₁(N)`.
theorem mul_inv_mem_Gamma1_of_bottomRow {σ σ' : SL(2, ℤ)}
    (h10 : ((σ' 1 0 : ℤ) : ZMod N) = σ 1 0) (h11 : ((σ' 1 1 : ℤ) : ZMod N) = σ 1 1) :
    σ' * σ⁻¹ ∈ Gamma1 N := by
  have hdet := σ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have e : ∀ i j, (σ' * σ⁻¹ : SL(2, ℤ)) i j =
      (σ' i 0 * σ 1 1 - σ' i 1 * σ 1 0) * (if j = 0 then 1 else 0) +
        (-(σ' i 0 * σ 0 1) + σ' i 1 * σ 0 0) * (if j = 1 then 1 else 0) := by
    intro i j
    fin_cases j
    · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
      ring
    · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
  have h0 := congrArg (Int.cast : ℤ → ZMod N) hdet
  have hc : (((σ' * σ⁻¹ : SL(2, ℤ)) 1 0 : ℤ) : ZMod N) = 0 := by
    rw [e 1 0]
    push_cast
    simp only [mul_one, mul_zero, add_zero]
    rw [h10, h11]
    ring
  have hd : (((σ' * σ⁻¹ : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) = 1 := by
    rw [e 1 1]
    push_cast at h0 ⊢
    simp only [mul_zero, zero_add, mul_one]
    rw [h10, h11]
    linear_combination h0
  have hγdet := (σ' * σ⁻¹ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hγdet
  have hγ0 := congrArg (Int.cast : ℤ → ZMod N) hγdet
  push_cast at hγ0
  rw [hc, hd] at hγ0
  rw [Gamma1_mem]
  exact ⟨by linear_combination hγ0, hd, hc⟩

-- The constant term at `σ ∞` depends only on the bottom row of `σ` modulo `N`.
theorem cuspConstTerm_eq_of_bottomRow (f : ModularForm (Gamma1 N) k) {σ σ' : SL(2, ℤ)}
    (h10 : ((σ' 1 0 : ℤ) : ZMod N) = σ 1 0) (h11 : ((σ' 1 1 : ℤ) : ZMod N) = σ 1 1) :
    cuspConstTerm f σ' = cuspConstTerm f σ := by
  rw [← cuspConstTerm_mul_left f (mul_inv_mem_Gamma1_of_bottomRow h10 h11) σ,
    inv_mul_cancel_right]

/-- **A modular form whose constant terms at all the cusps vanish is a cusp form.** Let $N > 0$ and
let $f$ be a modular form of weight $k$ on $\Gamma_1(N)$ such that $f|_k\sigma$ tends to $0$ at
$i\infty$ for every $\sigma \in \mathrm{SL}_2(\mathbb{Z})$, that is, every constant term
`ModularForm.cuspConstTerm f σ` vanishes. Then $f$ is a cusp form: every cusp of $\Gamma_1(N)$ is
$\sigma\infty$ for some $\sigma \in \mathrm{SL}_2(\mathbb{Z})$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.2, p. 508 ("Lorsque, dans (1.2.3), on remplace « exposants ≥ 0 » par
« exposants > 0 », on obtient la notion de forme modulaire parabolique"). -/
theorem exists_cuspForm_of_cuspConstTerm_eq_zero [NeZero N] (f : ModularForm (Gamma1 N) k)
    (h : ∀ σ : SL(2, ℤ), cuspConstTerm f σ = 0) : ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f :=
  ⟨{ toSlashInvariantForm := f.toSlashInvariantForm
     holo' := f.holo'
     zero_at_cusps' := fun {c} hc => by
       rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
       refine (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun σ _ => ?_
       have hσ := tendsto_cuspConstTerm f σ
       rw [h σ] at hσ
       exact hσ }, rfl⟩

end ModularForm

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspConstantTerm
public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.SLTwoZModSurjective

/-!
# Constant terms at the cusps as a function of the bottom row

The constant term of a modular form `f` on `Γ₁(N)` at the cusp `σ ∞` depends only on the bottom row
of `σ` modulo `N` (`ModularForm.cuspConstTerm_eq_of_bottomRow`).

* `ModularForm.cuspConstFun f`: these numbers as a function on `ZMod N × ZMod N`, `0` at a pair
  that is not such a bottom row, linear in `f`.
* `ModularForm.cuspConstFun_unit_smul`: for `f` of type `(k, ε)`, multiplying the bottom row by a
  unit `u` multiplies the constant term by `ε(u)`.
* `ModularForm.cuspConstFun_add_mul`: the value at `(c, d + m c)` is the value at `(c, d)`.
* `ModularForm.exists_cuspForm_of_cuspConstFun_eq_zero`: if the function vanishes, `f` is a cusp
  form.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace ModularForm

variable {N : ℕ} {k : ℤ}

open scoped Classical in
/-- **The constant terms of a modular form on `Γ₁(N)`, as a function of the bottom row.** For a
modular form $f$ of weight $k$ on $\Gamma_1(N)$ and $v \in (\mathbb{Z}/N\mathbb{Z})^2$, the value
at $v$ is the constant term `ModularForm.cuspConstTerm f σ_v` of $f|_k\sigma_v$ for a chosen
$\sigma_v \in \mathrm{SL}_2(\mathbb{Z})$ whose bottom row reduces to $v$ modulo $N$, and $0$ if
there is no such $\sigma_v$. It is linear in $f$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.2, (1.2.3), and §1.4, p. 508. -/
noncomputable def cuspConstFun [NeZero N] :
    ModularForm (Gamma1 N) k →ₗ[ℂ] (ZMod N × ZMod N → ℂ) where
  toFun f v := if h : ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = v then
    cuspConstTerm f h.choose else 0
  map_add' f g := by
    funext v
    simp only [Pi.add_apply]
    split_ifs <;> simp [cuspConstTerm_add]
  map_smul' c f := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [cuspConstTerm_smul]

/-- At the bottom row of `σ ∈ SL(2, ℤ)` modulo `N`, the value of `cuspConstFun f` is the constant
term `cuspConstTerm f σ` at `σ ∞`: the value does not depend on the choice of the matrix with that
bottom row. -/
theorem cuspConstFun_bottomRow [NeZero N] (f : ModularForm (Gamma1 N) k) (σ : SL(2, ℤ)) :
    cuspConstFun f (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = cuspConstTerm f σ := by
  have h : ∃ σ' : SL(2, ℤ), (((σ' 1 0 : ℤ) : ZMod N), ((σ' 1 1 : ℤ) : ZMod N)) =
      (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) := ⟨σ, rfl⟩
  simp only [cuspConstFun, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
  exact cuspConstTerm_eq_of_bottomRow f (Prod.ext_iff.mp h.choose_spec).1
    (Prod.ext_iff.mp h.choose_spec).2

/-- At a pair `v ∈ (ℤ/Nℤ)²` that is not the bottom row modulo `N` of any element of `SL(2, ℤ)`,
the value of `cuspConstFun f` is `0`. -/
theorem cuspConstFun_of_not_exists [NeZero N] (f : ModularForm (Gamma1 N) k)
    {v : ZMod N × ZMod N}
    (hv : ¬ ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = v) :
    cuspConstFun f v = 0 := by
  simp only [cuspConstFun, LinearMap.coe_mk, AddHom.coe_mk, hv, ↓reduceDIte]

/-- For a unit `u` modulo `N`, there is `γ ∈ Γ₀(N)` whose lower right entry is `u` modulo `N`. -/
theorem exists_mem_Gamma0_of_unit [NeZero N] (u : (ZMod N)ˣ) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧ ((γ 1 1 : ℤ) : ZMod N) = u := by
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCastRingHom_zmod_surjective N
    ⟨!![((u⁻¹ : (ZMod N)ˣ) : ZMod N), 0; 0, (u : ZMod N)], by simp [Matrix.det_fin_two]⟩
  have e : ∀ i j, ((γ i j : ℤ) : ZMod N) =
      (!![((u⁻¹ : (ZMod N)ˣ) : ZMod N), 0; 0, (u : ZMod N)] : Matrix (Fin 2) (Fin 2) _) i j :=
    fun i j => by
      have h := congrArg (fun A : SL(2, ZMod N) => (A : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) hγ
      simpa using h
  exact ⟨γ, Gamma0_mem.mpr (by simpa using e 1 0), by simpa using e 1 1⟩

/-- **Constant terms of a form of type `(k, ε)` under a unit.** If $f$ has type $(k, \varepsilon)$
on $\Gamma_0(N)$ and $u \in (\mathbb{Z}/N\mathbb{Z})^\times$, then for every
$v \in (\mathbb{Z}/N\mathbb{Z})^2$ the value of `cuspConstFun f` at $uv$ is $\varepsilon(u)$ times
its value at $v$. At a bottom row $v = (c, d)$ this holds because, for $\gamma \in \Gamma_0(N)$
with lower right entry $u$ modulo $N$, $f|_k\gamma\sigma = \varepsilon(u) f|_k\sigma$; when $v$ is
not a bottom row, neither is $uv$, and both values are $0$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.4 and §1.5, pp. 508–509. -/
theorem cuspConstFun_unit_smul [NeZero N] {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) k} (hf : HasNebentypus ε f) (u : (ZMod N)ˣ)
    (v : ZMod N × ZMod N) : cuspConstFun f ((u : ZMod N) • v) = ε u * cuspConstFun f v := by
  have key : ∀ (w : (ZMod N)ˣ) (σ : SL(2, ℤ)), ∃ σ' : SL(2, ℤ),
      (((σ' 1 0 : ℤ) : ZMod N), ((σ' 1 1 : ℤ) : ZMod N)) =
        (w : ZMod N) • (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) ∧
      cuspConstTerm f σ' = ε w * cuspConstTerm f σ := by
    intro w σ
    obtain ⟨γ, hγ, hγw⟩ := exists_mem_Gamma0_of_unit w
    refine ⟨γ * σ, ?_, by rw [cuspConstTerm_mul_of_hasNebentypus hf hγ, hγw]⟩
    have h10 : ((γ 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hγ
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hγw]
  by_cases hv : ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = v
  · obtain ⟨σ, rfl⟩ := hv
    obtain ⟨σ', hσ', hc⟩ := key u σ
    rw [← hσ', cuspConstFun_bottomRow, cuspConstFun_bottomRow, hc]
  · have hv' : ¬ ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) =
        (u : ZMod N) • v := by
      rintro ⟨σ, hσ⟩
      obtain ⟨σ', hσ', -⟩ := key u⁻¹ σ
      exact hv ⟨σ', by rw [hσ', hσ, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_smul]⟩
    rw [cuspConstFun_of_not_exists f hv, cuspConstFun_of_not_exists f hv', mul_zero]

/-- For every `v = (c, d) ∈ (ℤ/Nℤ)²` and `m ∈ ℤ/Nℤ`, the value of `cuspConstFun f` at
`(c, d + m c)` is its value at `(c, d)`; at a bottom row this comes from `σ ↦ σ Tᵐ`. -/
theorem cuspConstFun_add_mul [NeZero N] (f : ModularForm (Gamma1 N) k) (v : ZMod N × ZMod N)
    (m : ZMod N) : cuspConstFun f (v.1, v.2 + m * v.1) = cuspConstFun f v := by
  have key : ∀ (m : ZMod N) (σ : SL(2, ℤ)), ∃ σ' : SL(2, ℤ),
      (((σ' 1 0 : ℤ) : ZMod N), ((σ' 1 1 : ℤ) : ZMod N)) =
        (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N) + m * ((σ 1 0 : ℤ) : ZMod N)) ∧
      cuspConstTerm f σ' = cuspConstTerm f σ := by
    intro m σ
    refine ⟨σ * ModularGroup.T ^ (m.val : ℤ), ?_, cuspConstTerm_mul_T_zpow f σ _⟩
    simp [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  by_cases hv : ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = v
  · obtain ⟨σ, rfl⟩ := hv
    obtain ⟨σ', hσ', hc⟩ := key m σ
    rw [← hσ', cuspConstFun_bottomRow, cuspConstFun_bottomRow, hc]
  · have hv' : ¬ ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) =
        (v.1, v.2 + m * v.1) := by
      rintro ⟨σ, hσ⟩
      obtain ⟨σ', hσ', -⟩ := key (-m) σ
      exact hv ⟨σ', by
        rw [hσ']
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hσ
        simp only at h1 h2
        ext
        · exact h1
        · simp only
          rw [h2, h1]
          ring⟩
    rw [cuspConstFun_of_not_exists f hv, cuspConstFun_of_not_exists f hv']

/-- Let `N > 0`. If `cuspConstFun f` vanishes, the modular form `f` on `Γ₁(N)` is a cusp form. -/
theorem exists_cuspForm_of_cuspConstFun_eq_zero [NeZero N] (f : ModularForm (Gamma1 N) k)
    (h : cuspConstFun f = 0) : ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f :=
  exists_cuspForm_of_cuspConstTerm_eq_zero f fun σ => by
    rw [← cuspConstFun_bottomRow, h, Pi.zero_apply]

end ModularForm

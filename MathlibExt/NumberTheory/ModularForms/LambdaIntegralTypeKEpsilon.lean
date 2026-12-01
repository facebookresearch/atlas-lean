/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FiniteDimensionalArithmetic
public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationModLambda
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# `λ`-integral modular forms of type `(k, ε)`

* `MetaMathlibExt.DeligneSerre67.lambdaIntegral`: the `O`-module of modular forms of type `(k, ε)`
  with coefficients in a subring `O ⊂ ℂ`.
* `MetaMathlibExt.DeligneSerre67.lambdaIntegral_properties`: for a discrete valuation subring
  `O`, it is a free `O`-module of finite type, and `f ∈ 𝔪 M` if and only if all coefficients of
  `f` lie in `𝔪`.
-/

@[expose] public section


set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

open CongruentForms

variable (O : Subring ℂ) (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N)

-- `1` is a strict period of `Γ₁(N)`.
theorem one_mem_strictPeriods_Gamma1 :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [CongruenceSubgroup.strictPeriods_Gamma1]

variable {N k} in
-- The `q`-expansion coefficients are linear.
theorem qCoeff_smul (c : ℂ) (f : ModularForm (Gamma1 N) k) (n : ℕ) :
    qCoeff ⇑(c • f) n = c * qCoeff f n := by
  simp only [qCoeff, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1 N), map_smul, smul_eq_mul]

variable {N k} in
theorem qCoeff_add (f g : ModularForm (Gamma1 N) k) (n : ℕ) :
    qCoeff ⇑(f + g) n = qCoeff f n + qCoeff g n := by
  simp only [qCoeff, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1 N) f g, map_add]

variable {N k} in
theorem qCoeff_zero (n : ℕ) : qCoeff ⇑(0 : ModularForm (Gamma1 N) k) n = 0 := by
  have := qCoeff_smul (0 : ℂ) (0 : ModularForm (Gamma1 N) k) n
  rwa [zero_smul, zero_mul] at this

-- The `λ`-integral modular forms of type `(k, ε)`: those with all `q`-expansion coefficients
-- in `O`, as an `O`-submodule.
def lambdaIntegral : Submodule O (ModularForm (Gamma1 N) k) where
  carrier := {f | ModularForm.HasNebentypus ε f ∧ ∀ n, qCoeff f n ∈ O}
  add_mem' {f g} hf hg := ⟨(ModularForm.typeSubmodule N k ε).add_mem hf.1 hg.1, fun n ↦ by
    rw [qCoeff_add]; exact O.add_mem (hf.2 n) (hg.2 n)⟩
  zero_mem' := ⟨(ModularForm.typeSubmodule N k ε).zero_mem, fun n ↦ by
    rw [qCoeff_zero]; exact O.zero_mem⟩
  smul_mem' c f hf := ⟨(ModularForm.typeSubmodule N k ε).smul_mem (c : ℂ) hf.1, fun n ↦ by
    change qCoeff ⇑((c : ℂ) • f) n ∈ O
    rw [qCoeff_smul]; exact O.mul_mem c.2 (hf.2 n)⟩

variable {O N k ε}

-- Membership in `lambdaIntegral`.
theorem mem_lambdaIntegral {f : ModularForm (Gamma1 N) k} :
    f ∈ lambdaIntegral O N k ε ↔ ModularForm.HasNebentypus ε f ∧ ∀ n, qCoeff f n ∈ O :=
  Iff.rfl

variable (O N k ε) in
-- The first Sturm-bound many coefficients, as an `O`-linear map to `O^(B+1)`.
noncomputable def coeffMap [NeZero N] :
    lambdaIntegral O N k ε →ₗ[O] (Fin ((k * (Gamma1 N).index).toNat / 12 + 1) → O) where
  toFun f i := ⟨qCoeff (f : ModularForm (Gamma1 N) k) i, f.2.2 i⟩
  map_add' f g := by
    ext i
    exact qCoeff_add (f : ModularForm (Gamma1 N) k) g i
  map_smul' c f := by
    ext i
    exact qCoeff_smul (c : ℂ) (f : ModularForm (Gamma1 N) k) i

-- A `λ`-integral form is determined by its first Sturm-bound many coefficients.
theorem coeffMap_injective [NeZero N] : Function.Injective (coeffMap O N k ε) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  have h0 := ModularForm.sturm_bound_Gamma1 N (f : ModularForm (Gamma1 N) k) fun n hn ↦ by
    have := congrFun (LinearMap.mem_ker.mp hf) ⟨n, Nat.lt_succ_of_le hn⟩
    simpa [coeffMap, qCoeff] using congrArg Subtype.val this
  exact Subtype.ext h0

-- A modular form on `Γ₁(N)` whose coefficients vanish up to the Sturm bound is zero: the finite set
-- of indices `S = {0, …, B}` of `coeffMap` determines every form.
theorem eq_zero_of_qCoeff_eq_zero_of_le [NeZero N] (f : ModularForm (Gamma1 N) k)
    (h : ∀ n ≤ (k * (Gamma1 N).index).toNat / 12, qCoeff f n = 0) : f = 0 :=
  ModularForm.sturm_bound_Gamma1 N f h

-- `lambdaIntegral` is torsion-free over `O`.
instance noZeroSMulDivisors_lambdaIntegral : NoZeroSMulDivisors O (lambdaIntegral O N k ε) :=
  ⟨fun {c f} h ↦ by
    have h' : (c : ℂ) • (f : ModularForm (Gamma1 N) k) = 0 := congrArg Subtype.val h
    rcases smul_eq_zero.mp h' with hc | hf
    · exact Or.inl (Subtype.ext hc)
    · exact Or.inr (Subtype.ext hf)⟩

-- `lambdaIntegral` is finitely generated over a principal ideal domain `O`.
theorem finite_lambdaIntegral [NeZero N] [IsDomain O] [IsPrincipalIdealRing O] :
    Module.Finite O (lambdaIntegral O N k ε) :=
  Module.Finite.of_injective (coeffMap O N k ε) coeffMap_injective

-- `lambdaIntegral` is free over a principal ideal domain `O`.
theorem free_lambdaIntegral [NeZero N] [IsDomain O] [IsPrincipalIdealRing O] :
    Module.Free O (lambdaIntegral O N k ε) :=
  have := finite_lambdaIntegral (O := O) (N := N) (k := k) (ε := ε)
  Module.free_of_finite_type_torsion_free'

-- The `𝔪`-criterion: `f ∈ 𝔪 M` if and only if every coefficient of `f` lies in `𝔪`.
theorem mem_maximalIdeal_smul_top_iff [IsDiscreteValuationRing O]
    (f : lambdaIntegral O N k ε) :
    f ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N k ε)) ↔
      ∀ n, InMax O (qCoeff (f : ModularForm (Gamma1 N) k) n) := by
  constructor
  · intro hf n
    refine Submodule.smul_induction_on (p := fun f ↦
      InMax O (qCoeff ((f : lambdaIntegral O N k ε) : ModularForm (Gamma1 N) k) n)) hf ?_ ?_
    · intro r hr g _
      refine ⟨r * ⟨_, g.2.2 n⟩, Ideal.mul_mem_right _ _ hr, ?_⟩
      change _ = qCoeff ⇑((r : ℂ) • (g : ModularForm (Gamma1 N) k)) n
      rw [qCoeff_smul]
      rfl
    · intro x y hx hy
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      refine ⟨a + b, Ideal.add_mem _ ha hb, ?_⟩
      change _ = qCoeff ⇑((x : ModularForm (Gamma1 N) k) + y) n
      rw [qCoeff_add, ← hax, ← hby]
      push_cast
      rfl
  · intro hf
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hmax := hϖ.maximalIdeal_eq
    have hϖ0 : (ϖ : ℂ) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
    -- every coefficient of `f` is `ϖ` times an element of `O`
    have hd : ∀ n, ∃ d : O, qCoeff (f : ModularForm (Gamma1 N) k) n = ϖ * d := fun n ↦ by
      obtain ⟨m, hm, hmn⟩ := hf n
      rw [hmax, Ideal.mem_span_singleton'] at hm
      obtain ⟨d, rfl⟩ := hm
      exact ⟨d, by rw [← hmn]; push_cast; ring⟩
    set g : ModularForm (Gamma1 N) k := (ϖ : ℂ)⁻¹ • (f : ModularForm (Gamma1 N) k)
    have hg : g ∈ lambdaIntegral O N k ε := by
      refine ⟨(ModularForm.typeSubmodule N k ε).smul_mem _ f.2.1, fun n ↦ ?_⟩
      obtain ⟨d, hdn⟩ := hd n
      rw [qCoeff_smul, hdn, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
      exact d.2
    have hfg : f = ϖ • (⟨g, hg⟩ : lambdaIntegral O N k ε) := by
      apply Subtype.ext
      change (f : ModularForm (Gamma1 N) k) = (ϖ : ℂ) • ((ϖ : ℂ)⁻¹ • (f : ModularForm (Gamma1 N) k))
      rw [smul_smul, mul_inv_cancel₀ hϖ0, one_smul]
    rw [hfg]
    exact Submodule.smul_mem_smul (by rw [hmax]; exact Ideal.mem_span_singleton_self ϖ)
      Submodule.mem_top

variable (O N k ε) in
/-- **`λ`-integral modular forms of type `(k, ε)` form a free module of finite type.** Let `O` be a
discrete valuation subring of `ℂ` with maximal ideal `𝔪` (for instance the valuation ring of a
finite place `λ` of a number field `K ⊂ ℂ`), `N ≥ 1`, `k` an integer and `ε` a Dirichlet
character mod `N`. Let `M` be the set of modular forms of type `(k, ε)` on `Γ₀(N)`
(`ModularForm.HasNebentypus ε`, on `Γ₁(N)`) all of whose `q`-expansion coefficients lie in `O`
(`lambdaIntegral`), an `O`-module. Then:
1. `M` is a free `O`-module of finite type;
2. an element `f` of `M` lies in `𝔪 M` if and only if `f ≡ 0 (mod λ)`, that is, all its
   coefficients lie in `𝔪`.

Freeness and finite type come from the Sturm bound for `Γ₁(N)`: finitely many coefficients
determine a form, so `M` embeds in a finite free `O`-module. The stability of `M` under the Hecke
operators `T_p`, `p ∤ N`, is a separate statement.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §6.10, p. 522 (the free module of finite type to which Lemme 6.11 is applied). -/
theorem lambdaIntegral_properties [NeZero N] [IsDiscreteValuationRing O] :
    Module.Free O (lambdaIntegral O N k ε) ∧ Module.Finite O (lambdaIntegral O N k ε) ∧
      ∀ f : lambdaIntegral O N k ε,
        f ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N k ε)) ↔
          ∀ n, InMax O (qCoeff (f : ModularForm (Gamma1 N) k) n) :=
  ⟨free_lambdaIntegral, finite_lambdaIntegral, mem_maximalIdeal_smul_top_iff⟩

end MetaMathlibExt.DeligneSerre67

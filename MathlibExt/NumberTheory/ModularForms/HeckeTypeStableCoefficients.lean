/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStable
public import MathlibExt.NumberTheory.ModularForms.TwoCuspReductionSpan

/-!
# The Hecke operator `T_p` on modular forms of type `(k, ε)` and its `q`-expansion

For a prime `p` not dividing `N` and a modular form `f = ∑ aₙ qⁿ` of type `(k, ε)` on `Γ₀(N)`, there
is a modular form of type `(k, ε)` with `q`-expansion
`∑ a_{pn} qⁿ + ε(p) p^{k-1} ∑ aₙ q^{pn}` (`ModularForm.exists_heckeT_of_hasNebentypus`), namely
`T_p f` (`ModularForm.heckeTGamma1`, `ModularForm.qCoeff_heckeTGamma1`).
-/

@[expose] public section

open CongruenceSubgroup UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups ModularForm

namespace ModularForm

variable {N p : ℕ} {k : ℤ}

-- A matrix of `Γ₀(N)` whose lower right entry is `p` modulo `N`, for `p` prime to `N`.
theorem exists_mem_Gamma0_eq [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ σ : SL(2, ℤ), σ ∈ Gamma0 N ∧ ((σ 1 1 : ℤ) : ZMod N) = p := by
  have hu : IsUnit (p : ZMod N) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpN
  obtain ⟨σ, hσ⟩ := gamma0Units_surjective N hu.unit
  refine ⟨σ, σ.2, ?_⟩
  have := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hσ
  simpa [gamma0Units, Gamma0Map] using this

-- On a form of type `(k, ε)`, `T_p f = U_p f + ε(p) f ∣[k] (p 0; 0 1)`.
theorem coe_heckeTGamma1_of_hasNebentypus [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {ε : DirichletCharacter ℂ N}
    {f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k} (hf : HasNebentypus ε f) :
    ⇑(heckeTGamma1 hp f) = heckeU k p ⇑f + ε (p : ZMod N) • (⇑f ∣[k] heckeDiagMatrix p) := by
  obtain ⟨σ, hσ, hσp⟩ := exists_mem_Gamma0_eq hp hpN
  rw [heckeTGamma1, coe_doubleCosetMap_eq_sum _ _ f
    ((CuspForm.doubleCoset_diag_Gamma1_eq hp hpN).trans
      (CuspForm.image_heckeSetGamma1_eq_iUnion hp hpN hσ hσp))
    (fun a ha a' ha' h => CuspForm.heckeCosetRepsGamma1_disjoint hp ha ha' h),
    CuspForm.sum_heckeCosetRepsGamma1 hp σ, SlashAction.slash_mul,
    (hasNebentypus_iff_slash.1 hf) σ hσ, ModularForm.smul_slash, ModularForm.σ_heckeDiagMatrix,
    hσp]
  rfl

-- `1` is a strict period of `Γ₁(N)`; private, as it is `by simp` from Mathlib's
-- `strictPeriods_Gamma1`.
private theorem one_mem_strictPeriods_Gamma1 :
    (1 : ℝ) ∈
      ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples 1

-- The `q`-expansion of `heckeU k p f` and `heckeT k p f`, for a modular form `f` on `Γ₁(N)`.
theorem hasSum_heckeU_heckeT (hp : p ≠ 0)
    (f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k) (τ : ℍ) :
    HasSum (fun m => coeffHeckeU p (ModularFormClass.qCoeff ⇑f) m •
        Function.Periodic.qParam 1 τ ^ m)
        (heckeU k p ⇑f τ) ∧
      HasSum (fun m => coeffHeckeT k p (ModularFormClass.qCoeff ⇑f) m •
        Function.Periodic.qParam 1 τ ^ m) (heckeT k p ⇑f τ) := by
  have h1 := one_mem_strictPeriods_Gamma1 (N := N)
  have : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) :
    Subgroup (GL (Fin 2) ℝ))) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hper : Function.Periodic (⇑f ∘ ofComplex) 1 := by
    simpa using SlashInvariantFormClass.periodic_comp_ofComplex f h1
  have hbdd := ModularFormClass.bdd_at_infty f
  constructor
  · have hU : Function.Periodic (heckeU k p ⇑f ∘ ofComplex) ((1 : ℝ) : ℝ) := by
      simpa using periodic_heckeU_comp_ofComplex k p hper
    have := UpperHalfPlane.hasSum_qExpansion one_pos hU (mdifferentiable_heckeU f.holo' k p)
      (isBoundedAtImInfty_heckeU k p hbdd) τ
    convert this using 2 with m
    rw [← ModularFormClass.qCoeff_heckeU f h1 hp m]
    rfl
  · have hT : Function.Periodic (heckeT k p ⇑f ∘ ofComplex) ((1 : ℝ) : ℝ) := by
      simpa using periodic_heckeT_comp_ofComplex k p hper
    have := UpperHalfPlane.hasSum_qExpansion one_pos hT (mdifferentiable_heckeT f.holo' k p)
      (isBoundedAtImInfty_heckeT k p hbdd) τ
    convert this using 2 with m
    rw [← ModularFormClass.qCoeff_heckeT f h1 hp m]
    rfl

-- The `q`-expansion coefficients of `T_p f` for `f` of type `(k, ε)`: formula (1.6.1).
theorem qCoeff_heckeTGamma1 [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {ε : DirichletCharacter ℂ N}
    {f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k} (hf : HasNebentypus ε f)
    (n : ℕ) :
    ModularFormClass.qCoeff ⇑(heckeTGamma1 hp f) n =
      ModularFormClass.qCoeff ⇑f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
        (if p ∣ n then ModularFormClass.qCoeff ⇑f (n / p) else 0) := by
  set c := ε (p : ZMod N)
  set a := ModularFormClass.qCoeff ⇑f
  have hfun : ⇑(heckeTGamma1 hp f) =
      fun τ => (1 - c) * heckeU k p ⇑f τ + c * heckeT k p ⇑f τ := by
    funext τ
    rw [coe_heckeTGamma1_of_hasNebentypus hp hpN hf, heckeT_eq_heckeU_add]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs : ∀ τ : ℍ, HasSum (fun m => ((1 - c) * coeffHeckeU p a m + c * coeffHeckeT k p a m) •
      Function.Periodic.qParam 1 τ ^ m) (heckeTGamma1 hp f τ) := by
    intro τ
    obtain ⟨hU, hT⟩ := hasSum_heckeU_heckeT hp.ne_zero f τ
    rw [hfun]
    convert (hU.mul_left (1 - c)).add (hT.mul_left c) using 1
    funext m
    simp only [smul_eq_mul]
    ring
  have h := (UpperHalfPlane.qExpansion_coeff_unique (heckeTGamma1 hp f) one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_Gamma1) hs
    n).symm
  change (qExpansion 1 ⇑(heckeTGamma1 hp f)).coeff n = _
  rw [h, coeffHeckeT_eq_coeffHeckeU_add, coeffHeckeU_apply, mul_comm n p]
  split_ifs <;> ring

/-- **The Hecke operator `T_p` on modular forms of type `(k, ε)`.** Let `N ≥ 1`, let `ε` be a
Dirichlet character modulo `N`, let `f = ∑ aₙ qⁿ` be a modular form of weight `k` on `Γ₁(N)` of type
`(k, ε)` on `Γ₀(N)` (`ModularForm.HasNebentypus ε f`), and let `p` be a prime not dividing `N`.
Then there is a modular form `g` of weight `k` on `Γ₁(N)`, again of type `(k, ε)`, with
$$g = \sum_n a_{pn} q^n + \varepsilon(p)\, p^{k-1} \sum_n a_n q^{pn},$$
that is, `qCoeff g n = a_{pn} + ε(p) p^{k-1} a_{n/p}`, the last term only when `p ∣ n`.

Take `g = T_p f`, the double coset operator of `(1 0; 0 p)` for `Γ₁(N)` (`heckeTGamma1`); it has
type `(k, ε)` by `HasNebentypus.heckeTGamma1`. With the coset representatives `(1 j; 0 p)`,
`0 ≤ j < p`, and `σ (p 0; 0 1)` for `σ ∈ Γ₀(N)` with lower right entry `p` modulo `N`
(`CuspForm.sum_heckeCosetRepsGamma1`), and `f ∣[k] σ = ε(p) f`, one gets
`T_p f = U_p f + ε(p) f ∣[k] (p 0; 0 1)` (`coe_heckeTGamma1_of_hasNebentypus`), whose
`q`-expansion is computed by the uniqueness of `q`-expansions (`qCoeff_heckeTGamma1`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.6, p. 509, formula (1.6.1), which defines `f ∣ T_p` by this `q`-expansion
and states without proof that it is a modular form of type `(k, ε)`; the proof here is worked
out. -/
theorem exists_heckeT_of_hasNebentypus [NeZero N] {ε : DirichletCharacter ℂ N}
    (f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k) (hf : HasNebentypus ε f)
    (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ g : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k, HasNebentypus ε g ∧
      ∀ n : ℕ, ModularFormClass.qCoeff ⇑g n = ModularFormClass.qCoeff ⇑f (p * n) +
        ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
          (if p ∣ n then ModularFormClass.qCoeff ⇑f (n / p) else 0) :=
  ⟨heckeTGamma1 hp f, hf.heckeTGamma1 hp hpN, qCoeff_heckeTGamma1 hp hpN hf⟩

end ModularForm

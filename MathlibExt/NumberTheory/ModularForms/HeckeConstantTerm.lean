/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicSubgroupsZModSquare
public import MathlibExt.NumberTheory.ModularForms.ConstantTermSlashDetP
public import MathlibExt.NumberTheory.ModularForms.CuspConstantTermBottomRow
public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients

/-!
# The Hecke operator `T_p` on the constant terms at the cusps

Let `f` be a modular form of type `(k, ε)` on `Γ₁(N)` and `p ∤ N` a prime. The constant terms of
`T_p f` at the cusps are given by those of `f`: at the bottom row `(c, d)` modulo `N`,
`φ_{T_p f}(c, d) = φ_f(p c, d) + p^(k-1) φ_f(c, p d)`, where `φ_f = ModularForm.cuspConstFun f`.

* `ModularForm.cuspConstTerm_heckeTGamma1`: the formula at the cusp `σ ∞`.
* `ModularForm.cuspConstFun_heckeTGamma1`: the formula for the whole function `φ_f`.

The proof writes `T_p f` as `∑_j f ∣ (1 j; 0 p) + ε(p) f ∣ (p 0; 0 1)`, factors each
`M σ = γ β` with `γ ∈ SL(2, ℤ)` and `β` upper triangular of determinant `p`
(`ModularForm.heckeUpperMatrix_mul_mapGL_eq_of_not_dvd` and its companions), and takes the limits
at `i∞`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Topology

namespace ModularForm

variable {N : ℕ} {k : ℤ}

-- If `M σ = γ β` with `β` upper triangular of positive determinant, then `(f ∣ M) ∣ σ` tends to
-- `det(β)^(k-1) β₂₂^(-k)` times the constant term of `f` at `γ ∞`.
theorem tendsto_slash_slash_of_mul_eq [NeZero N] (f : ModularForm (Gamma1 N) k)
    {M β : GL (Fin 2) ℝ} {σ γ : SL(2, ℤ)}
    (h : M * Matrix.SpecialLinearGroup.mapGL ℝ σ = Matrix.SpecialLinearGroup.mapGL ℝ γ * β)
    (hβ : β 1 0 = 0) (hdet : 0 < β.det.val) :
    Tendsto ((⇑f ∣[k] M) ∣[k] σ) atImInfty
      (𝓝 ((β.det.val : ℂ) ^ (k - 1) * ((β 1 1 : ℝ) : ℂ) ^ (-k) * cuspConstTerm f γ)) := by
  have e : (⇑f ∣[k] M) ∣[k] σ = (⇑f ∣[k] γ) ∣[k] β := by
    change (⇑f ∣[k] M) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ σ) =
      (⇑f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ)) ∣[k] β
    rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, h]
  rw [e]
  exact tendsto_slash_of_upper (tendsto_cuspConstTerm f γ) hβ hdet

-- A pair is the bottom row modulo `N` of an element of `SL(2, ℤ)` iff it is unimodular.
theorem exists_bottomRow_iff [NeZero N] (v : ZMod N × ZMod N) :
    (∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = v) ↔
      IsUnimodularRow v.1 v.2 := by
  constructor
  · rintro ⟨σ, rfl⟩
    have hdet := σ.det_coe
    rw [Matrix.det_fin_two] at hdet
    have h := congrArg (Int.cast : ℤ → ZMod N) hdet
    push_cast at h
    exact ⟨-σ 0 1, σ 0 0, by linear_combination h⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨σ, hσ⟩ := Matrix.SpecialLinearGroup.map_intCastRingHom_zmod_surjective N
      ⟨!![y, -x; v.1, v.2], by rw [Matrix.det_fin_two_of]; linear_combination h⟩
    have e : ∀ i j, ((σ i j : ℤ) : ZMod N) =
        (!![y, -x; v.1, v.2] : Matrix (Fin 2) (Fin 2) (ZMod N)) i j := fun i j => by
      have h := congrArg (fun A : SL(2, ZMod N) => (A : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) hσ
      simpa using h
    refine ⟨σ, ?_⟩
    ext
    · simpa using e 1 0
    · simpa using e 1 1

-- The entries of the upper triangular matrices of the factorizations.
private theorem upper_entries {β : GL (Fin 2) ℝ} {a b d : ℝ} (hβ : (β : Matrix (Fin 2) (Fin 2) ℝ) =
    !![a, b; 0, d]) : β 1 0 = 0 ∧ β 1 1 = d ∧ β.det.val = a * d := by
  refine ⟨by rw [hβ]; simp, by rw [hβ]; simp, ?_⟩
  rw [Matrix.GeneralLinearGroup.val_det_apply, hβ, Matrix.det_fin_two_of]
  ring

variable {p : ℕ}

/-- **The constant terms of `T_p f` at the cusps.** Let $f$ be a modular form of type
$(k, \varepsilon)$ on $\Gamma_1(N)$ and $p \nmid N$ a prime. For
$\sigma \in \mathrm{SL}_2(\mathbb{Z})$ with bottom row $(c, d)$, the constant term of $T_p f$ at the
cusp $\sigma\infty$ is
$\varphi_f(pc, d) + p^{k-1}\varphi_f(c, pd)$, where $\varphi_f$ is `ModularForm.cuspConstFun f`, the
constant terms of $f$ as a function of the bottom row modulo $N$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.2, (1.2.3), p. 508, and §1.6, (1.6.1), p. 509, for the expansions at the cusps
and the operator `T_p`; the formula is worked out here. -/
theorem cuspConstTerm_heckeTGamma1 [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {ε : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) k} (hf : HasNebentypus ε f)
    (σ : SL(2, ℤ)) :
    cuspConstTerm (heckeTGamma1 hp f) σ =
      cuspConstFun f ((p : ZMod N) * ((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) +
        (p : ℂ) ^ (k - 1) *
          cuspConstFun f (((σ 1 0 : ℤ) : ZMod N), (p : ZMod N) * ((σ 1 1 : ℤ) : ZMod N)) := by
  set A := cuspConstFun f ((p : ZMod N) * ((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N))
  set B := cuspConstFun f (((σ 1 0 : ℤ) : ZMod N), (p : ZMod N) * ((σ 1 1 : ℤ) : ZMod N))
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpow : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hp0, show k - 1 + -k = -1 by ring, zpow_neg_one]
  have hu : (p.Coprime N) := (Nat.Prime.coprime_iff_not_dvd hp).2 hpN
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime p hu
  have hu' : ((u : ZMod N)) = p := ZMod.coe_unitOfCoprime p hu
  -- the terms of `U_p`
  have hU : ∀ j, Tendsto ((⇑f ∣[k] heckeUpperMatrix p j) ∣[k] σ) atImInfty
      (𝓝 (if (p : ℤ) ∣ σ 0 0 + j * σ 1 0 then (p : ℂ) ^ (k - 1) * B else (p : ℂ)⁻¹ * A)) := by
    intro j
    by_cases hj : (p : ℤ) ∣ σ 0 0 + j * σ 1 0
    · obtain ⟨γ, β, hβ, hmul, h10, h11⟩ := heckeUpperMatrix_mul_mapGL_eq_of_dvd hp σ hj
      obtain ⟨hβ10, hβ11, hβdet⟩ := upper_entries hβ
      have h := tendsto_slash_slash_of_mul_eq f hmul hβ10 (by rw [hβdet]; simpa using hpR)
      simp only [hj, ↓reduceIte]
      convert h using 2
      rw [hβ11, hβdet, ← cuspConstFun_bottomRow, h10, h11]
      push_cast
      rw [one_zpow, mul_one, mul_one]
    · obtain ⟨γ, β, Bt, hβ, hmul, h10, h11⟩ :=
        heckeUpperMatrix_mul_mapGL_eq_of_not_dvd hp hpN σ hj
      obtain ⟨hβ10, hβ11, hβdet⟩ := upper_entries hβ
      have h := tendsto_slash_slash_of_mul_eq f hmul hβ10 (by rw [hβdet]; simpa using hpR)
      simp only [hj, ↓reduceIte]
      convert h using 2
      rw [hβ11, hβdet, ← cuspConstFun_bottomRow, h10, h11]
      push_cast
      rw [one_mul, ← hpow]
  -- the term `ε(p) • (f ∣ diag(p, 1)) ∣ σ`
  have hD : Tendsto (ε p • ((⇑f ∣[k] heckeDiagMatrix p) ∣[k] σ)) atImInfty
      (𝓝 (if (p : ℤ) ∣ σ 1 0 then (p : ℂ) ^ (k - 1) * B else (p : ℂ)⁻¹ * A)) := by
    by_cases hc : (p : ℤ) ∣ σ 1 0
    · obtain ⟨γ, β, hβ, hmul, h10, h11⟩ := heckeDiagMatrix_mul_mapGL_eq_of_dvd hp σ hc
      obtain ⟨hβ10, hβ11, hβdet⟩ := upper_entries hβ
      have h := (tendsto_slash_slash_of_mul_eq f hmul hβ10
        (by rw [hβdet]; simpa using hpR)).const_smul (ε p)
      simp only [hc, ↓reduceIte]
      convert h using 2
      rw [hβ11, hβdet, ← cuspConstFun_bottomRow, smul_eq_mul]
      have hrow : (u : ZMod N) • (((γ 1 0 : ℤ) : ZMod N), ((γ 1 1 : ℤ) : ZMod N)) =
          (((σ 1 0 : ℤ) : ZMod N), (p : ZMod N) * ((σ 1 1 : ℤ) : ZMod N)) := by
        ext <;> simp [hu', ← h10, h11]
      have hB : B = ε p * cuspConstFun f (((γ 1 0 : ℤ) : ZMod N), ((γ 1 1 : ℤ) : ZMod N)) := by
        rw [← hu', ← cuspConstFun_unit_smul hf u, hrow]
      rw [hB]
      push_cast
      simp only [one_zpow, mul_one]
      ring
    · obtain ⟨γ, β, Bt, hβ, hmul, h10, h11⟩ := heckeDiagMatrix_mul_mapGL_eq_of_not_dvd hp hpN σ hc
      obtain ⟨hβ10, hβ11, hβdet⟩ := upper_entries hβ
      have h := (tendsto_slash_slash_of_mul_eq f hmul hβ10
        (by rw [hβdet]; simpa using hpR)).const_smul (ε p)
      simp only [hc, ↓reduceIte]
      convert h using 2
      rw [hβ11, hβdet, ← cuspConstFun_bottomRow, smul_eq_mul]
      have hrow : (u : ZMod N) • (((γ 1 0 : ℤ) : ZMod N), ((γ 1 1 : ℤ) : ZMod N)) =
          ((p : ZMod N) * ((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) := by
        ext <;> simp [hu', h10, ← h11]
      have hA : A = ε p * cuspConstFun f (((γ 1 0 : ℤ) : ZMod N), ((γ 1 1 : ℤ) : ZMod N)) := by
        rw [← hu', ← cuspConstFun_unit_smul hf u, hrow]
      rw [hA, ← hpow]
      push_cast
      simp only [one_mul]
      ring
  -- assemble
  have hT : ⇑(heckeTGamma1 hp f) ∣[k] σ = (fun τ => ∑ j ∈ Finset.range p,
      ((⇑f ∣[k] heckeUpperMatrix p j) ∣[k] σ) τ) + ε p • ((⇑f ∣[k] heckeDiagMatrix p) ∣[k] σ) := by
    rw [coe_heckeTGamma1_of_hasNebentypus hp hpN hf, heckeU_def, SlashAction.add_slash,
      SlashAction.sum_slash, SL_smul_slash]
    funext τ
    simp [Finset.sum_apply]
  have hlim := (tendsto_finsetSum (Finset.range p) fun j _ => hU j).add hD
  have hlim' : Tendsto (⇑(heckeTGamma1 hp f) ∣[k] σ) atImInfty
      (𝓝 ((∑ j ∈ Finset.range p, if (p : ℤ) ∣ σ 0 0 + j * σ 1 0 then (p : ℂ) ^ (k - 1) * B
        else (p : ℂ)⁻¹ * A) +
          if (p : ℤ) ∣ σ 1 0 then (p : ℂ) ^ (k - 1) * B else (p : ℂ)⁻¹ * A)) := by
    rw [hT]
    exact hlim
  rw [cuspConstTerm, valueAtInfty_eq_of_tendsto hlim', Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard := card_not_dvd_add_mul hp σ
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.range p)
    (fun j : ℕ => (p : ℤ) ∣ σ 0 0 + j * σ 1 0)
  rw [Finset.card_range] at htot
  by_cases hc : (p : ℤ) ∣ σ 1 0
  · simp only [hc, ↓reduceIte] at hcard ⊢
    rw [hcard]
    have h0 : ((Finset.range p).filter fun j : ℕ => (p : ℤ) ∣ σ 0 0 + j * σ 1 0).card = 0 := by
      omega
    rw [h0]
    field_simp
    ring
  · simp only [hc, ↓reduceIte] at hcard ⊢
    rw [hcard]
    have h1 : ((Finset.range p).filter fun j : ℕ => (p : ℤ) ∣ σ 0 0 + j * σ 1 0).card = 1 := by
      have := hp.two_le
      omega
    rw [h1, Nat.cast_sub (by have := hp.two_le; omega)]
    field_simp
    ring

/-- **`T_p` on the constant terms at the cusps.** Let $f$ be a modular form of type
$(k, \varepsilon)$ on $\Gamma_1(N)$ and $p \nmid N$ a prime. Then the constant terms of $T_p f$ at
the cusps, as a function of the bottom row $(c, d) \in (\mathbb{Z}/N\mathbb{Z})^2$
(`ModularForm.cuspConstFun`), are
$\varphi_{T_p f}(c, d) = \varphi_f(pc, d) + p^{k-1}\varphi_f(c, pd)$.
At a pair that is not the bottom row of an element of $\mathrm{SL}_2(\mathbb{Z})$ both sides
vanish.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.2, (1.2.3), p. 508, and §1.6, (1.6.1), p. 509; the formula is worked out
here. -/
theorem cuspConstFun_heckeTGamma1 [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {ε : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) k} (hf : HasNebentypus ε f)
    (v : ZMod N × ZMod N) :
    cuspConstFun (heckeTGamma1 hp f) v = cuspConstFun f ((p : ZMod N) * v.1, v.2) +
      (p : ℂ) ^ (k - 1) * cuspConstFun f (v.1, (p : ZMod N) * v.2) := by
  by_cases hv : ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) = v
  · obtain ⟨σ, rfl⟩ := hv
    rw [cuspConstFun_bottomRow]
    exact cuspConstTerm_heckeTGamma1 hp hpN hf σ
  · have h1 : ¬ ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) =
        ((p : ZMod N) * v.1, v.2) := by
      rw [exists_bottomRow_iff] at hv ⊢
      rintro ⟨x, y, h⟩
      exact hv ⟨x * p, y, by linear_combination h⟩
    have h2 : ¬ ∃ σ : SL(2, ℤ), (((σ 1 0 : ℤ) : ZMod N), ((σ 1 1 : ℤ) : ZMod N)) =
        (v.1, (p : ZMod N) * v.2) := by
      rw [exists_bottomRow_iff] at hv ⊢
      rintro ⟨x, y, h⟩
      exact hv ⟨x, y * p, by linear_combination h⟩
    rw [cuspConstFun_of_not_exists _ hv, cuspConstFun_of_not_exists f h1,
      cuspConstFun_of_not_exists f h2, mul_zero, add_zero]

end ModularForm

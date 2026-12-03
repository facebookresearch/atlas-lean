/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaIntegralTypeKEpsilon
public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients

/-!
# The Hecke operators on λ-integral modular forms of type `(k, ε)`

Let `T` be a family of `ℂ`-linear operators on the modular forms of weight `k` on `Γ₁(N)`
satisfying `MetaMathlibExt.DeligneSerre67.IsHeckeFamily`: for every prime `p ∤ N`, `T p` preserves
the type `(k, ε)` with Deligne–Serre's `q`-coefficients (1.6.1) `c_{pn} + ε(p) p^{k-1} c_{n/p}`,
where `k - 1` is the truncated subtraction of natural numbers. Suppose that the values of `ε` lie
in `O`. Then for every prime `p ∤ N` the operator `T p` maps the λ-integral forms of type `(k, ε)`
into themselves (`MetaMathlibExt.DeligneSerre67.heckeT_mem_lambdaIntegral`), and for primes
`p, p' ∤ N` the restricted operators commute
(`MetaMathlibExt.DeligneSerre67.commute_lambdaIntegralHeckeT`). The predicate puts no condition on
`T p` at a prime `p ∣ N`, and nothing is stated there.

The family `MetaMathlibExt.DeligneSerre67.heckeFamily`, built from `ModularForm.heckeTGamma1`,
satisfies the predicate in weight `k ≥ 1`
(`MetaMathlibExt.DeligneSerre67.isHeckeFamily_heckeFamily`). In weight `0` the classical operator
has the factor `p^{-1}` where the predicate, with `k - 1` truncated to `0`, has `p^0`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

/-- The Hecke recurrence `c ↦ (n ↦ c (p n) + e [p ∣ n] c (n / p))` of Deligne–Serre's
(1.6.1). -/
def heckeSeq (p : ℕ) (e : ℂ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  c (p * n) + e * (if p ∣ n then c (n / p) else 0)

-- The recurrences at coprime `p` and `p'` commute.
theorem heckeSeq_comm {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') (hpp' : p.Coprime p') (e e' : ℂ)
    (c : ℕ → ℂ) (n : ℕ) :
    heckeSeq p e (heckeSeq p' e' c) n = heckeSeq p' e' (heckeSeq p e c) n := by
  have h1 : ∀ m, p' ∣ p * m ↔ p' ∣ m := fun m => hpp'.symm.dvd_mul_left
  have h2 : ∀ m, p ∣ p' * m ↔ p ∣ m := fun m => hpp'.dvd_mul_left
  simp only [heckeSeq, h1, h2]
  by_cases ha : p ∣ n <;> by_cases hb : p' ∣ n
  · obtain ⟨m, rfl⟩ := hpp'.mul_dvd_of_dvd_of_dvd ha hb
    have e1 : p * m * p' = p * (p' * m) := by ring
    have hpm : p * (p * p' * m) / p' = p * (p * m) := by
      rw [show p * (p * p' * m) = p' * (p * (p * m)) by ring, Nat.mul_div_cancel_left _ hp']
    have hp'm : p' * (p * p' * m) / p = p' * (p' * m) := by
      rw [show p' * (p * p' * m) = p * (p' * (p' * m)) by ring, Nat.mul_div_cancel_left _ hp]
    have hdp : p * p' * m / p = p' * m := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hp]
    have hdp' : p * p' * m / p' = p * m := by
      rw [show p * p' * m = p' * (p * m) by ring, Nat.mul_div_cancel_left _ hp']
    have hm1 : p' * m / p' = m := Nat.mul_div_cancel_left _ hp'
    have hm2 : p * m / p = m := Nat.mul_div_cancel_left _ hp
    simp only [hpm, hp'm, hdp, hdp', hm1, hm2, ha, hb, dvd_mul_right, ↓reduceIte]
    rw [show p' * (p * (p * p' * m)) = p * (p' * (p * p' * m)) by ring]
    ring
  · obtain ⟨m, rfl⟩ := ha
    have hb' : ¬p' ∣ m := fun h => hb (dvd_mul_of_dvd_right h p)
    have hp'm : p' * (p * m) / p = p' * m := by
      rw [show p' * (p * m) = p * (p' * m) by ring, Nat.mul_div_cancel_left _ hp]
    have hm : p * m / p = m := Nat.mul_div_cancel_left _ hp
    simp only [hp'm, hm, hb', hb, dvd_mul_right, ↓reduceIte, mul_zero, add_zero]
    rw [show p' * (p * (p * m)) = p * (p' * (p * m)) by ring]
  · obtain ⟨m, rfl⟩ := hb
    have ha' : ¬p ∣ m := fun h => ha (dvd_mul_of_dvd_right h p')
    have hpm : p * (p' * m) / p' = p * m := by
      rw [show p * (p' * m) = p' * (p * m) by ring, Nat.mul_div_cancel_left _ hp']
    have hm : p' * m / p' = m := Nat.mul_div_cancel_left _ hp'
    simp only [hpm, hm, ha', ha, dvd_mul_right, ↓reduceIte, mul_zero, add_zero]
    rw [show p' * (p * (p' * m)) = p * (p' * (p' * m)) by ring]
  · simp only [ha, hb, ↓reduceIte, mul_zero, add_zero]
    rw [show p' * (p * n) = p * (p' * n) by ring]

variable {O : Subring ℂ} [IsLocalRing O] {N k : ℕ} {ε : DirichletCharacter ℂ N}

-- A modular form on `Γ₁(N)` is determined by its `q`-coefficients.
omit [IsLocalRing O] in
theorem eq_of_qCoeff_eq {f g : ModularForm (Gamma1 N) (k : ℤ)}
    (h : ∀ n, qCoeff f n = qCoeff g n) : f = g :=
  ModularForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1 N) (PowerSeries.ext h)

-- `heckeCoeff` is the Hecke recurrence applied to the `q`-coefficients.
omit [IsLocalRing O] in
theorem heckeCoeff_eq_heckeSeq (f : ModularForm (Gamma1 N) (k : ℤ)) (p n : ℕ) :
    heckeCoeff N ε f p n = heckeSeq p (ε (p : ZMod N) * (p : ℂ) ^ (k - 1)) (qCoeff f) n :=
  rfl

variable (O ε) in
/-- A family `T` of `ℂ`-linear operators on the modular forms of weight `k` on `Γ₁(N)` such that,
for every prime `p ∤ N`, `T p` maps forms of type `(k, ε)` on `Γ₀(N)` to forms of the same type,
with Deligne–Serre's `q`-coefficients (1.6.1): `c_n(T_p f) = c_{pn} + ε(p) p^{k-1} c_{n/p}`, the
last term present only when `p ∣ n` (`heckeCoeff`). Here `k - 1` is the truncated subtraction of
natural numbers: for `k ≥ 1` this is the formula of the classical `T_p`
(`isHeckeFamily_heckeFamily`), while for `k = 0` the factor is `ε(p)`, not the classical
`ε(p) p^{-1}`. The predicate puts no condition on `T p` when `p` is not a prime or divides `N`. -/
def IsHeckeFamily
    (T : ℕ → ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ)) : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ f, ModularForm.HasNebentypus ε f →
    ModularForm.HasNebentypus ε (T p f) ∧ ∀ n, qCoeff (T p f) n = heckeCoeff N ε f p n

variable {T : ℕ → ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ)}

omit [IsLocalRing O] in
/-- Let `T` be a family satisfying `IsHeckeFamily`, let the values of `ε` lie in `O`, and let
`p ∤ N` be a prime. Then `T p` maps the λ-integral forms of type `(k, ε)` into themselves: the
coefficients `c_{pn} + ε(p) p^{k-1} c_{n/p}` lie in `O` (Deligne–Serre §6.10, (1.6.1)). -/
theorem heckeT_mem_lambdaIntegral (hε : ∀ d, ε d ∈ O) (hT : IsHeckeFamily ε T) {p : ℕ}
    (hp : p.Prime) (hpN : ¬p ∣ N) {f : ModularForm (Gamma1 N) (k : ℤ)}
    (hf : f ∈ lambdaIntegral O N (k : ℤ) ε) : T p f ∈ lambdaIntegral O N (k : ℤ) ε := by
  rw [mem_lambdaIntegral] at hf ⊢
  obtain ⟨hty, hc⟩ := hf
  obtain ⟨hty', hco⟩ := hT p hp hpN f hty
  refine ⟨hty', fun n => ?_⟩
  rw [hco n]
  refine O.add_mem (hc _) (O.mul_mem (mem_e (k := k) hε p) ?_)
  split_ifs
  · exact hc _
  · exact O.zero_mem

omit [IsLocalRing O] in
/-- For a family `T` satisfying `IsHeckeFamily`, `ε` with values in `O` and a prime `p ∤ N`, the
restriction of `T p` to the λ-integral forms of type `(k, ε)`, as an `O`-linear map. -/
noncomputable def lambdaIntegralHeckeT (hε : ∀ d, ε d ∈ O) (hT : IsHeckeFamily ε T) {p : ℕ}
    (hp : p.Prime) (hpN : ¬p ∣ N) : Module.End O (lambdaIntegral O N (k : ℤ) ε) :=
  ((T p).restrictScalars O).restrict fun _ hf => heckeT_mem_lambdaIntegral hε hT hp hpN hf

omit [IsLocalRing O] in
theorem coe_lambdaIntegralHeckeT_apply (hε : ∀ d, ε d ∈ O) (hT : IsHeckeFamily ε T) {p : ℕ}
    (hp : p.Prime) (hpN : ¬p ∣ N) (f : lambdaIntegral O N (k : ℤ) ε) :
    (lambdaIntegralHeckeT hε hT hp hpN f : ModularForm (Gamma1 N) (k : ℤ)) = T p f :=
  rfl

omit [IsLocalRing O] in
/-- Let `T` be a family satisfying `IsHeckeFamily` and let the values of `ε` lie in `O`. For primes
`p, p' ∤ N`, the restrictions of `T p` and `T p'` to the λ-integral forms of type `(k, ε)` commute
(Deligne–Serre §2.3): the `q`-coefficients of `T_p T_{p'} f` and `T_{p'} T_p f` agree. -/
theorem commute_lambdaIntegralHeckeT (hε : ∀ d, ε d ∈ O) (hT : IsHeckeFamily ε T) {p p' : ℕ}
    (hp : p.Prime) (hpN : ¬p ∣ N) (hp' : p'.Prime) (hp'N : ¬p' ∣ N) :
    Commute (lambdaIntegralHeckeT hε hT hp hpN) (lambdaIntegralHeckeT hε hT hp' hp'N) := by
  by_cases hpp : p = p'
  · subst hpp
    exact Commute.refl _
  refine LinearMap.ext fun ⟨f, hf⟩ => Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_lambdaIntegralHeckeT_apply]
  have hty := ((mem_lambdaIntegral (O := O)).mp hf).1
  have h1 := hT p' hp' hp'N f hty
  have h2 := hT p hp hpN f hty
  have h3 := hT p hp hpN _ h1.1
  have h4 := hT p' hp' hp'N _ h2.1
  refine eq_of_qCoeff_eq fun n => ?_
  rw [h3.2, h4.2, heckeCoeff_eq_heckeSeq, heckeCoeff_eq_heckeSeq]
  have e1 : qCoeff (T p' f) = heckeSeq p' (ε (p' : ZMod N) * (p' : ℂ) ^ (k - 1)) (qCoeff f) :=
    funext h1.2
  have e2 : qCoeff (T p f) = heckeSeq p (ε (p : ZMod N) * (p : ℂ) ^ (k - 1)) (qCoeff f) :=
    funext h2.2
  rw [e1, e2]
  exact heckeSeq_comm hp.pos hp'.pos ((Nat.coprime_primes hp hp').mpr hpp) _ _ _ n

/-- The Hecke operator `T_p` on the forms of type `(k, ε)`, `p ∤ N` prime:
`ModularForm.heckeTGamma1`, which is `ℂ`-linear there because its `q`-coefficients (1.6.1) are. -/
noncomputable def heckeTypeOp [NeZero N] (ε : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    (hpN : ¬p ∣ N) :
    ModularForm.typeSubmodule N (k : ℤ) ε →ₗ[ℂ] ModularForm.typeSubmodule N (k : ℤ) ε where
  toFun f := ⟨ModularForm.heckeTGamma1 hp f.1, ModularForm.HasNebentypus.heckeTGamma1 hp hpN f.2⟩
  map_add' f g := by
    apply Subtype.ext
    apply eq_of_qCoeff_eq
    intro n
    have hfg : ModularForm.HasNebentypus ε (f.1 + g.1) := (f + g).2
    simp only [Submodule.coe_add]
    rw [qCoeff_add, ModularForm.qCoeff_heckeTGamma1 hp hpN hfg,
      ModularForm.qCoeff_heckeTGamma1 hp hpN f.2, ModularForm.qCoeff_heckeTGamma1 hp hpN g.2,
      qCoeff_add, qCoeff_add]
    split_ifs <;> ring
  map_smul' c f := by
    apply Subtype.ext
    apply eq_of_qCoeff_eq
    intro n
    have hcf : ModularForm.HasNebentypus ε (c • f.1) := (c • f).2
    simp only [SetLike.val_smul, RingHom.id_apply]
    rw [ModularForm.qCoeff_heckeTGamma1 hp hpN hcf]
    simp only [qCoeff_smul]
    rw [ModularForm.qCoeff_heckeTGamma1 hp hpN f.2]
    split_ifs <;> ring

variable (N k) in
/-- A family of operators on the modular forms of weight `k` on `Γ₁(N)`: for a prime `p ∤ N`,
the classical `T_p` (`ModularForm.heckeTGamma1`) on the forms of type `(k, ε)`, composed with a
projection onto them along a chosen complement; `0` when `p` is not a prime or divides `N`. It is
defined for every `k : ℕ` and satisfies `IsHeckeFamily` for `k ≥ 1` (`isHeckeFamily_heckeFamily`);
in weight `0` the classical coefficient has the factor `p^{-1}`, while `IsHeckeFamily` has `p^0`,
the truncated `k - 1` being `0`. -/
noncomputable def heckeFamily [NeZero N] (ε : DirichletCharacter ℂ N) (p : ℕ) :
    ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ) :=
  if h : p.Prime ∧ ¬p ∣ N then
    (ModularForm.typeSubmodule N (k : ℤ) ε).subtype ∘ₗ heckeTypeOp ε h.1 h.2 ∘ₗ
      Submodule.projectionOnto _ _
        (Submodule.exists_isCompl (ModularForm.typeSubmodule N (k : ℤ) ε)).choose_spec
  else 0

/-- For `k ≥ 1`, the family `heckeFamily`, built from `ModularForm.heckeTGamma1`, satisfies
`IsHeckeFamily`. -/
theorem isHeckeFamily_heckeFamily [NeZero N] (hk : 1 ≤ k) (ε : DirichletCharacter ℂ N) :
    IsHeckeFamily ε (heckeFamily N k ε) := by
  intro p hp hpN f hf
  have hT : heckeFamily N k ε p f = ModularForm.heckeTGamma1 hp f := by
    rw [heckeFamily, dite_eq_left (⟨hp, hpN⟩ : p.Prime ∧ ¬p ∣ N)]
    have hproj : Submodule.projectionOnto _ _
        (Submodule.exists_isCompl (ModularForm.typeSubmodule N (k : ℤ) ε)).choose_spec f =
        ⟨f, ModularForm.mem_typeSubmodule.mpr hf⟩ :=
      Submodule.projectionOnto_apply_left _ ⟨f, ModularForm.mem_typeSubmodule.mpr hf⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, hproj]
    rfl
  rw [hT]
  refine ⟨ModularForm.HasNebentypus.heckeTGamma1 hp hpN hf, fun n => ?_⟩
  rw [ModularForm.qCoeff_heckeTGamma1 hp hpN hf, heckeCoeff]
  have hzpow : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hzpow]

end MetaMathlibExt.DeligneSerre67

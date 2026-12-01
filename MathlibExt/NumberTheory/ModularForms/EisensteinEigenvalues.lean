/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Eigenspace.CommutingCharacterEigenvalues
public import MathlibExt.NumberTheory.ModularForms.HeckeConstantTerm
public import MathlibExt.NumberTheory.ModularForms.QCoeffExt

/-!
# Hecke eigenvalues of an eigenform that is not a cusp form

Let `f` be a modular form of type `(k, ε)` on `Γ₁(N)` that is an eigenvector of the `T_p`,
`p ∤ N`, with eigenvalues `a p` (in the recurrence form `ModularForm.SatisfiesHeckeRecurrence`).
If `f` is not a cusp form, there are Dirichlet characters `ψ` and `χ` modulo `N` with `ψ χ = ε` and
`a p = ψ(p) + p^(k-1) χ(p)` for every prime `p ∤ N`
(`ModularForm.exists_dirichletCharacters_of_not_cuspForm`).

The constant terms of `f` at the cusps form a nonzero function `w` of the bottom row modulo `N`
(`ModularForm.cuspConstFun`). The units modulo `N` act on such functions by scaling either
coordinate, `w` transforms by `ε` under the diagonal action, and `T_p f = a p • f` gives
`w(p c, d) + p^(k-1) w(c, p d) = a p w(c, d)` (`ModularForm.cuspConstFun_heckeTGamma1`). A common
eigenvector of the two commuting actions then gives the characters
(`MetaMathlibExt.JointEigenvectors.exists_dirichletCharacters_of_eigen`).
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup UpperHalfPlane

namespace ModularForm

variable {N : ℕ} {k : ℤ}

-- An eigenform in the recurrence form is an eigenvector of `T_p` for `p ∤ N`.
theorem heckeTGamma1_eq_smul [NeZero N] {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) k} (hf : HasNebentypus ε f) {a : ℕ → ℂ}
    (ha : SatisfiesHeckeRecurrence ε f a) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    heckeTGamma1 hp f = a p • f := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  refine ModularFormClass.eq_of_forall_qCoeff_eq h1 fun n => ?_
  rw [qCoeff_heckeTGamma1 hp hpN hf, ha p hp hpN n]
  simp only [ModularFormClass.qCoeff, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1,
    map_smul, smul_eq_mul]

/-- **The Hecke eigenvalues of an eigenform that is not a cusp form.** Let $f$ be a modular form of
type $(k, \varepsilon)$ on $\Gamma_1(N)$ whose $q$-coefficients satisfy the Hecke recurrence with
eigenvalues $a_p$ for the primes $p \nmid N$ (`ModularForm.SatisfiesHeckeRecurrence`). If $f$ is
not a cusp form, there are Dirichlet characters $\psi$ and $\chi$ modulo $N$ with
$\psi\chi = \varepsilon$ and $a_p = \psi(p) + p^{k-1}\chi(p)$ for every prime $p \nmid N$: the
eigenvalues of an Eisenstein series.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.1, p. 525: in weight $1$, an Eisenstein series has
$a_p = \chi_1(p) + \chi_2(p)$ with $\chi_1\chi_2 = \varepsilon$, quoted there from Hecke. The proof
here goes through the constant terms at the cusps and holds in every weight. -/
theorem exists_dirichletCharacters_of_not_cuspForm [NeZero N] {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) k} (hf : HasNebentypus ε f) {a : ℕ → ℂ}
    (ha : SatisfiesHeckeRecurrence ε f a) (hcusp : ¬ ∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f) :
    ∃ ψ χ : DirichletCharacter ℂ N, ψ * χ = ε ∧
      ∀ p, p.Prime → ¬ p ∣ N → a p = ψ p + (p : ℂ) ^ (k - 1) * χ p := by
  -- `(ZMod N)ˣ` acting on functions of the bottom row through the first or second coordinate
  let act : (ZMod N)ˣ → (ZMod N × ZMod N → ZMod N × ZMod N) →
      Module.End ℂ (ZMod N × ZMod N → ℂ) := fun _ g =>
    { toFun := fun φ v => φ (g v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : (ZMod N)ˣ →* Module.End ℂ (ZMod N × ZMod N → ℂ) :=
    { toFun := fun u => act u fun v => ((u : ZMod N) * v.1, v.2)
      map_one' := by ext φ v; simp [act]
      map_mul' := fun u u' => by
        refine LinearMap.ext fun φ => funext fun v => ?_
        change φ (((u * u' : (ZMod N)ˣ) : ZMod N) * v.1, v.2) =
          φ ((u' : ZMod N) * ((u : ZMod N) * v.1), v.2)
        rw [Units.val_mul, mul_comm (u : ZMod N), mul_assoc] }
  let R : (ZMod N)ˣ →* Module.End ℂ (ZMod N × ZMod N → ℂ) :=
    { toFun := fun u => act u fun v => (v.1, (u : ZMod N) * v.2)
      map_one' := by ext φ v; simp [act]
      map_mul' := fun u u' => by
        refine LinearMap.ext fun φ => funext fun v => ?_
        change φ (v.1, ((u * u' : (ZMod N)ˣ) : ZMod N) * v.2) =
          φ (v.1, (u' : ZMod N) * ((u : ZMod N) * v.2))
        rw [Units.val_mul, mul_comm (u : ZMod N), mul_assoc] }
  have hLR : ∀ g h, Commute (L g) (R h) := fun g h => by
    ext φ v
    rfl
  have hw : cuspConstFun f ≠ 0 := fun h => hcusp (exists_cuspForm_of_cuspConstFun_eq_zero f h)
  have hε : ∀ u, L u (R u (cuspConstFun f)) = ε u • cuspConstFun f := fun u => by
    funext v
    rw [Pi.smul_apply, smul_eq_mul, ← cuspConstFun_unit_smul hf u v]
    rfl
  let ι := {p : ℕ // p.Prime ∧ ¬ p ∣ N}
  let s : ι → (ZMod N)ˣ := fun p => ZMod.unitOfCoprime p.1
    ((Nat.Prime.coprime_iff_not_dvd p.2.1).2 p.2.2)
  have hs : ∀ p : ι, ((s p : (ZMod N)ˣ) : ZMod N) = (p.1 : ZMod N) := fun p =>
    ZMod.coe_unitOfCoprime _ _
  have hai : ∀ p : ι, L (s p) (cuspConstFun f) +
      ((p.1 : ℂ) ^ (k - 1)) • R (s p) (cuspConstFun f) = a p.1 • cuspConstFun f := fun p => by
    funext v
    have h := cuspConstFun_heckeTGamma1 p.2.1 p.2.2 hf v
    rw [heckeTGamma1_eq_smul hf ha p.2.1 p.2.2, map_smul] at h
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    change cuspConstFun f (((s p : (ZMod N)ˣ) : ZMod N) * v.1, v.2) +
      (p.1 : ℂ) ^ (k - 1) * cuspConstFun f (v.1, ((s p : (ZMod N)ˣ) : ZMod N) * v.2) = _
    rw [hs, ← h, Pi.smul_apply, smul_eq_mul]
  obtain ⟨ψ, χ, hψχ, hval⟩ :=
    MetaMathlibExt.JointEigenvectors.exists_dirichletCharacters_of_eigen
      L R hLR ε s (fun p => (p.1 : ℂ) ^ (k - 1)) (fun p => a p.1) hw hε hai
  refine ⟨ψ, χ, hψχ, fun p hp hpN => ?_⟩
  have h := hval ⟨p, hp, hpN⟩
  simp only [hs] at h
  exact h

end ModularForm

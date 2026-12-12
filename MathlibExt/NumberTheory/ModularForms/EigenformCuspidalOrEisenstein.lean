/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinBasis
public import MathlibExt.LinearAlgebra.Eigenspace.JointEigenvectors
public import MathlibExt.NumberTheory.ModularForms.HeckeTpNebentypusCuspForms

/-!
# Eigenforms are cuspidal or Eisenstein

* `MetaMathlibExt.EisensteinBasis.cuspForm_or_eisenstein`: under `EisensteinBasis k N ε`, an
  eigenform of type `(k, ε)` of the `T_p`, `p ∤ N`, is a cusp form or has the eigenvalues
  `ψ(p) + φ(p) p^{k-1}` for characters `ψ`, `φ` with `ψ φ = ε`.
-/

@[expose] public section
open CongruenceSubgroup ModularFormClass UpperHalfPlane MetaMathlibExt.HeckeMultiplicative
open scoped MatrixGroups

namespace MetaMathlibExt.EisensteinBasis

variable {N : ℕ} {ε : DirichletCharacter ℂ N}

/-- The Hecke operator `T_p` of type `(k, ε)` on sequences of coefficients:
`c ↦ (n ↦ c(pn) + ε(p) p^{k-1} c(n/p))`, the last term zero unless `p ∣ n`. Here `k - 1` is the
truncated subtraction of natural numbers, so the factor `p^{k-1}` is `1` at `k = 0`. -/
noncomputable def heckeOp (N k : ℕ) (ε : DirichletCharacter ℂ N) (p : ℕ) :
    (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun c n := c (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) * (if p ∣ n then c (n / p) else 0)
  map_add' c c' := by funext n; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' x c := by
    funext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem heckeOp_toArithmeticFunction_zero {k p : ℕ} (c : ℕ → ℂ) :
    heckeOp N k ε p ⇑(toArithmeticFunction c) 0 = 0 := by
  simp [heckeOp]

theorem heckeOp_toArithmeticFunction {k p : ℕ} (hp : p.Prime) (c : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    heckeOp N k ε p ⇑(toArithmeticFunction c) n =
      c (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) * (if p ∣ n then c (n / p) else 0) := by
  have hpn : p * n ≠ 0 := mul_ne_zero hp.ne_zero hn
  simp only [heckeOp, LinearMap.coe_mk, AddHom.coe_mk, toArithmeticFunction,
    ArithmeticFunction.coe_mk, hpn, ↓reduceIte]
  by_cases hd : p ∣ n
  · have : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos).ne'
    simp [hd, this]
  · simp [hd]

-- A solution of the Hecke recurrence at `p`, with its `0`-th term replaced by `0`, satisfies the
-- eigen-equation of `heckeOp p`; it is an eigenvector when it is nonzero.
theorem heckeOp_toArithmeticFunction_eq_smul {k p : ℕ} (hp : p.Prime) {c : ℕ → ℂ} {a : ℂ}
    (hc : ∀ n, n ≠ 0 → c (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
      (if p ∣ n then c (n / p) else 0) = a * c n) :
    heckeOp N k ε p ⇑(toArithmeticFunction c) = a • ⇑(toArithmeticFunction c) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [heckeOp_toArithmeticFunction_zero]
  · rw [heckeOp_toArithmeticFunction hp c hn, hc n hn]
    simp [toArithmeticFunction, hn]

-- `q`-coefficients of `f - a g` for modular forms on `Γ₁(N)`.
theorem qCoeff_sub_smul [NeZero N] {k : ℤ} {F G : Type*} [FunLike F ℍ ℂ] [FunLike G ℍ ℂ]
    [ModularFormClass F ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k]
    [ModularFormClass G ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k]
    (f : F) (g : G) (a : ℂ) (n : ℕ) :
    qCoeff (⇑f - a • ⇑g) n = qCoeff f n - a * qCoeff g n := by
  have h1 : (1 : ℝ) ∈
      ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have hs : a • ⇑g = ⇑(a • ModularFormClass.modularForm g) := rfl
  rw [qCoeff, hs,
    ModularForm.qExpansion_sub one_pos h1 f (a • ModularFormClass.modularForm g), ← hs,
    ModularForm.qExpansion_smul one_pos h1 a g, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  rfl

/-- **Given an Eisenstein basis, an eigenform is cuspidal or has Eisenstein eigenvalues.** Let
`N ≥ 1`, `k ≥ 1`, `ε` a Dirichlet character mod `N`, and assume the decomposition of the forms of
type `(k, ε)` into cusp forms and coefficient sequences of Eisenstein type
(`EisensteinBasis k N ε`). Let `f` be a form of type `(k, ε)` on `Γ₀(N)` that is an eigenvector of
the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a_p`. Then `f` is a cusp form, or there are
Dirichlet characters `ψ`, `φ` with `ψ φ = ε` mod `N` such that `a_p = ψ(p) + φ(p) p^{k-1}` for every
prime `p ∤ N`.

The cuspidal and Eisenstein parts of `f` both satisfy the eigen-equations with the eigenvalues
`a_p`, the cusp forms of type `(k, ε)` being stable under the `T_p`
(`CuspForm.hasNebentypus_heckeT_and_qCoeff`) and the decomposition direct; so each nonzero part is
an eigenvector. If the Eisenstein part vanishes, `f` is its cuspidal part. Otherwise the Eisenstein
part, a nonzero combination of sequences satisfying the eigen-equations with eigenvalues
`ψ(p) + φ(p) p^{k-1}` (`EisensteinHecke.isHeckeRec_sigmaChar`), has the eigenvalues of one of them
(`JointEigenvectors.exists_eq_of_sum`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.9, p. 510, and Remarque 6.2, p. 521; W. Stein, *Modular Forms, a
Computational Approach*, Graduate Studies in Mathematics 79, AMS (2007), §5.1, p. 83, and §5.3,
Theorems 5.8–5.10, p. 88. -/
theorem cuspForm_or_eisenstein [NeZero N] {k : ℕ} (hk : 1 ≤ k) (hB : EisensteinBasis k N ε)
    (f : ModularForm (Gamma1 N) k) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (p : ℂ) ^ (k - 1) * (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    (∃ g : CuspForm (Gamma1 N) k, ⇑g = ⇑f) ∨
      ∃ D : EisData N ε, ∀ p : ℕ, p.Prime → ¬p ∣ N → a p = D.eigenvalue k p := by
  classical
  obtain ⟨hdec, hdir⟩ := hB
  -- the cusp forms of type `(k, ε)` are stable under `T_p`, `p ∤ N`
  have hstab : ∀ g : CuspForm (Gamma1 N) k, CuspForm.HasNebentypus ε g → ∀ p : ℕ, p.Prime →
      ¬p ∣ N → ∃ g' : CuspForm (Gamma1 N) k, CuspForm.HasNebentypus ε g' ∧ ∀ n, qCoeff g' n =
        qCoeff g (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
          (if p ∣ n then qCoeff g (n / p) else 0) := by
    intro g hg p hp hpN
    obtain ⟨h1, h2⟩ := CuspForm.hasNebentypus_heckeT_and_qCoeff hg hp hpN
    refine ⟨_, h1, fun n => ?_⟩
    rw [h2 n, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  obtain ⟨g, m, D, y, hgε, hfg⟩ := hdec f hfε
  set P := {p : ℕ // p.Prime ∧ ¬p ∣ N}
  set T : P → (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) := fun p => heckeOp N k ε p
  set d : Fin m → ℕ → ℂ := fun i => ⇑(toArithmeticFunction ((D i).coeff k))
  set w : ℕ → ℂ := ∑ i, y i • d i
  have hw : ⇑(toArithmeticFunction (qCoeff f)) = ⇑(toArithmeticFunction (qCoeff g)) + w := by
    funext n
    simp only [w, d, toArithmeticFunction, ArithmeticFunction.coe_mk, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hn
    · simp
    · rw [hfg n hn]
  have hd : ∀ i ∈ Finset.univ, ∀ p : P, T p (d i) = (D i).eigenvalue k p • d i :=
    fun i _ p => heckeOp_toArithmeticFunction_eq_smul p.2.1 fun n _ =>
      (D i).isHeckeRec k p p.2.1 p.2.2 n
  have hf : ∀ p : P, T p ⇑(toArithmeticFunction (qCoeff f)) =
      a p • ⇑(toArithmeticFunction (qCoeff f)) :=
    fun p => heckeOp_toArithmeticFunction_eq_smul p.2.1 fun n _ => ha p p.2.1 p.2.2 n
  have hTw : ∀ p : P, T p w = ∑ i, y i • ((D i).eigenvalue k p • d i) := fun p => by
    simp only [w, map_sum, map_smul, hd _ (Finset.mem_univ _)]
  -- the cuspidal part satisfies the eigen-equations
  have hg : ∀ p : P, T p ⇑(toArithmeticFunction (qCoeff g)) =
      a p • ⇑(toArithmeticFunction (qCoeff g)) := by
    intro p
    obtain ⟨g', hg'ε, hg'⟩ := hstab g hgε p p.2.1 p.2.2
    have hT : T p ⇑(toArithmeticFunction (qCoeff g)) = ⇑(toArithmeticFunction (qCoeff g')) := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [T, heckeOp_toArithmeticFunction_zero]
      · simp only [T]
        rw [heckeOp_toArithmeticFunction p.2.1 _ hn]
        simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
        exact (hg' n).symm
    -- `g' - a_p g` has the positive coefficients of a combination of the sequences `EisData.coeff`
    have hcomb : ⇑(toArithmeticFunction (qCoeff g')) - a p • ⇑(toArithmeticFunction (qCoeff g)) =
        ∑ i, (y i * (a p - (D i).eigenvalue k p)) • d i := by
      have h := congrArg (T p) hw
      rw [hf, map_add, hT, hTw] at h
      have e : ∑ i, (y i * (a p - (D i).eigenvalue k p)) • d i =
          a p • w - ∑ i, y i • ((D i).eigenvalue k p • d i) := by
        simp only [w]
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [e]
      linear_combination (norm := module) -h + a p • hw
    have hhε : CuspForm.HasNebentypus ε (g' - a p • g) := fun γ hγ τ => by
      have e : ∀ z, (g' - a p • g) z = g' z - a p * g z := fun z => rfl
      rw [e, e, hg'ε γ hγ τ, hgε γ hγ τ]
      ring
    have h0 := hdir (g' - a p • g) m D (fun i => y i * (a p - (D i).eigenvalue k p)) hhε
      (fun n hn => by
        have := congrFun hcomb n
        simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, d] at this
        rw [show ⇑(g' - a p • g) = ⇑g' - a p • ⇑g from rfl, qCoeff_sub_smul]
        exact this)
    rw [hT]
    funext n
    have := congrArg (fun F => qCoeff F n) h0
    simp only [show ⇑(g' - a p • g) = ⇑g' - a p • ⇑g from rfl] at this
    rw [qCoeff_sub_smul] at this
    simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp
    · have hz : qCoeff (0 : ℍ → ℂ) n = 0 := by
        have := qCoeff_sub_smul (N := N) (k := (k : ℤ)) g g 1 n
        simp only [one_smul, sub_self, one_mul] at this
        exact this
      rw [hz, sub_eq_zero] at this
      exact this
  have hwe : ∀ p : P, T p (∑ i, y i • d i) = a p • ∑ i, y i • d i := fun p => by
    have : w = ⇑(toArithmeticFunction (qCoeff f)) - ⇑(toArithmeticFunction (qCoeff g)) := by
      rw [hw]; abel
    change T p w = a p • w
    rw [this, map_sub, hf, hg, smul_sub]
  by_cases hw0 : ∑ i, y i • d i = 0
  · left
    refine ⟨g, ?_⟩
    have hfg' : ∀ n, n ≠ 0 → qCoeff (⇑f - (1 : ℂ) • ⇑g) n = 0 := fun n hn => by
      rw [qCoeff_sub_smul, one_mul, sub_eq_zero]
      have := congrFun hw n
      simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte,
        Pi.add_apply] at this
      rw [show w n = 0 from congrFun hw0 n, add_zero] at this
      exact this
    set F : ModularForm (Gamma1 N) k := f - ModularFormClass.modularForm g
    have hF : ⇑F = ⇑f - (1 : ℂ) • ⇑g := by
      rw [one_smul]; rfl
    have := eq_zero_of_qCoeff_eq_zero (by omega : (k : ℤ) ≠ 0) F
      (fun n hn => by rw [hF]; exact hfg' n hn)
    rw [hF, one_smul, sub_eq_zero] at this
    exact this.symm
  · right
    obtain ⟨i, -, -, hi⟩ := JointEigenvectors.exists_eq_of_sum T Finset.univ d
      (fun i p => (D i).eigenvalue k p) hd y (fun p => a p) hwe hw0
    exact ⟨D i, fun p hp hpN => (congrFun hi ⟨p, hp, hpN⟩).symm⟩

end MetaMathlibExt.EisensteinBasis

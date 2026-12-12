/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import MathlibExt.NumberTheory.ModularForms.ValueAtCuspsGammaN
import Mathlib.Tactic

/-!
# Translation projectors for principal-level modular forms

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §5.
-/

namespace ModularForm
open UpperHalfPlane CongruenceSubgroup Matrix ModularGroup Complex Function.Periodic Finset
open scoped MatrixGroups Real Pointwise
variable {N : ℕ} [NeZero N] {k : ℤ}
private abbrev V (N : ℕ) (k : ℤ) := ModularForm Γ(N) k
private noncomputable abbrev root (N : ℕ) := exp (2 * π * Complex.I / N)
omit [NeZero N] in
private lemma period : (N : ℝ) ∈ (Γ(N) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _
private noncomputable def shift (F : V N k) (j : ℕ) : V N k := by
  let nor := Gamma_normal N
  let γ := T ^ (j : ℤ); let u := SpecialLinearGroup.mapGL ℝ γ
  have hn : u ∈ Subgroup.normalizer (Γ(N) : Subgroup (GL (Fin 2) ℝ)) :=
    (CongruenceSubgroup.Gamma N).le_normalizer_map _
      ⟨γ,by rw [Subgroup.normalizer_eq_top]; trivial,rfl⟩
  have he := Subgroup.conjAct_pointwise_smul_eq_self ((Subgroup.normalizer _).inv_mem hn)
  exact ModularForm.restrict he.ge
    (ModularForm.translate F u)
omit [NeZero N] in
private lemma shift_val (F : V N k) (j : ℕ) (z : ℍ) : shift F j z = F ((j:ℝ) +ᵥ z) := by
  change ((⇑F ∣[k] SpecialLinearGroup.mapGL ℝ (T ^ (j : ℤ))) z) = _
  have E : (⇑F ∣[k] SpecialLinearGroup.mapGL ℝ (T ^ (j : ℤ))) = ⇑F ∣[k] (T ^ (j : ℤ)) := by
    rw [SL_slash]; rfl
  rw [E,SL_slash_apply,modular_T_zpow_smul,ModularGroup.denom_apply,coe_T_zpow]; simp
omit [NeZero N] in
private lemma qshift (j : ℕ) (z : ℍ) : qParam N (((j:ℝ) +ᵥ z : ℍ) : ℂ) =
    root N ^ j * qParam N z := by
  rw [show (((j:ℝ) +ᵥ z : ℍ) : ℂ) = (j:ℂ)+z by simp]
  unfold qParam root; rw [←exp_nat_mul,←exp_add]; congr 1; push_cast; ring
private lemma kernel (a : Fin N) (m : ℕ) :
    (N:ℂ)⁻¹ * (∑ j : Fin N, ((root N ^ m)/(root N ^ a.val))^j.val) =
      if m % N = a.val then 1 else 0 := by
  have hn := NeZero.ne N; have hz : IsPrimitiveRoot (root N) N := isPrimitiveRoot_exp N hn
  have hred : root N^(m%N) = root N^m := by
    simpa only [←hz.eq_orderOf] using pow_mod_orderOf (root N) m
  have h0 : root N^a.val ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hN : (root N ^ m / root N ^ a.val)^N = 1 := by
    rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm m N,Nat.mul_comm a.val N,pow_mul,pow_mul,
      show root N ^ N = 1 from hz.pow_eq_one]; simp
  rw [Fin.sum_univ_eq_sum_range]; split_ifs with he
  · rw [←hred,he,div_self h0]; simp [hn]
  · have ne : root N^m/root N^a.val ≠ 1 := by
      intro e; apply he; apply hz.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) a.isLt
      rw [hred]; exact (div_eq_one_iff_eq h0).mp e
    rw [geom_sum_eq ne,hN]; simp
private noncomputable def proj (a : Fin N) (F : V N k) : V N k :=
  (N:ℂ)⁻¹ • ∑ j : Fin N, ((root N^a.val)⁻¹^j.val) • shift F j.val
omit [NeZero N] in
private lemma projval (a : Fin N) (F : V N k) (z : ℍ) :
    proj a F z = (N:ℂ)⁻¹ * ∑ j : Fin N, ((root N^a.val)⁻¹^j.val) * F ((j.val:ℝ) +ᵥ z) := by
  simp [proj,shift_val]
private lemma projcoeff (a : Fin N) (F : V N k) (m : ℕ) :
    (qExpansion N (proj a F)).coeff m = if m%N=a.val then (qExpansion N F).coeff m else 0 := by
  let C := fun i => (qExpansion N F).coeff i
  have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have cusp : Fact (IsCusp OnePoint.infty (Γ(N) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods pos period⟩
  symm; refine ModularFormClass.qExpansion_coeff_unique
    (c := fun i => if i % N = a.val then C i else 0) pos period (f := proj a F) (fun z => ?_) m
  have h (j : Fin N) := (ModularForm.hasSum_qExpansion F pos period ((j.val:ℝ) +ᵥ z)).mul_left
    ((root N^a.val)⁻¹^j.val)
  rw [projval]; apply ((hasSum_sum (s := univ) (fun j _ => h j)).mul_left (N:ℂ)⁻¹).congr_fun
  intro i; simp only [qshift,mul_pow,smul_eq_mul]
  have eq (j : Fin N) : ((root N ^ a.val)⁻¹ ^ j.val) *
      (C i * ((root N ^ j.val)^i * qParam N z ^ i)) =
        ((root N ^ i)/(root N ^ a.val))^j.val * (C i * qParam N z ^ i) := by
    rw [div_pow,inv_pow,div_eq_mul_inv,←pow_mul,←pow_mul,Nat.mul_comm j.val i]; ring
  symm
  change (N:ℂ)⁻¹ * (∑ j : Fin N, _ * (C i * _)) = _
  simp_rw [eq]; rw [←sum_mul,←mul_assoc,kernel]; split <;> simp_all [C]
private lemma coeffExt (F G : V N k)
    (eq : ∀ m, (qExpansion N F).coeff m = (qExpansion N G).coeff m) : F = G := by
  have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have cu : Fact (IsCusp OnePoint.infty (Γ(N) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods pos period⟩
  ext z; exact (ModularForm.hasSum_qExpansion F pos period z).unique
    ((ModularForm.hasSum_qExpansion G pos period z).congr_fun (by simp [eq]))

private lemma projshift (a : Fin N) (F : V N k) (z : ℍ) :
    proj a F ((1:ℝ) +ᵥ z) = root N^a.val * proj a F z := by
  have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have cu : Fact (IsCusp OnePoint.infty (Γ(N) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods pos period⟩
  have h := ModularForm.hasSum_qExpansion (proj a F) pos period
  rw [←(h ((1:ℝ) +ᵥ z)).tsum_eq,←(h z).tsum_eq,←tsum_mul_left]
  apply tsum_congr; intro i; rw [projcoeff]
  have q1 := qshift (N := N) 1 z; simp only [Nat.cast_one,pow_one] at q1
  rw [q1,mul_pow]; split_ifs with he
  · have hz := isPrimitiveRoot_exp N (NeZero.ne N)
    have he' : root N ^ (i % N) = root N ^ i := by
      simpa only [←(show IsPrimitiveRoot (root N) N from hz).eq_orderOf] using
        pow_mod_orderOf (root N) i
    rw [he] at he'; rw [←he']; ring
  · simp

/-- **Translation projectors at principal level select residue classes of Fourier indices.**
Translation by one has finite additive characters indexed by residues modulo N. The primitive
order N/t blocks collect residues whose gcd with N is t, with the constant mode included at t=N.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31, §5, p. 84, the additive-character decomposition after Proposition 5.35. The
explicit averaging projectors and Fourier support rule are derived here. -/
public theorem principal_level_translation_fourier_projectors (N : ℕ) [NeZero N] (k : ℤ) :
    let ζ := exp (2 * π * Complex.I / N)
    ∃ P : Fin N → ModularForm Γ(N) k → ModularForm Γ(N) k,
      (∀ a F z, P a F z = (N:ℂ)⁻¹ * ∑ j : Fin N, ((ζ ^ a.val)⁻¹ ^ j.val) * F ((j.val:ℝ) +ᵥ z)) ∧
      (∀ a F m, (qExpansion N (P a F)).coeff m =
        if m % N = a.val then (qExpansion N F).coeff m else 0) ∧
      (∀ a F z, P a F ((1 : ℝ) +ᵥ z) = ζ ^ a.val * P a F z) ∧
      (∀ F, ∑ a, P a F = F) ∧ (∀ a b F, P a (P b F) = if a=b then P a F else 0) ∧
      (∀ t F m, (qExpansion N
          (∑ a : Fin N with a.val.gcd N = t, P a F : ModularForm Γ(N) k)).coeff m =
        if m.gcd N = t then (qExpansion N F).coeff m else 0) ∧
      ∀ a : Fin N, orderOf (ζ^a.val) = N/(Nat.gcd a.val N) := by
  intro ζ; refine ⟨proj,projval,projcoeff,projshift,?_,?_,?_,?_⟩
  · intro F; apply coeffExt; intro m
    have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    change (qExpansionAddHom pos period k (∑ a, proj a F)).coeff m=_
    rw [map_sum]; simp only [map_sum,qExpansionAddHom_apply,projcoeff]
    let a : Fin N := ⟨m%N,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩
    simp only [show ∀ b : Fin N, (m%N=b.val) ↔ a=b by
      intro b; exact (Fin.ext_iff (a := a) (b := b)).symm,
      sum_ite_eq, mem_univ,ite_true]
  · intro a b F; apply coeffExt; intro m; rw [projcoeff,projcoeff]
    by_cases ab : a=b
    · subst b; by_cases h : m%N=a.val <;> simp [h,projcoeff]
    · rw [ite_eq_right ab]; have := mt Fin.ext ab
      by_cases h : m%N=a.val <;> by_cases h' : m%N=b.val <;> simp_all [qExpansion_zero]
  · intro t F m; have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    change (qExpansionAddHom pos period k (∑ a : Fin N with a.val.gcd N = t, proj a F)).coeff m = _
    rw [map_sum,map_sum]; simp only [qExpansionAddHom_apply,projcoeff]
    let a : Fin N := ⟨m%N,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩
    have cond (b : Fin N) : m%N=b.val ↔ a=b := (Fin.ext_iff (a := a) (b := b)).symm
    simp only [cond,sum_ite_eq,mem_filter,mem_univ,true_and]
    rw [show a.val.gcd N = m.gcd N from (Nat.gcd_rec N m).symm.trans (Nat.gcd_comm N m)]
  · intro a; let hz := isPrimitiveRoot_exp N (NeZero.ne N)
    have hfin := hz.isOfFinOrder (NeZero.ne N)
    simpa [←hz.eq_orderOf,Nat.gcd_comm] using hfin.orderOf_pow (n := a.val)
end ModularForm

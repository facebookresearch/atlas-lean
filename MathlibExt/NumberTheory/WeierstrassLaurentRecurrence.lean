/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic
import Mathlib.Tactic

/-!
# The even Laurent coefficients of the Weierstrass function

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lectures 14 and 15.
-/

namespace PeriodPair
open Finset Filter
open scoped Topology

private noncomputable def J (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0 / k.factorial

private lemma facNZ (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k

private lemma J_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    J (fun z => f z * g z) k = ∑ i ∈ range (k+1), J f i * J g (k-i) := by
  rw [J,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply sum_congr rfl; intro i hi; have hi' : i≤k := by simpa using hi
  have H : (k.choose i : ℂ)*i.factorial*(k-i).factorial=k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  unfold J; rw [div_mul_div_comm, div_eq_div_iff (facNZ k) (mul_ne_zero (facNZ _) (facNZ _))]
  linear_combination (norm := ring1)
    iteratedDeriv i f 0 * iteratedDeriv (k-i) g 0 * H

private lemma J_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    J (fun z => f z + g z) k = J f k + J g k := by
  simp only [J,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

private lemma J_smul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) : J (fun z => c * f z) k = c*J f k := by
  simp [J,mul_div_assoc]

private lemma J_z2 (i : ℕ) : J (fun z : ℂ => z^2) i = if i=2 then 1 else 0 := by
  simp only [J,iteratedDeriv_fun_pow_zero]; split_ifs with h <;> simp_all

private lemma J_shift (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    J (fun z => z^2*f z) (k+2)=J f k := by
  rw [J_mul _ _ (by fun_prop) hf]; simp [J_z2,ite_mul]

private lemma J_dd (f : ℂ → ℂ) (k : ℕ) :
    J (deriv (deriv f)) k = ((k:ℂ)+2)*(k+1)*J f (k+2) := by
  simp only [J,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h₁ : (k : ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h₂ : (k : ℂ)+1+1 ≠ 0 := by exact_mod_cast k.succ.succ_ne_zero
  field_simp [facNZ,h₁,h₂]; ring

private noncomputable abbrev reg (L : PeriodPair) := L.weierstrassPExcept 0

private lemma reg_ode (L : PeriodPair) :
    (fun z : ℂ => z^2 * deriv (deriv (reg L)) z) =ᶠ[𝓝 0]
      (fun z => 12*reg L z + (6*(z^2*(reg L z*reg L z)) + (-L.g₂/2)*z^2)) := by
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
  rcases eq_or_ne z 0 with rfl|hn
  · simp [reg]
  have hl : z ∉ L.lattice := fun h => hz ⟨h,hn⟩
  have hder : deriv (reg L) =ᶠ[𝓝 z] fun w => L.derivWeierstrassP w + 2/w^3 := by
    filter_upwards [L.isOpen_compl_lattice_sdiff.mem_nhds hz] with w hw
    rw [L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hw]
    simpa using L.derivWeierstrassPExcept_def 0 w
  have hq := (L.analyticOnNhd_derivWeierstrassP z hl).differentiableAt.hasDerivAt
  have hpole := (hasDerivAt_const z (2:ℂ)).div ((hasDerivAt_id z).pow 3) (pow_ne_zero 3 hn)
  have hsum : HasDerivAt (fun w => L.derivWeierstrassP w + 2/w^3) _ z := hq.add hpole
  rw [hder.deriv_eq,hsum.deriv,L.deriv_derivWeierstrassP hl]
  have hr : reg L z = L.weierstrassP z-1/z^2 := by
    simpa [reg,sub_eq_add_neg] using L.weierstrassPExcept_def 0 z
  rw [hr]; dsimp; field_simp; ring

private lemma J_reg (L : PeriodPair) (k : ℕ) :
    J (reg L) k = if k=0 then 0 else (k+1 : ℂ)*L.G (k+2) := by
  rw [J,L.iteratedDeriv_weierstrassPExcept_self]; split_ifs with h
  · simp
  · rw [div_eq_iff (facNZ k),L.sumInvPow_zero,Nat.factorial_succ]; push_cast; ring

private lemma coeff_reg (L : PeriodPair) (k : ℕ) :
    (L.weierstrassPExceptSeries 0 0).coeff k = J (reg L) k := by
  rw [J_reg]; simp [weierstrassPExceptSeries,FormalMultilinearSeries.coeff_ofScalars,
    L.sumInvPow_zero]

private lemma even_sum (L : PeriodPair) (n : ℕ) :
    (∑ i ∈ range (2*n+1), J (reg L) i * J (reg L) (2*n-i)) =
      ∑ k ∈ Ico 1 n, J (reg L) (2*k) * J (reg L) (2*(n-k)) := by
  classical
  let A := (Ico 1 n).image (fun k => 2*k)
  have sub : A ⊆ range (2*n+1) := by
    intro i hi; obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have := (mem_Ico.mp hk).2; exact mem_range.mpr (by omega)
  rw [←sum_subset sub]
  · dsimp [A]; rw [sum_image (by intro a ha b hb e; change 2*a=2*b at e; omega)]
    apply sum_congr rfl; intro k hk; rw [Nat.mul_sub]
  · intro i hi hn; have hb := mem_range.mp hi
    by_cases h₀ : i=0
    · simp [h₀,J_reg]
    by_cases htop : i=2*n
    · simp [htop,J_reg]
    have hodd : Odd i := by
      by_contra h; obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
      exact hn (mem_image.mpr ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩)
    have ho : Odd (i+2) := by obtain ⟨k,hk⟩ := hodd; exact ⟨k+1,by omega⟩
    rw [J_reg L i,ite_eq_right_iff.mpr (fun h => (h₀ h).elim),L.G_eq_zero_of_odd _ ho]; ring

/-- **Recurrence for the even Laurent coefficients of the Weierstrass function.** For a complex
lattice $L$, let $a_n$ be the coefficient at degree $2n$ of the holomorphic part of $\wp_L$ after
removing $1/z^2$ at zero. In terms of the usual lattice invariants, $a_1=g_2/20$ and $a_2=g_3/28$.
For $n\ge2$, $((2n+2)(2n+1)-12)\,a_{n+1}=6\sum_{k=1}^{n-1}a_k a_{n-k}$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 15](https://math.mit.edu/classes/18.783/2025/LectureNotes15.pdf), Fall 2025, proof of Theorem 15.5, p. 4 following (5), gives the initial values and the recurrence. [Lecture 14](https://math.mit.edu/classes/18.783/2025/LectureNotes14.pdf), Theorem 14.28, p. 11, identifies these as Laurent coefficients. -/
public theorem weierstrass_even_laurent_coefficient_recurrence (L : PeriodPair) :
    let a := fun n : ℕ => (L.weierstrassPExceptSeries 0 0).coeff (2*n)
    a 1 = L.g₂/20 ∧ a 2 = L.g₃/28 ∧ ∀ n : ℕ, 2 ≤ n →
      ((2*(n:ℂ)+2)*(2*n+1)-12)*a (n+1) = 6 * ∑ k ∈ Ico 1 n, a k * a (n-k) := by
  dsimp only; simp_rw [coeff_reg]
  refine ⟨?_,?_,?_⟩
  · norm_num [J_reg,g₂]; ring
  · norm_num [J_reg,g₃]; ring
  · intro n hn
    have hf : AnalyticAt ℂ (reg L) 0 := L.analyticAt_weierstrassPExcept 0
    have eqn := (L.reg_ode).iteratedDeriv_eq (2*n+2)
    have hj := congrArg (· / (((2*n+2).factorial : ℕ):ℂ)) eqn
    change J _ (2*n+2) = J _ (2*n+2) at hj
    rw [J_shift _ hf.deriv.deriv,J_dd,J_add _ _ (by fun_prop) (by fun_prop),J_add _ _
      (by fun_prop) (by fun_prop),J_smul,J_smul,J_smul,
      J_shift (fun z => reg L z * reg L z) (hf.mul hf),
      J_mul _ _ hf hf,even_sum,J_z2] at hj
    simp only [show ¬ 2*n+2=2 by omega,ite_false,mul_zero,add_zero] at hj
    rw [show 2*(n+1)=2*n+2 by omega]; push_cast at hj; linear_combination hj

end PeriodPair

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HenselFactorizationUniqueness
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.Tactic

/-!
# Hensel lifting when the input polynomial loses degree

Over the successive Artinian quotients the monic divisor lifting a given monic coprime
factor is unique. Its degree does not change. We assemble its finitely many coefficients
in the complete ring and test divisibility by reducing the monic remainder to every level.
-/

namespace MathlibExt.NumberTheory
open Polynomial Ideal.Quotient IsLocalRing
noncomputable section
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [IsAdicComplete (maximalIdeal A) A]
local notation "𝔪" => maximalIdeal A
private abbrev high (n : ℕ) := A ⧸ 𝔪^(n+1)
private abbrev red (n : ℕ) : high (A := A) n →+* ResidueField A :=
  factor (Ideal.pow_le_self (by omega))
private lemma coeffLift (c : (n : ℕ) → high (A := A) n)
    (hc : ∀ {m n} (h : m ≤ n), factorPow 𝔪 (Nat.succ_le_succ h) (c n) = c m) :
    ∃ a : A, ∀ n, mk (𝔪^(n+1)) a=c n := by
  choose f hf using fun n ↦ mk_surjective (c n)
  let a (n : ℕ) := if n=0 then 0 else f (n-1)
  have same {m n : ℕ} (h : m ≤ n) : mk (𝔪^m) (a m)=mk (𝔪^m) (a n) := by
    cases m with
    | zero => rw [Ideal.Quotient.eq]; simp
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [a,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        have eq := hc (Nat.le_of_succ_le_succ h); rw [← hf n,← hf m] at eq; exact eq.symm
  obtain ⟨x,hx⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete 𝔪 A) (f := a) (fun h ↦ by
    simpa [SModEq.sub_mem,Ideal.Quotient.eq] using same h)
  refine ⟨x,fun n ↦ ?_⟩
  have eq : mk (𝔪^(n+1)) (a (n+1))=mk _ x := by
    simpa [SModEq.sub_mem,Ideal.Quotient.eq] using hx (n+1)
  simpa [a,hf] using eq.symm
private lemma monoFactor (f : A[X]) {g h : (ResidueField A)[X]} (mg : g.Monic) (cop : IsCoprime g h)
    (fac : f.map (residue A) = g * h) :
    ∃ G : A[X], G.Monic ∧ G.map (residue A) = g ∧ G ∣ f := by
  classical
  have stage (n : ℕ) : ∃! G : (high (A := A) n)[X],
      G.Monic ∧ G.map (red n) = g ∧ G ∣ f.map (mk (𝔪^(n+1))) := by
    refine existsUnique_monic_map_eq_dvd_of_isCoprime_of_ker_pow_eq_bot (red n)
      (factor_surjective _) ?_ _ g h mg cop ?_
    · refine ⟨n+1,?_⟩
      rw [show RingHom.ker (red (A := A) n)=(𝔪).map (mk (𝔪^(n+1))) from factor_ker _,
        ← Ideal.map_pow,Ideal.map_quotient_self]
    · rw [map_map]; exact fac
  let G (n : ℕ) := (stage n).choose
  have prop (n) := (stage n).choose_spec.1
  have compat {m n : ℕ} (le : m ≤ n) : (G n).map (factorPow 𝔪 (Nat.succ_le_succ le))=G m := by
    apply (stage m).choose_spec.2; refine ⟨(prop n).1.map _,?_,?_⟩
    · rw [map_map,show (red m).comp (factorPow 𝔪 (Nat.succ_le_succ le))=red n from by
        apply Ideal.Quotient.ringHom_ext; rfl]; exact (prop n).2.1
    · simpa only [map_map,factor_comp_mk] using
        Polynomial.map_dvd (factorPow 𝔪 (Nat.succ_le_succ le)) (prop n).2.2
  choose c hc using fun i ↦ coeffLift (fun n ↦ (G n).coeff i) (fun h ↦ by
    simpa only [coeff_map] using congrArg (fun q : (high (A := A) _)[X] ↦ q.coeff i) (compat h))
  have deg (n) : (G n).natDegree = g.natDegree := by
    rw [← (prop n).2.1]; exact ((prop n).1.natDegree_map _).symm
  let F := ∑ i ∈ Finset.range (g.natDegree+1), Polynomial.monomial i (c i)
  have maps (n) : F.map (mk (𝔪^(n+1))) = G n := by
    trans ∑ i ∈ Finset.range (g.natDegree+1), Polynomial.monomial i ((G n).coeff i)
    · simp [F,Polynomial.map_sum,Polynomial.map_monomial,hc]
    · rw [← deg]; exact (G n).as_sum_range.symm
  have bound : F.natDegree ≤ g.natDegree := by
    apply natDegree_sum_le_of_forall_le; intro i hi
    exact (natDegree_monomial_le ..).trans (by simpa using hi)
  have inject {a b : A} (H : ∀ n, mk (𝔪^(n+1)) a=mk _ b) : a=b := by
    apply (IsHausdorff.eq_iff_smodEq (I := 𝔪)).mpr; intro n; cases n with
    | zero => simp
    | succ n => simpa [SModEq.sub_mem,Ideal.Quotient.eq] using H n
  have lead : F.coeff g.natDegree=1 := by
    apply inject; intro n
    rw [← coeff_map,maps,← deg,coeff_natDegree,(prop n).1.leadingCoeff,map_one]
  have mon : F.Monic := monic_of_natDegree_le_of_coeff_eq_one _ bound lead
  refine ⟨F,mon,?_,(modByMonic_eq_zero_iff_dvd mon).mp ?_⟩
  · have H := congrArg (Polynomial.map (red (A := A) 0)) (maps 0)
    rw [map_map] at H; exact H.trans (prop 0).2.1
  · ext i; apply inject; intro n
    rw [← coeff_map,← coeff_map,Polynomial.map_zero,map_modByMonic _ mon,maps,
      (modByMonic_eq_zero_iff_dvd (prop n).1).mpr (prop n).2.2]

/-- **Coprime residue factors lift over a complete DVR even when reduction lowers the degree.**
Let $A$ be a complete discrete valuation ring with residue field $k$, and let $f\in A[X]$ (neither
$f$ nor its leading coefficient need be monic or a unit). Suppose the reduction of $f$ modulo the
maximal ideal is $gh$ with $g,h\in k[X]$ coprime and $g\ne 0$. Then $f=GH$ for some
$G,H\in A[X]$ whose reductions are exactly $g$ and $h$, with $\deg G=\deg g$; moreover $G$ is
monic whenever $g$ is.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 9,
Lemma 9.19, p. 7, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes9.pdf>.
The lecture refers out the proof. Finite stages here reuse the nilpotent-kernel lifting theorem.
The monicity clause is derived here. -/
public theorem hensel_nonmonic_coprime_factor_with_prescribed_degree (f : A[X])
    (g h : (ResidueField A)[X]) (hg : g ≠ 0) (cop : IsCoprime g h)
    (fac : f.map (residue A) = g * h) :
    ∃ G H : A[X], f = G * H ∧ G.map (residue A) = g ∧ H.map (residue A) = h ∧
      G.natDegree = g.natDegree ∧
      (g.Monic → G.Monic) := by
  classical
  have lc := leadingCoeff_ne_zero.mpr hg
  obtain ⟨a,ha⟩ := residue_surjective (R := A) g.leadingCoeff
  have au : IsUnit a := (isUnit_map_iff (residue A) a).mp (isUnit_iff_ne_zero.mpr (ha ▸ lc))
  let u := au.unit
  let g' := C g.leadingCoeff⁻¹*g; let h' := C g.leadingCoeff*h
  have mg : g'.Monic := by
    change (C g.leadingCoeff⁻¹*g).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ lc]
  have cf : g'*h'=g*h := by
    dsimp [g',h']; rw [mul_mul_mul_comm,← C_mul,inv_mul_cancel₀ lc,C_1,one_mul]
  have cg : IsCoprime g' h' := by
    exact (isCoprime_mul_units_left ((isUnit_iff_ne_zero.mpr (inv_ne_zero lc)).map C)
      ((isUnit_iff_ne_zero.mpr lc).map C) g h).mpr cop
  obtain ⟨F,mF,fg,⟨H,hF⟩⟩ := monoFactor f mg cg (fac.trans cf.symm)
  have fr : H.map (residue A)=h' := by
    apply mul_left_cancel₀ mg.ne_zero; rw [← fg,← Polynomial.map_mul,← hF,fac,fg,cf]
  by_cases ismon : g.Monic
  · have eq : g'=g := by simp [g',ismon.leadingCoeff]
    have eqh : h'=h := by simp [h',ismon.leadingCoeff]
    exact ⟨F,H,hF,fg.trans eq,fr.trans eqh,by rw [← eq,← fg,mF.natDegree_map],fun _ ↦ mF⟩
  · refine ⟨C (u:A)*F,C (u⁻¹:Aˣ).val*H,?_,?_,?_,?_,fun h ↦ (ismon h).elim⟩
    · rw [mul_mul_mul_comm,← C_mul,u.mul_inv,C_1,one_mul,hF]
    · simp [fg,g',u,ha,← mul_assoc,← C_mul,lc]
    · have inv : residue A (u⁻¹:Aˣ).val=g.leadingCoeff⁻¹ := by
        calc
          _ = 1/g.leadingCoeff := (eq_div_iff lc).mpr (by
            rw [← ha,← show (u:A)=a from au.unit_spec,← map_mul,u.inv_mul,map_one])
          _ = _ := one_div _
      simp [fr,h',inv,← mul_assoc,← C_mul,lc]
    · rw [natDegree_C_mul (Units.ne_zero _),← mF.natDegree_map (residue A),fg,
        natDegree_C_mul (inv_ne_zero lc)]

end
end MathlibExt.NumberTheory

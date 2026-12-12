/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Tactic.Ring

/-! # Class-number multiples in the valuation lattice of S-units -/

namespace MetaMathlibExt
open IsDedekindDomain NumberField Ideal WithZero
open scoped NumberField nonZeroDivisors

/-- **The orders of S-units contain the class-number lattice.**
For a number field $K$ of class number $h$ and a finite set $S$ of finite primes,
every vector of the form $(h n_P)_{P\in S}$ is realized by an $S$-unit. Its orders
outside $S$ vanish, as required by the definition of an $S$-unit.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§12.1, proof of Theorem 12.1.1, p. 129. -/
public theorem s_unit_orders_contain_class_number_lattice (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : S → ℤ) :
    ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, ∀ P : S,
      P.val.valuation K ((u : Kˣ) : K) = WithZero.exp (-(classNumber K : ℤ) * n P) := by
  classical
  let h := classNumber K
  have basisUnit (P : S) : ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((u:Kˣ):K) =
        if v=P.val then exp (-(h:ℤ)) else 1 := by
    let I := P.val.asIdeal
    have nz : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero P.val.ne_bot
    have prin : (I^h).IsPrincipal := by
      apply (ClassGroup.mk0_eq_one_iff (pow_mem nz h)).mp
      change ClassGroup.mk0 ((⟨I,nz⟩ : (Ideal (𝓞 K))⁰)^h)=1
      rw [map_pow]; exact pow_card_eq_one
    obtain ⟨a,E⟩ := prin; change I^h=span {a} at E
    have na : a≠0 := by intro z; rw [z,span_singleton_zero] at E; exact pow_ne_zero _ P.val.ne_bot E
    let u := Units.mk0 (a:K) (by exact_mod_cast na)
    have ev (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (u:K)=
        if v=P.val then exp (-(h:ℤ)) else 1 := by
      change v.valuation K (algebraMap (𝓞 K) K a)=_
      rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity na,← E]
      by_cases eq : v=P.val
      · subst v; rw [ite_eq_left rfl,multiplicity_pow_self_of_prime P.val.prime]
      · have nd : ¬v.asIdeal ∣ I := by
          intro D; exact eq (HeightOneSpectrum.ext ((P.val.isMaximal.eq_of_le v.isPrime.ne_top
            (dvd_iff_le.mp D)).symm))
        rw [ite_eq_right eq,multiplicity_pow v.prime,multiplicity_eq_zero_of_not_dvd nd]; simp
    refine ⟨⟨u,fun v hv ↦ (ev v).trans (ite_eq_right (fun eq : v=P.val ↦ hv (eq ▸ P.property)))⟩,ev⟩
  choose u hu using basisUnit
  refine ⟨∏ P, u P ^ n P,?_⟩
  intro P
  let U := (S : Set (HeightOneSpectrum (𝓞 K))).unit K
  change P.val.valuation K ((U.subtype (∏ Q, u Q ^ n Q) : Kˣ):K)=_
  rw [map_prod,Units.coe_prod]
  simp only [map_zpow,Units.val_zpow_eq_zpow_val,Subgroup.subtype_apply]
  rw [map_prod]; simp_rw [map_zpow₀,hu]
  calc _ = ∏ Q : S, (if Q=P then exp (-(h:ℤ))^(n P) else 1) := by
         apply Finset.prod_congr rfl; intro Q _; by_cases eq : Q=P
         · subst Q; simp
         · simp [eq,show P.val≠Q.val from fun E ↦ eq (Subtype.ext E.symm)]
       _ = _ := by simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true]
                   rw [← exp_zsmul]; congr 1; simp [h,mul_comm]

end MetaMathlibExt

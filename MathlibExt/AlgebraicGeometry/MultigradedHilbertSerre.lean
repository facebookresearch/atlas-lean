/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.MultigradedHilbertSeries

import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Multigraded Hilbert–Serre theorem

For a field and a positive grading of a polynomial ring by `ℕ^r`, the Hilbert series of
any homogeneous quotient multiplied by the product of `1 - t ^ w i` is a polynomial over `ℤ`.
Standard monomials give bases of the quotient pieces. Dickson's lemma supplies finitely many
minimal leading exponents, and coordinate differences give a polynomial numerator for their
complement. Substituting `t ^ w i` for the variables yields the multigraded identity.

References:
* Miller–Sturmfels, *Combinatorial Commutative Algebra*, Chapter 8,
  https://doi.org/10.1007/b138602.
* Covered source: TauCetiProject/TauCeti at
  62bbc0596dc3539d488232e4e924a338548ea0a9,
  `TauCeti/RingTheory/GradedAlgebra/HilbertSeries.lean`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MultigradedHilbertSerre

open MvPolynomial MathlibExt.RingTheory.MultigradedHilbertSeries

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem normal_representative {k : Type*} [Field k] {n r : ℕ}
    (w : Fin n → (Fin r →₀ ℕ)) (m : MonomialOrder (Fin n))
    (I : HomogeneousIdeal (weightedHomogeneousSubmodule k w))
    (a : Fin r →₀ ℕ) (f : MvPolynomial (Fin n) k) (hf : f.IsWeightedHomogeneous w a) :
    ∃ q : MvPolynomial (Fin n) k,
      q.IsWeightedHomogeneous w a ∧ f - q ∈ I.toIdeal ∧
        ∀ d ∈ q.support, ∀ p ∈ I.toIdeal, p ≠ 0 → ¬m.degree p ≤ d := by
  classical
  let B : Set (MvPolynomial (Fin n) k) := {p | p ∈ I.toIdeal ∧ p ≠ 0}
  obtain ⟨g, q, hfgq, -, hq⟩ := m.div_set (B := B)
    (fun p hp ↦ m.isUnit_leadingCoeff.mpr hp.2) f
  have hg : Finsupp.linearCombination _ (fun p : B ↦ (p : MvPolynomial (Fin n) k)) g ∈
      I.toIdeal := by
    rw [Finsupp.linearCombination_apply]
    exact I.toIdeal.sum_mem fun p _ ↦ I.toIdeal.mul_mem_left _ p.property.1
  have hdiff : f - q ∈ I.toIdeal := by
    rw [hfgq, add_sub_cancel_right]
    exact hg
  refine ⟨weightedHomogeneousComponent w a q,
    weightedHomogeneousComponent_isWeightedHomogeneous a q, ?_, ?_⟩
  · have h := weightedHomogeneousComponent_mem_of_mem k w I.isHomogeneous hdiff a
    simpa only [map_sub, hf.weightedHomogeneousComponent_same] using h
  · intro d hd p hp hne
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hd
    exact hq d hd.1 p ⟨hp, hne⟩


private theorem finrank_standard {k : Type*} [Field k] {n r : ℕ}
    (w : Fin n → (Fin r →₀ ℕ)) [Fact (∀ i, w i ≠ 0)] (m : MonomialOrder (Fin n))
    (I : HomogeneousIdeal (weightedHomogeneousSubmodule k w)) (a : Fin r →₀ ℕ) :
    Module.finrank k (quotientPiece w I a) =
      Nat.card {d : Fin n →₀ ℕ | Finsupp.weight w d = a ∧
        ∀ p ∈ I.toIdeal, p ≠ 0 → ¬m.degree p ≤ d} := by
  classical
  let S : Set (Fin n →₀ ℕ) := {d | Finsupp.weight w d = a ∧
    ∀ p ∈ I.toIdeal, p ≠ 0 → ¬m.degree p ≤ d}
  let q := (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap
  have hle : restrictSupport k S ≤ weightedHomogeneousSubmodule k w a := by
    intro f hf d hd
    exact (hf (mem_support_iff.mpr hd)).1
  let l : restrictSupport k S →ₗ[k] quotientPiece w I a :=
    (q.comp (restrictSupport k S).subtype).codRestrict _ fun f ↦
      Submodule.mem_map.mpr ⟨f, hle f.property, rfl⟩
  have hinj : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro f hf
    have hzero : q f = 0 := congrArg Subtype.val hf
    have hmem : (f : MvPolynomial (Fin n) k) ∈ I.toIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hzero
    have hz : (f : MvPolynomial (Fin n) k) = 0 := by
      by_contra hne
      exact (f.property (m.degree_mem_support hne)).2 f hmem hne le_rfl
    exact (Submodule.mem_bot _).mpr (Subtype.ext hz)
  have hsurj : Function.Surjective l := by
    intro z
    obtain ⟨f, hf, hqf⟩ := Submodule.mem_map.mp z.property
    obtain ⟨g, hg, hfg, hgs⟩ := normal_representative w m I a f hf
    have hgm : g ∈ restrictSupport k S := by
      intro d hd
      exact ⟨hg (mem_support_iff.mp hd), hgs d hd⟩
    refine ⟨⟨g, hgm⟩, Subtype.ext ?_⟩
    change q g = z
    rw [← hqf]
    apply (sub_eq_zero.mp ?_).symm
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfg
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective l ⟨hinj, hsurj⟩)]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport k S)


private theorem finite_leading_cover {k : Type*} [Field k] {n : ℕ}
    (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) k)) :
    ∃ s : Finset (Fin n →₀ ℕ),
      (∀ d ∈ s, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = d) ∧
      ∀ p ∈ I, p ≠ 0 → ∃ d ∈ s, d ≤ m.degree p := by
  classical
  let S : Set (Fin n →₀ ℕ) := {d | ∃ p ∈ I, p ≠ 0 ∧ m.degree p = d}
  have hS : S.IsPWO := Set.isPWO_of_wellQuasiOrderedLE S
  have hmin : {d | Minimal (· ∈ S) d}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  refine ⟨hmin.toFinset, ?_, ?_⟩
  · intro d hd
    exact (hmin.mem_toFinset.mp hd).prop
  · intro p hp hne
    obtain ⟨d, hd, hminimal⟩ := hS.exists_le_minimal ⟨p, hp, hne, rfl⟩
    exact ⟨d, hmin.mem_toFinset.mpr hminimal, hd⟩


private theorem vanishes_after_prod {n : ℕ} (f : MvPowerSeries (Fin n) ℤ)
    (i : Fin n) (b : ℕ) (hf : ∀ d : Fin n →₀ ℕ, b < d i → MvPowerSeries.coeff d f = 0)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    ∀ d : Fin n →₀ ℕ, b < d i →
      MvPowerSeries.coeff d (f * ∏ j ∈ s,
        (1 - MvPowerSeries.monomial (Finsupp.single j 1) (1 : ℤ))) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simpa using hf d hd
  | @insert j s hj ih =>
    have hij : i ≠ j := fun h ↦ hi (by simp [h])
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    intro d hd
    have heq : f * ∏ k ∈ insert j s,
        (1 - MvPowerSeries.monomial (Finsupp.single k 1) (1 : ℤ)) =
        (f * ∏ k ∈ s, (1 - MvPowerSeries.monomial (Finsupp.single k 1) (1 : ℤ))) *
          (1 - MvPowerSeries.monomial (Finsupp.single j 1) (1 : ℤ)) := by
      simp [Finset.prod_insert hj, mul_comm, mul_left_comm]
    rw [heq, mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul_monomial, ih his d hd]
    have hd' : b < ((d - Finsupp.single j 1 : Fin n →₀ ℕ)) i := by
      simpa [Finsupp.tsub_apply, Finsupp.single_apply, hij.symm] using hd
    simp [ih his _ hd']

private theorem finite_numerator {n : ℕ} (f : MvPowerSeries (Fin n) ℤ)
    (b : Fin n →₀ ℕ)
    (hf : ∀ i (d : Fin n →₀ ℕ), b i < d i →
      MvPowerSeries.coeff d f = MvPowerSeries.coeff (d - Finsupp.single i 1) f) :
    (Function.support (fun d ↦ MvPowerSeries.coeff d (f * ∏ i : Fin n,
      (1 - MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℤ))))).Finite := by
  classical
  refine (Set.finite_Iic b).subset ?_
  intro d hd
  by_contra hdb
  obtain ⟨i, hi⟩ : ∃ i, b i < d i := by
    simpa [Finsupp.le_def, not_forall, not_le] using hdb
  have hg : ∀ e : Fin n →₀ ℕ, b i < e i →
      MvPowerSeries.coeff e
        (f * (1 - MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℤ))) = 0 := by
    intro e he
    have hle : Finsupp.single i 1 ≤ e := by
      rw [Finsupp.single_le_iff]
      omega
    rw [mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul_monomial, ite_eq_left hle, mul_one,
      hf i e he, sub_self]
  have hz := vanishes_after_prod _ i (b i) hg (Finset.univ.erase i) (Finset.notMem_erase i _) d hi
  have heq : f * ∏ j : Fin n,
      (1 - MvPowerSeries.monomial (Finsupp.single j 1) (1 : ℤ)) =
      (f * (1 - MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℤ))) *
        ∏ j ∈ Finset.univ.erase i,
          (1 - MvPowerSeries.monomial (Finsupp.single j 1) (1 : ℤ)) := by
    rw [mul_assoc]
    congr 1
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  exact hd (by simpa only [heq] using hz)


private def standardSeries {n : ℕ} (s : Finset (Fin n →₀ ℕ)) : MvPowerSeries (Fin n) ℤ :=
  fun d ↦ if ∀ e ∈ s, ¬e ≤ d then 1 else 0

private theorem standard_numerator {n : ℕ} (s : Finset (Fin n →₀ ℕ)) :
    ∃ p : MvPolynomial (Fin n) ℤ,
      standardSeries s *
        ∏ i : Fin n, (1 - MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℤ)) =
          (p : MvPowerSeries (Fin n) ℤ) := by
  classical
  let f := standardSeries s
  have hf : ∀ i (d : Fin n →₀ ℕ), (s.sup id) i < d i →
      MvPowerSeries.coeff d f = MvPowerSeries.coeff (d - Finsupp.single i 1) f := by
    intro i d hd
    have hequiv : ∀ e ∈ s, e ≤ d ↔ e ≤ d - Finsupp.single i 1 := by
      intro e he
      refine ⟨fun h j ↦ ?_, fun h ↦ h.trans tsub_le_self⟩
      by_cases hji : j = i
      · subst j
        have hbound : e i ≤ (s.sup id) i := (Finset.le_sup (f := id) he) i
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simpa [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hji] using h j
    have hpred : (∀ e ∈ s, ¬e ≤ d) ↔ ∀ e ∈ s, ¬e ≤ d - Finsupp.single i 1 := by
      constructor <;> intro h e he <;> simpa only [hequiv e he] using h e he
    change (if ∀ e ∈ s, ¬e ≤ d then (1 : ℤ) else 0) =
      if ∀ e ∈ s, ¬e ≤ d - Finsupp.single i 1 then 1 else 0
    simp only [hpred]
  have hs := finite_numerator f (s.sup id) hf
  refine ⟨MvPowerSeries.truncFinset ℤ hs.toFinset
    (f * ∏ i : Fin n, (1 - MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℤ))), ?_⟩
  ext d
  rw [MvPolynomial.coeff_coe]
  by_cases hd : d ∈ hs.toFinset
  · exact (MvPowerSeries.coeff_truncFinset_of_mem _ hd).symm
  · rw [MvPowerSeries.coeff_truncFinset_eq_zero _ hd]
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hd


private theorem coeff_standardSubst {n r : ℕ}
    (w : Fin n → (Fin r →₀ ℕ)) [Fact (∀ i, w i ≠ 0)]
    (s : Finset (Fin n →₀ ℕ)) (a : Fin r →₀ ℕ) :
    MvPowerSeries.coeff a (MvPowerSeries.subst
      (fun i ↦ MvPowerSeries.monomial (w i) (1 : ℤ)) (standardSeries s)) =
        (Nat.card {d : Fin n →₀ ℕ | Finsupp.weight w d = a ∧ ∀ e ∈ s, ¬e ≤ d} : ℤ) := by
  classical
  have hsubst : MvPowerSeries.HasSubst
      (fun i ↦ MvPowerSeries.monomial (w i) (1 : ℤ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
        Ne.symm ((Fact.out : ∀ i, w i ≠ 0) i)]
  have hprod (d : Fin n →₀ ℕ) :
      (d.prod fun i e ↦ MvPowerSeries.monomial (w i) (1 : ℤ) ^ e) =
        MvPowerSeries.monomial (Finsupp.weight w d) (1 : ℤ) := by
    simp [Finsupp.prod, MvPowerSeries.monomial_pow, MvPowerSeries.prod_monomial,
      Finsupp.weight_apply, Finsupp.sum]
  let S : Set (Fin n →₀ ℕ) := {d | Finsupp.weight w d = a ∧ ∀ e ∈ s, ¬e ≤ d}
  have hS : S.Finite := (finite_setOf_weight_eq (Fact.out : ∀ i, w i ≠ 0) a).subset
    fun _ h ↦ h.1
  rw [MvPowerSeries.coeff_subst hsubst]
  simp_rw [hprod, MvPowerSeries.coeff_monomial, smul_eq_mul, MvPowerSeries.coeff_apply]
  have hfun : (fun d ↦ standardSeries s d *
      (if a = Finsupp.weight w d then (1 : ℤ) else 0)) =
      fun d ↦ if d ∈ S then (1 : ℤ) else 0 := by
    funext d
    simp only [standardSeries, S, Set.mem_ofPred_eq]
    by_cases hd : Finsupp.weight w d = a
    · by_cases hs : ∀ e ∈ s, ¬e ≤ d <;> simp [hd, hs]
    · by_cases hs : ∀ e ∈ s, ¬e ≤ d <;> simp [hd, Ne.symm hd, hs]
  rw [hfun]
  have hsupport : (fun d ↦ if d ∈ S then (1 : ℤ) else 0).HasFiniteSupport := by
    simpa [Function.HasFiniteSupport, Function.support] using hS
  rw [finsum_eq_sum _ hsupport, Nat.card_eq_card_finite_toFinset hS]
  have hsame : hsupport.toFinset = hS.toFinset := by
    ext d
    rw [hsupport.mem_toFinset, hS.mem_toFinset]
    simp only [Function.mem_support]
    split_ifs <;> simp_all
  rw [hsame]
  calc
    ∑ d ∈ hS.toFinset, (if d ∈ S then (1 : ℤ) else 0) = ∑ d ∈ hS.toFinset, (1 : ℤ) :=
      Finset.sum_congr rfl fun d hd ↦ ite_eq_left (hS.mem_toFinset.mp hd)
    _ = _ := by simp


variable {k : Type*} [Field k] {n r : ℕ}

/-- **Multigraded Hilbert–Serre theorem.** Let $k$ be a field and grade $k[x_0, \dots, x_{n-1}]$ by
$\mathbb{N}^r$, giving $x_i$ the degree $w_i$, where every $w_i$ is nonzero. For every homogeneous
ideal $I$, the Hilbert series $\sum_a \dim_k (k[x]/I)_a\, t^a$ of $k[x]/I$ times
$\prod_i (1 - t^{w_i})$ is a polynomial in $t_1, \dots, t_r$ with integer coefficients. -/
public theorem hilbertSerre (w : Fin n → (Fin r →₀ ℕ)) [Fact (∀ i, w i ≠ 0)]
    (I : HomogeneousIdeal (weightedHomogeneousSubmodule k w)) :
    ∃ p : MvPolynomial (Fin r) ℤ,
      hilbertSeries w I * denominator w = (p : MvPowerSeries (Fin r) ℤ) := by
  classical
  let m : MonomialOrder (Fin n) := MonomialOrder.lex
  obtain ⟨s, hs, hcover⟩ := finite_leading_cover m I.toIdeal
  have hstd (d : Fin n →₀ ℕ) :
      (∀ p ∈ I.toIdeal, p ≠ 0 → ¬m.degree p ≤ d) ↔ ∀ e ∈ s, ¬e ≤ d := by
    constructor
    · intro h e he
      obtain ⟨p, hp, hne, hdeg⟩ := hs e he
      simpa only [hdeg] using h p hp hne
    · intro h p hp hne hpd
      obtain ⟨e, he, hep⟩ := hcover p hp hne
      exact h e he (hep.trans hpd)
  let v : Fin n → MvPolynomial (Fin r) ℤ := fun i ↦ monomial (w i) 1
  let φ : Fin n → MvPowerSeries (Fin r) ℤ := fun i ↦ MvPowerSeries.monomial (w i) 1
  have hsubst : MvPowerSeries.HasSubst φ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      simp [φ, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_monomial, Ne.symm ((Fact.out : ∀ i, w i ≠ 0) i)]
  have hHilbert : hilbertSeries w I = MvPowerSeries.subst φ (standardSeries s) := by
    ext a
    rw [coeff_hilbertSeries, finrank_standard w m I a, coeff_standardSubst]
    simp_rw [hstd]
  have hDen : MvPowerSeries.subst φ
      (∏ i : Fin n, (1 - MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℤ))) =
        denominator w := by
    rw [← MvPowerSeries.substAlgHom_apply hsubst, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change MvPowerSeries.substAlgHom hsubst (1 - MvPowerSeries.X i) = 1 - φ i
    simp only [map_sub, map_one, MvPowerSeries.substAlgHom_X]
  have hv (q : MvPolynomial (Fin n) ℤ) :
      ((MvPolynomial.aeval v q : MvPolynomial (Fin r) ℤ) : MvPowerSeries (Fin r) ℤ) =
        MvPowerSeries.subst φ (q : MvPowerSeries (Fin n) ℤ) := by
    rw [MvPowerSeries.subst_coe]
    have heq : (MvPolynomial.coeToMvPowerSeries.algHom ℤ).comp (MvPolynomial.aeval v) =
        MvPolynomial.aeval φ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [v, φ, MvPolynomial.coeToMvPowerSeries.algHom_apply]
    simpa using AlgHom.congr_fun heq q
  obtain ⟨p, hp⟩ := standard_numerator s
  refine ⟨MvPolynomial.aeval v p, ?_⟩
  rw [hHilbert, ← hDen, ← MvPowerSeries.subst_mul hsubst, hp, ← hv]

end MathlibExt.AlgebraicGeometry.MultigradedHilbertSerre

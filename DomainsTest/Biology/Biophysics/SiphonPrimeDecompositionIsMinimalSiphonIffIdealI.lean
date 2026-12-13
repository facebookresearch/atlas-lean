/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SiphonPrimeDecompositionIsMinimalSiphonIffIdealI
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Tests for minimal siphons from the binomial ideal -/

namespace DomainsTest.Biology.Biophysics.SiphonPrimeDecompositionIsMinimalSiphonIffIdealI

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

private def atom (a i : Bool) : ℕ := if i = a then 1 else 0

private def chainNetwork : ReactionNetwork Bool Unit where
  src := fun _ => atom true
  prod := fun _ => atom false

private theorem chain_src_eq (i : Bool) :
    chainNetwork.src () i = atom true i := rfl

private theorem chain_prod_eq (i : Bool) :
    chainNetwork.prod () i = atom false i := rfl

private theorem atom_true_true : atom true true = 1 := rfl

private theorem atom_true_false : atom true false = 0 := rfl

private theorem atom_false_true : atom false true = 0 := rfl

private theorem atom_false_false : atom false false = 1 := rfl

private theorem chain_src_hit_iff (U : Finset Bool) :
    (∃ i ∈ U, 0 < chainNetwork.src () i) ↔ true ∈ U := by
  constructor
  · rintro ⟨i, hi, hpos⟩
    rw [chain_src_eq] at hpos
    cases i
    · rw [atom_true_false] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact hi
  · exact fun ha => ⟨true, ha, by rw [chain_src_eq, atom_true_true]; exact one_pos⟩

private theorem chain_prod_hit_iff (U : Finset Bool) :
    (∃ i ∈ U, 0 < chainNetwork.prod () i) ↔ false ∈ U := by
  constructor
  · rintro ⟨i, hi, hpos⟩
    rw [chain_prod_eq] at hpos
    cases i
    · exact hi
    · rw [atom_false_true] at hpos
      exact absurd hpos (lt_irrefl 0)
  · exact fun ha => ⟨false, ha, by rw [chain_prod_eq, atom_false_false]; exact one_pos⟩

private theorem chain_allOccur : AllSpeciesOccur chainNetwork := by
  intro s
  cases s
  · exact ⟨(), Or.inr (by rw [chain_prod_eq, atom_false_false]; exact one_pos)⟩
  · exact ⟨(), Or.inl (by rw [chain_src_eq, atom_true_true]; exact one_pos)⟩

private theorem chain_siphon_singleton : IsSiphon chainNetwork {true} := by
  rw [isSiphon_iff_reaction_closed]
  refine ⟨Finset.singleton_nonempty _, ?_⟩
  rintro r ⟨i, hi, hpos⟩
  cases r
  rw [chain_prod_eq] at hpos
  rw [Finset.mem_singleton] at hi
  subst hi
  rw [atom_false_true] at hpos
  exact absurd hpos (lt_irrefl 0)

-- The only minimal siphon of the chain `true → false` is the reactant singleton.
private theorem chain_isMinimalSiphon_iff (Z : Finset Bool) :
    IsMinimalSiphon chainNetwork Z ↔ Z = {true} := by
  constructor
  · rintro ⟨hS, hmin⟩
    obtain ⟨hne, hclosed⟩ := isSiphon_iff_reaction_closed.mp hS
    have htrue : true ∈ Z := by
      obtain ⟨i, hi⟩ := hne
      cases i
      · have h := hclosed () ((chain_prod_hit_iff Z).mpr hi)
        exact (chain_src_hit_iff Z).mp h
      · exact hi
    have hsub : ({true} : Finset Bool) ⊆ Z := Finset.singleton_subset_iff.mpr htrue
    exact (hmin {true} chain_siphon_singleton hsub).symm
  · rintro rfl
    refine ⟨chain_siphon_singleton, ?_⟩
    intro Z' hS' hsub
    obtain ⟨hne', -⟩ := isSiphon_iff_reaction_closed.mp hS'
    obtain ⟨i, hi⟩ := hne'
    have hi' : i ∈ ({true} : Finset Bool) := hsub hi
    rw [Finset.mem_singleton] at hi'
    subst hi'
    exact le_antisymm hsub (Finset.singleton_subset_iff.mpr hi)

private theorem chain_mem_of_mono_src (P : Ideal (MvPolynomial Bool ℚ)) [P.IsPrime]
    (h : mono (chainNetwork.src ()) ∈ P) : X true ∈ P := by
  have hP : P.IsPrime := inferInstance
  rw [mono, Ideal.IsPrime.prod_mem_iff] at h
  simp only [Finset.mem_univ, true_and] at h
  obtain ⟨i, hi⟩ := h
  rw [chain_src_eq] at hi
  cases i
  · rw [atom_true_false, pow_zero] at hi
    exact (hP.one_notMem hi).elim
  · rw [atom_true_true, pow_one] at hi
    exact hi

-- Every prime over the chain's ideal contains the reactant variable.
private theorem chain_mem_of_prime (P : Ideal (MvPolynomial Bool ℚ)) [P.IsPrime]
    (hle : idealI chainNetwork ⊔ prodIdeal ≤ P) : X true ∈ P := by
  have hP : P.IsPrime := inferInstance
  obtain ⟨hleI, hleprod⟩ := sup_le_iff.mp hle
  rw [prodIdeal, Ideal.span_singleton_le_iff_mem] at hleprod
  rw [Ideal.IsPrime.prod_mem_iff] at hleprod
  simp only [Finset.mem_univ, true_and] at hleprod
  obtain ⟨s, hs⟩ := hleprod
  cases s
  · have hgen : mono (chainNetwork.src ()) *
        (mono (chainNetwork.prod ()) - mono (chainNetwork.src ())) ∈ P :=
      hleI (Ideal.subset_span ⟨(), rfl⟩)
    rcases hP.mem_or_mem hgen with hsrc | hdiff
    · exact chain_mem_of_mono_src P hsrc
    · have hprodmem : mono (chainNetwork.prod ()) ∈ P := by
        have hdvd : X false ∣ mono (chainNetwork.prod ()) := by
          have hpos1 : 1 ≤ chainNetwork.prod () false := by
            rw [chain_prod_eq, atom_false_false]
          have h1 := pow_dvd_pow (X false : MvPolynomial Bool ℚ) hpos1
          rw [pow_one] at h1
          have hmem : (X false : MvPolynomial Bool ℚ) ^ chainNetwork.prod () false ∣
              mono (chainNetwork.prod ()) := by
            rw [mono]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ false)
          exact dvd_trans h1 hmem
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact P.mul_mem_right c hs
      have hsrcmem : mono (chainNetwork.src ()) ∈ P := by
        have hsub := P.sub_mem hprodmem hdiff
        have heq : mono (chainNetwork.src ()) = mono (chainNetwork.prod ()) -
            (mono (chainNetwork.prod ()) - mono (chainNetwork.src ())) := by abel
        rwa [heq]
      exact chain_mem_of_mono_src P hsrcmem
  · exact hs

private noncomputable def chainCoord : Ideal (MvPolynomial Bool ℚ) :=
  Ideal.span (X '' (↑({true} : Finset Bool) : Set Bool))

private theorem chainCoord_mem_X : X true ∈ chainCoord :=
  Ideal.subset_span ⟨true, Finset.mem_coe.mpr (Finset.mem_singleton_self true), rfl⟩

private theorem chainCoord_ge : idealI chainNetwork ⊔ prodIdeal ≤ chainCoord := by
  rw [sup_le_iff]
  constructor
  · rw [idealI, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    cases r
    change mono (chainNetwork.src ()) *
      (mono (chainNetwork.prod ()) - mono (chainNetwork.src ())) ∈ chainCoord
    have hmem : mono (chainNetwork.src ()) ∈ chainCoord := by
      have hdvd : X true ∣ mono (chainNetwork.src ()) := by
        have hpos1 : 1 ≤ chainNetwork.src () true := by
          rw [chain_src_eq, atom_true_true]
        have h1 := pow_dvd_pow (X true : MvPolynomial Bool ℚ) hpos1
        rw [pow_one] at h1
        have hmem' : (X true : MvPolynomial Bool ℚ) ^ chainNetwork.src () true ∣
            mono (chainNetwork.src ()) := by
          rw [mono]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ true)
        exact dvd_trans h1 hmem'
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact Ideal.mul_mem_right _ _ chainCoord_mem_X
    exact Ideal.mul_mem_right _ _ hmem
  · rw [prodIdeal, Ideal.span_singleton_le_iff_mem]
    have hdvd : X true ∣ (∏ s, X s : MvPolynomial Bool ℚ) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ true)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Ideal.mul_mem_right _ _ chainCoord_mem_X

-- Every minimal prime over the chain's ideal sees exactly the reactant variable.
private theorem chain_varSet_of_memPrime (P : Ideal (MvPolynomial Bool ℚ))
    (hP : P ∈ (idealI chainNetwork ⊔ prodIdeal).minimalPrimes) :
    varSet P = {true} := by
  have hprime : P.IsPrime := hP.isPrime
  have hCP : chainCoord ≤ P := by
    rw [chainCoord, Ideal.span_le]
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [Finset.mem_coe, Finset.mem_singleton] at hs
    subst hs
    exact chain_mem_of_prime P hP.le
  have hCprime : chainCoord.IsPrime := span_X_image_isPrime _
  have hmin : Minimal (fun q : Ideal (MvPolynomial Bool ℚ) =>
      q.IsPrime ∧ idealI chainNetwork ⊔ prodIdeal ≤ q) P := hP
  have heq := hmin.eq_of_le ⟨hCprime, chainCoord_ge⟩ hCP
  have hvar := varSet_span_X_image ({true} : Finset Bool)
  rw [← heq]
  exact hvar

-- The only minimal variable set of the chain's ideal is the reactant singleton.
private theorem chain_isMinimalVarSet_iff (Z : Finset Bool) :
    IsMinimalVarSet (idealI chainNetwork) Z ↔ Z = {true} := by
  constructor
  · rintro ⟨⟨P, hP, rfl⟩, -⟩
    exact chain_varSet_of_memPrime P hP
  · rintro rfl
    have hCprime : chainCoord.IsPrime := span_X_image_isPrime _
    obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le chainCoord_ge
    refine ⟨⟨Q, hQ, chain_varSet_of_memPrime Q hQ⟩, ?_⟩
    intro P hP _
    exact chain_varSet_of_memPrime P hP

-- Both directions of the main theorem on the chain network.
example : IsMinimalSiphon chainNetwork {true} :=
  (isMinimalSiphon_iff_idealI _ chain_allOccur _).mpr
    ((chain_isMinimalVarSet_iff _).mpr rfl)

example : IsMinimalVarSet (idealI chainNetwork) {true} :=
  (isMinimalSiphon_iff_idealI _ chain_allOccur _).mp
    ((chain_isMinimalSiphon_iff _).mpr rfl)

end DomainsTest.Biology.Biophysics.SiphonPrimeDecompositionIsMinimalSiphonIffIdealI

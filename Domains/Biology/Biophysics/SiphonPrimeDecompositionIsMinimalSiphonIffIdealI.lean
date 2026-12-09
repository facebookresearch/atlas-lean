/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SiphonPrimeDecomposition

/-!
# Minimal siphons from the binomial ideal

For a reaction network on finitely many species, each occurring in some complex, the minimal
siphons are the inclusion-minimal variable sets of the minimal primes over the binomial ideal
`I_G` plus the product ideal. This module moves `idealI` from the wanted module and proves
`isMinimalSiphon_iff_idealI`: the variable set of a prime over `I_G + ⟨c_1 ⋯ c_s⟩` is a siphon
by analysing the generators `c^{src r} (c^{prod r} - c^{src r})`, and every siphon contains the
variable set of a minimal prime below the kernel of evaluation at its `{0,1}`-point.

## References

* A. Shiu and B. Sturmfels, "Siphons in chemical reaction networks", Bulletin of
  Mathematical Biology 72 (2010) 1448–1463, arXiv:0904.4529, Theorem 3.1.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial

variable {S ρ : Type*} [Fintype S] [DecidableEq S]

/-- `I_G = ⟨c^{src r} (c^{prod r} - c^{src r})⟩`. -/
noncomputable def idealI (N : ReactionNetwork S ρ) : Ideal (MvPolynomial S ℚ) :=
  Ideal.span (Set.range fun r => mono (N.src r) * (mono (N.prod r) - mono (N.src r)))

private theorem mem_varSet' {S : Type*} [Fintype S] {P : Ideal (MvPolynomial S ℚ)}
    {i : S} : i ∈ varSet P ↔ X i ∈ P := by
  simp [varSet]

private theorem exists_var_of_mono_mem {S : Type*} [Fintype S]
    {P : Ideal (MvPolynomial S ℚ)} [P.IsPrime] {y : S → ℕ} (h : mono y ∈ P) :
    ∃ a, X a ∈ P ∧ 0 < y a := by
  have hP : P.IsPrime := inferInstance
  rw [mono, Ideal.IsPrime.prod_mem_iff] at h
  simp only [Finset.mem_univ, true_and] at h
  obtain ⟨a, ha⟩ := h
  by_cases h0 : y a = 0
  · simp only [h0, pow_zero] at ha
    exact absurd ha hP.one_notMem
  · refine ⟨a, (hP.pow_mem_iff_mem _ (Nat.pos_of_ne_zero h0)).mp ha, ?_⟩
    exact Nat.pos_of_ne_zero h0

private theorem isSiphon_varSet_of_le {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (P : Ideal (MvPolynomial S ℚ)) [P.IsPrime]
    (hle : idealI N ⊔ prodIdeal ≤ P) : IsSiphon N (varSet P) := by
  have hP : P.IsPrime := inferInstance
  rw [isSiphon_iff_reaction_closed]
  obtain ⟨hleI, hleprod⟩ := sup_le_iff.mp hle
  refine ⟨?_, ?_⟩
  · rw [prodIdeal, Ideal.span_singleton_le_iff_mem] at hleprod
    rw [Ideal.IsPrime.prod_mem_iff] at hleprod
    simp only [Finset.mem_univ, true_and] at hleprod
    obtain ⟨i, hi⟩ := hleprod
    exact ⟨i, mem_varSet'.mpr hi⟩
  · intro r hr
    have hgen : mono (N.src r) * (mono (N.prod r) - mono (N.src r)) ∈ P :=
      hleI (Ideal.subset_span ⟨r, rfl⟩)
    rcases hP.mem_or_mem hgen with hsrc | hdiff
    · obtain ⟨a, haX, hapos⟩ := exists_var_of_mono_mem hsrc
      exact ⟨a, mem_varSet'.mpr haX, hapos⟩
    · obtain ⟨z, hz, hpos⟩ := hr
      have hprodmem : mono (N.prod r) ∈ P := by
        have hXz : X z ∈ P := mem_varSet'.mp hz
        have hdvd : X z ∣ mono (N.prod r) := by
          have hpos1 : 1 ≤ N.prod r z := hpos
          have h1 := pow_dvd_pow (X z : MvPolynomial S ℚ) hpos1
          rw [pow_one] at h1
          exact dvd_trans h1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ z))
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact P.mul_mem_right c hXz
      have hsrcmem : mono (N.src r) ∈ P := by
        have hsub := P.sub_mem hprodmem hdiff
        have heq : mono (N.src r)
            = mono (N.prod r) - (mono (N.prod r) - mono (N.src r)) := by abel
        rwa [heq]
      obtain ⟨a, haX, hapos⟩ := exists_var_of_mono_mem hsrcmem
      exact ⟨a, mem_varSet'.mpr haX, hapos⟩

private theorem exists_minimalPrime_varSet_subset {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (U : Finset S) (hU : IsSiphon N U) :
    ∃ Q ∈ (idealI N ⊔ prodIdeal).minimalPrimes, varSet Q ⊆ U := by
  classical
  obtain ⟨hne, hclosed⟩ := isSiphon_iff_reaction_closed.mp hU
  let u : S → ℚ := fun s => if s ∈ U then 0 else 1
  have hu0 : ∀ s ∈ U, u s = 0 := fun s hs => ite_eq_left hs
  have hu1 : ∀ s ∉ U, u s = 1 := fun s hs => ite_eq_right hs
  set φ : MvPolynomial S ℚ →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) u with hφdef
  have hmono : ∀ y : S → ℕ, φ (mono y) = ∏ s, u s ^ y s := by
    intro y
    simp only [hφdef, mono, map_prod, map_pow, eval₂Hom_X']
  have hzero : ∀ y : S → ℕ, φ (mono y) = 0 ↔ ∃ s ∈ U, 0 < y s := by
    intro y
    rw [hmono y, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨s, -, hs⟩
      by_cases hsu : s ∈ U
      · refine ⟨s, hsu, Nat.pos_of_ne_zero fun h => ?_⟩
        simp [hu0 s hsu, h] at hs
      · rw [hu1 s hsu, one_pow] at hs
        exact absurd hs one_ne_zero
    · rintro ⟨s, hsu, hpos⟩
      refine ⟨s, Finset.mem_univ s, ?_⟩
      rw [hu0 s hsu]
      exact zero_pow hpos.ne'
  have hIP : idealI N ⊔ prodIdeal ≤ RingHom.ker φ := by
    rw [sup_le_iff]
    constructor
    · rw [idealI, Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      change mono (N.src r) * (mono (N.prod r) - mono (N.src r)) ∈ RingHom.ker φ
      rw [RingHom.mem_ker, map_mul, map_sub]
      by_cases hsrc : ∃ s ∈ U, 0 < N.src r s
      · rw [(hzero _).mpr hsrc, zero_mul]
      · have e1 : φ (mono (N.src r)) = 1 := by
          rw [hmono]
          apply Finset.prod_eq_one
          intro s _
          by_cases hsu : s ∈ U
          · have hz : N.src r s = 0 :=
              Nat.eq_zero_of_not_pos fun h => hsrc ⟨s, hsu, h⟩
            rw [hu0 s hsu, hz, pow_zero]
          · rw [hu1 s hsu, one_pow]
        have e2 : φ (mono (N.prod r)) = 1 := by
          rw [hmono]
          apply Finset.prod_eq_one
          intro s _
          by_cases hsu : s ∈ U
          · have hz : N.prod r s = 0 :=
              Nat.eq_zero_of_not_pos fun h => hsrc (hclosed r ⟨s, hsu, h⟩)
            rw [hu0 s hsu, hz, pow_zero]
          · rw [hu1 s hsu, one_pow]
        rw [e1, e2, sub_self, mul_zero]
    · rw [prodIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_prod]
      obtain ⟨i, hi⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      change φ (X i) = 0
      rw [hφdef, eval₂Hom_X']
      exact hu0 i hi
  have hsurj : Function.Surjective φ := fun q => ⟨C q, by simp [hφdef]⟩
  have hmax : (RingHom.ker φ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ hsurj
  have := hmax.isPrime
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
  refine ⟨Q, hQ, ?_⟩
  have hvar : varSet (RingHom.ker φ) = U := by
    ext i
    rw [mem_varSet', RingHom.mem_ker, hφdef, eval₂Hom_X']
    by_cases hi : i ∈ U
    · simp [hu0 i hi, hi]
    · simp [hu1 i hi, hi]
  rw [← hvar]
  exact fun i hi => mem_varSet'.mpr (hQP (mem_varSet'.mp hi))

omit [DecidableEq S] in
/-- **Minimal siphons from the binomial ideal `I_G`** (Shiu and Sturmfels 2010, Theorem 3.1, first
clause): for a network on finitely many species, each of which occurs in some complex, a finite set
`Z` of species is a minimal siphon iff it is inclusion-minimal among the sets `{i : c_i ∈ P}` for
`P` a minimal prime of `I_G + ⟨c_1 ⋯ c_s⟩`.

Source: Shiu and Sturmfels (2010), Theorem 3.1. -/
public theorem isMinimalSiphon_iff_idealI (N : ReactionNetwork S ρ)
    (hocc : AllSpeciesOccur N) (Z : Finset S) :
    IsMinimalSiphon N Z ↔ IsMinimalVarSet (idealI N) Z := by
  -- `hocc` is required by the pinned interface; the argument below does not use it.
  have _ : AllSpeciesOccur N := hocc
  rw [show IsMinimalSiphon N Z ↔ Minimal (IsSiphon N) Z by
    simp only [IsMinimalSiphon, minimal_iff, eq_comm (a := Z)]]
  rw [show IsMinimalVarSet (idealI N) Z ↔
      Minimal (fun U => ∃ P ∈ (idealI N ⊔ prodIdeal).minimalPrimes, varSet P = U) Z by
    constructor
    · rintro ⟨hZ, hmin⟩
      refine ⟨hZ, ?_⟩
      rintro _ ⟨P, hP, rfl⟩ hle
      exact (hmin P hP hle).ge
    · intro hZ
      exact ⟨hZ.prop, fun P hP hle => hZ.eq_of_le ⟨P, hP, rfl⟩ hle⟩]
  apply minimal_iff_minimal_of_imp_of_forall
  · rintro _ ⟨P, hP, rfl⟩
    have := hP.isPrime
    exact isSiphon_varSet_of_le N P hP.le
  · intro U hU
    obtain ⟨Q, hQ, hsub⟩ := exists_minimalPrime_varSet_subset N U hU
    exact ⟨varSet Q, hsub, Q, hQ, rfl⟩

end WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

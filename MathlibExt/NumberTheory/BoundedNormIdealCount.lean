/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic

/-!
# An explicit upper bound for integral ideals of bounded norm

An ideal of norm at most $M$ has at most $\lfloor\log_2 M\rfloor$ prime factors with
multiplicity. Use bounded words in the possible prime ideals, allowing the unit ideal
as a padding symbol. At most the field degree many prime ideals lie over each rational
prime, by the ramification-inertia degree sum.
-/

namespace MathlibExt.NumberTheory
open NumberField Ideal UniqueFactorizationMonoid

private lemma alphabet (K : Type*) [Field K] [NumberField K] (M : ℕ) (hM : 1 ≤ M) :
    ∃ S : Finset (Ideal (𝓞 K)), 1∈S ∧ S.card≤Module.finrank ℚ K*M ∧
      ∀ P : Ideal (𝓞 K), Prime P → P.absNorm≤M → P∈S := by
  classical
  let A := 𝓞 K; let n := Module.finrank ℚ K
  let fiber (p : ℕ) := ((Algebra.QuasiFinite.finite_primesOver (S := A)
    (Ideal.span {(p:ℤ)}))).toFinset
  let primes := (Finset.Icc 2 M).filter Nat.Prime
  let S := insert (1 : Ideal A) (primes.biUnion fiber)
  refine ⟨S,Finset.mem_insert_self ..,?_,?_⟩
  · have bound (p : ℕ) (h : p ∈ primes) : (fiber p).card≤n := by
      have hp := (Finset.mem_filter.mp h).2; let : Fact p.Prime := ⟨hp⟩
      let P := Ideal.span {(p:ℤ)}
      have pn : P≠⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
      let := (Algebra.QuasiFinite.finite_primesOver (S := A) P).fintype
      have c : (fiber p).card=Fintype.card (P.primesOver A) := by
        change (Algebra.QuasiFinite.finite_primesOver P).toFinset.card=_
        exact Set.Finite.card_toFinset _
      dsimp only [n]; rw [c,← RingOfIntegers.rank K,
        ← Ideal.sum_ramification_inertia_eq_finrank P A,Fintype.card_eq_sum_ones]
      apply Finset.sum_le_sum; intro q _; let := q.prop.1; let := q.prop.2
      exact Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' q.val pn)
        (Ideal.inertiaDeg_pos q.val ℤ)
    have h1 := Finset.card_insert_le (1:Ideal A) (primes.biUnion fiber)
    have h2 := Finset.card_biUnion_le (s := primes) (t := fiber)
    have h3 := Finset.sum_le_sum bound
    have h4 : primes.card≤M-1 := by apply (Finset.card_filter_le ..).trans; simp
    have pos : 1≤n := Module.finrank_pos
    dsimp only [S]; apply h1.trans; apply Nat.succ_le_of_lt
    have le := h2.trans h3; simp only [Finset.sum_const,nsmul_eq_mul] at le
    nlinarith [Nat.mul_le_mul_right n h4,Nat.sub_add_cancel hM]
  · intro P hp hn; let p := (P.under ℤ).absNorm
    have nz := Ideal.under_ne_bot ℤ hp.ne_zero
    have prime := (Ideal.isPrime_of_prime hp).under ℤ
    have pr : Nat.Prime p := by
      apply Nat.prime_iff_prime_int.mpr
      apply (Ideal.span_singleton_prime (by
        exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr nz : (p:ℤ)≠0)).mp
      simpa [p,Int.ideal_span_absNorm_eq_self] using prime
    have small : p≤M :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero))
      (Int.absNorm_under_dvd_absNorm P)).trans hn
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨pr.two_le,small⟩,pr⟩,?_⟩)
    exact (Set.Finite.mem_toFinset _).mpr ⟨Ideal.isPrime_of_prime hp,Int.liesOver_span_absNorm _⟩

private lemma normLength {K : Type*} [Field K] [NumberField K] (L : List (Ideal (𝓞 K)))
    (h : ∀ P ∈ L, Prime P) : 2^L.length≤L.prod.absNorm := by
  induction L with
  | nil => simp
  | cons P l ih =>
    have hp := h P (by simp)
    have pos := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
    have ne : P.absNorm≠1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
    simpa [pow_succ,mul_comm] using Nat.mul_le_mul (by omega : 2≤P.absNorm)
      (ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

/-- **Degree and norm cutoff give an explicit bound on the number of integral ideals.**
For a degree-$n$ number field, there are at most $(nM)^{\log_2 M}$ nonzero integral
ideals of norm at most $M$, including the unit ideal when $M=1$.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 14,
Lemma 14.21, p. 8, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes14.pdf>.
This is the integer-cutoff case $M\ge1$; the zero ideal is not counted. -/
public theorem bounded_norm_ideal_count (K : Type*) [Field K] [NumberField K] (M : ℕ) (hM : 1 ≤ M) :
    (({I : Ideal (𝓞 K) | I≠⊥ ∧ I.absNorm≤M}.ncard : ℕ) : ℝ) ≤
      ((Module.finrank ℚ K:ℝ)*M)^(Real.logb 2 M) := by
  classical
  obtain ⟨S,unit,card,contains⟩ := alphabet K M hM
  let k := Nat.log 2 M
  let X := {I : Ideal (𝓞 K) // I≠⊥ ∧ I.absNorm≤M}
  have repr (I : X) : ∃ f : Fin k → S, ∏ i, (f i).val=I.val := by
    let L := (normalizedFactors I.val).toList
    have prime (P : Ideal (𝓞 K)) (hp : P∈L) : Prime P :=
      prime_of_normalized_factor P (by simpa [L] using hp)
    have prod : L.prod=I.val := (Multiset.prod_toList _).trans
      (Ideal.prod_normalizedFactors_eq_self I.prop.1)
    have length : L.length≤k := Nat.le_log_of_pow_le (by decide)
      ((normLength L prime).trans (prod ▸ I.prop.2))
    let T := L ++ List.replicate (k-L.length) (1:Ideal (𝓞 K))
    have len : T.length=k := by simp [T]; omega
    have inS (P : Ideal (𝓞 K)) (hp : P∈T) : P∈S := by
      rcases List.mem_append.mp hp with left|right
      · apply contains P (prime _ left)
        have dv := dvd_of_mem_normalizedFactors
          (show P ∈ normalizedFactors I.val by simpa [L] using left)
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.prop.1))
          (map_dvd Ideal.absNorm dv)).trans I.prop.2
      · rwa [(List.eq_of_mem_replicate right)]
    let g (i : Fin T.length) : S := ⟨T.get i,inS _ (List.get_mem ..)⟩
    refine ⟨fun i ↦ g (Fin.cast len.symm i),?_⟩
    rw [← (finCongr len).prod_comp]; simp only [finCongr_apply,Fin.cast_cast,Fin.cast_refl]
    change ∏ i : Fin T.length, T.get i=I.val
    rw [← Fin.prod_ofFn]; change (List.ofFn fun i : Fin T.length ↦ T[i.val]).prod=I.val
    rw [List.ofFn_getElem]; simp only [T,List.prod_append,List.prod_replicate,one_pow,mul_one,prod]
  choose f hf using repr
  have inj : Function.Injective f := fun a b eq ↦ Subtype.ext ((hf a).symm.trans (eq ▸ hf b))
  let := Finite.of_injective f inj
  have count := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_finsetCard] at count
  have h := count.trans (Nat.pow_le_pow_left card k)
  rw [Set.ncard_def]; change (Nat.card X:ℝ)≤_
  calc _ ≤ ((Module.finrank ℚ K:ℝ)*M)^k := by exact_mod_cast h
       _ ≤ _ := by
         rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le
         · exact_mod_cast (Nat.mul_pos Module.finrank_pos (by omega : 0<M))
         · dsimp only [k]; rw [← Real.natFloor_logb_natCast 2 M]
           exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM))

end MathlibExt.NumberTheory

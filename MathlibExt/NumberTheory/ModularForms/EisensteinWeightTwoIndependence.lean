/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/EisensteinWt2/Engine.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Separation.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Counting.lean`,
`ZInQKernel/Contrib/EisensteinWt2/MSBound.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Growth.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Hecke.lean`,
`ZInQKernel/Contrib/EisensteinWt2/Independence.lean` and
`ZInQKernel/Contrib/EisensteinWt2/Weights.lean`
(https://github.com/Deicyde/diophantine-z-q, commit
`a521d8c0c2240de0e9e3195419075dd27c15a534`):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy

Changes:
* `sigmaChar` takes the exponent `k` as an argument (the source fixes `k = 1`), and its eigenvector
  property is restated as `FormalHecke.IsEigensystem`, for every `k`.
* The index data `EisIdx`, `TrivIdx` and `EisKeyW` and the sequences `keySeq` and `posSeq` are
  replaced by the structure `EisensteinSeries.CharacterTriple` and the power series
  `PowerSeries.expand t _ (PowerSeries.mk (sigmaChar 1 ψ φ))`. The parity condition and the
  exclusion of the trivial pair of characters are dropped from the index data, so the family is
  larger; the combinations `σ(n) - t σ(n / t)` are not part of it.
* The sequence operators `degenSeq` and `heckeSeq` are replaced by `PowerSeries.heckeU` and
  `PowerSeries.heckeV` of `MathlibExt.NumberTheory.ModularForms.FormalHeckeReduction`, and by
  Mathlib's `PowerSeries.expand` in the statements.
* The space `msBound` and its restatement of Mathlib's mean-square bound are replaced by a private
  submodule defined by the conclusion of `CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO`,
  which is used directly.
* The cusp-form statement assumes that the whole `q`-expansion lies in the span and concludes that
  the cusp form is zero (by `ModularFormClass.eq_of_forall_qCoeff_eq`), instead of the vanishing of
  its coefficients of positive index.
* The joint-eigenvector lemma is stated over any field.
* Declarations are renamed after Mathlib's conventions, helper lemmas are made private, and the
  proofs are updated to Lean 4.36 and the pinned Mathlib.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.NumberTheory.ModularForms.FormalHeckeReduction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.Bounds
import MathlibExt.NumberTheory.ModularForms.QCoeffExt

/-!
# Linear independence of the weight-two Eisenstein coefficient sequences

For `k : ℕ` and Dirichlet characters `ψ` modulo `u` and `φ` modulo `v`, the twisted divisor sum
`EisensteinSeries.sigmaChar k ψ φ n` is `σ_k^{ψ,φ}(n) = ∑_{d ∣ n} ψ(n / d) φ(d) d ^ k`. For
primitive `ψ` and `φ` with `t u v ∣ N` and `ψ φ` inducing a character `χ` modulo `N`, this file
studies the power series `∑_{n ≥ 1} σ₁^{ψ,φ}(n) q^{t n}`. They are formal divisor-sum series,
defined for every such pair `(ψ, φ)`, and the linear independence and the statement on cusp forms
below hold for all of them, with no parity condition.

The classical interpretation of these series needs admissible characters. In Diamond–Shurman,
§4.5–4.6, the numbers `σ_k^{ψ,φ}(n)`, `n ≥ 1`, are, up to a constant factor, the coefficients of
positive index of the Eisenstein series `E_{k+1}^{ψ,φ}` of weight `k + 1` with character `ψ φ`
only for admissible pairs, which satisfy in particular `ψ(-1) φ(-1) = (-1) ^ (k + 1)`. In weight
two this asks that `ψ φ` be even, and then `∑_{n ≥ 1} σ₁^{ψ,φ}(n) q^{t n}` has, up to a constant
factor, the coefficients of positive index of `E₂^{ψ,φ}(t τ)`, with a separate exception for the
trivial pair: for `ψ = φ = 1` the Eisenstein series would be `E₂(t τ)`, which is not modular, and
Diamond–Shurman use `E₂(τ) - t E₂(t τ)` instead.

For odd `ψ φ` there is no such Eisenstein series: a modular form `f` of weight two with an odd
character is zero, as its transformation law under `-1` gives `f = -f` (see
`ModularForm.HasNebentypus.neg_one_eq`). For example, for `N = 3` and `t = 1`, the nontrivial
character `ψ` modulo `3` and the trivial character `φ` modulo `1` form a triple of
`CharacterTriple 3 ψ`. Here `ψ(-1) = -1`, so every modular form of weight two with character `ψ`
is zero, while the series of the triple has the coefficient `1` at `q`.

This file works with the power series only and does not construct the Eisenstein series.

## Main definitions

* `EisensteinSeries.sigmaChar k ψ φ`: the twisted divisor sum `σ_k^{ψ,φ}`.
* `EisensteinSeries.CharacterTriple N χ`: the triples `(ψ, φ, t)` of primitive Dirichlet
  characters `ψ` modulo `u`, `φ` modulo `v` and `t ≠ 0` with `t u v ∣ N` such that `ψ φ` induces
  `χ`.

## Main results

* `EisensteinSeries.isEigensystem_sigmaChar`: `σ_k^{ψ,φ}` is a formal Hecke eigensystem, the
  coefficient of the Hecke recurrence at a prime `ℓ` being `ψ(ℓ) φ(ℓ) ℓ ^ k`. This coefficient is
  not the value of the nebentypus: for the trivial characters it is `ℓ ^ k`, while the character
  value at a good prime is `1`.
* `EisensteinSeries.linearIndependent_expand_sigmaChar`: the power series
  `∑_n σ₁^{ψ,φ}(n) q^{t n}`, over the triples of `CharacterTriple N χ`, are linearly independent
  over `ℂ`.
* `EisensteinSeries.eq_zero_of_qExpansion_mem_span`: a cusp form of weight two on `Γ₁(N)` whose
  `q`-expansion lies in their span is zero.
* `Module.End.coeff_eq_zero_of_sum_smul_mem`: joint eigenvectors of a family of linear maps are
  linearly independent modulo an invariant submodule as soon as those sharing one system of
  eigenvalues are.
* `Nat.exists_two_primes_natCast_eq`, `DirichletCharacter.eq_and_heq_of_forall_prime_add_mul_eq`
  and `ArithmeticFunction.exists_le_card_filter_sigma_le`: two primes in an invertible class; the
  numbers `ψ(p) + φ(p) p` determine a pair of primitive characters; a density bound for
  `σ(m) / m` along `m ≡ 1 (mod N)`.

## Proof

The Hecke operators `T_p = U_p + χ(p) p V_p`, `p ∤ N`, act on these power series with eigenvalues
`ψ(p) + φ(p) p`, which determine `(ψ, φ)`; triples with the same eigenvalues differ only in `t`.
Such a combination `∑_t c_t σ₁^{ψ,φ}(n / t)` with some `c_t ≠ 0` has mean square
`∑_{n < M} |a_n|²` at least of order `M³` (from `|σ₁^{ψ,φ}(m)| ≥ 2 m - σ(m)` for
`m ≡ 1 (mod N)` and the density bound), while the `q`-coefficients of a weight-two cusp form have
mean square `O(M²)` (`CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO`). The space of
power series with mean square `O(M²)` is stable under the `T_p`, and
`Module.End.coeff_eq_zero_of_sum_smul_mem` assembles the eigenvalue systems.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §4.5–4.6, Theorem 4.6.2.
* T. Miyake, *Modular Forms*, Springer, 1989, §4.7.
-/

@[expose] public section

noncomputable section

open Finset

/-! ### Joint eigenvectors modulo an invariant submodule -/

namespace Module.End

/-- **Joint eigenvectors modulo an invariant submodule.** Let `M` be a vector space over a field
`K`, `T p` (`p : P`) linear maps of `M`, `e : ι → M` vectors with `T p (e i) = lam i p • e i` for
all `i` and `p`, and `V` a submodule with `T p x ∈ V` for all `p` and all `x ∈ V`. Suppose that
for every finite set `s` of indices on which `lam` is constant and all coefficients `g`, a
combination `∑ i ∈ s, g i • e i` lying in `V` has `g i = 0` for all `i ∈ s`. Then this holds for
every finite set of indices. -/
theorem coeff_eq_zero_of_sum_smul_mem {K ι P M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : P → M →ₗ[K] M) (e : ι → M) (lam : ι → P → K)
    (hT : ∀ i p, T p (e i) = lam i p • e i)
    (V : Submodule K M) (hV : ∀ p, ∀ x ∈ V, T p x ∈ V)
    (hblock : ∀ (s : Finset ι) (g : ι → K), (∀ i ∈ s, ∀ j ∈ s, lam i = lam j) →
      ∑ i ∈ s, g i • e i ∈ V → ∀ i ∈ s, g i = 0) :
    ∀ (s : Finset ι) (g : ι → K), ∑ i ∈ s, g i • e i ∈ V → ∀ i ∈ s, g i = 0 := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hsum
    by_cases hall : ∀ i ∈ s, ∀ j ∈ s, lam i = lam j
    · exact hblock s g hall hsum
    · push Not at hall
      obtain ⟨j, hj, j', hj', hne⟩ := hall
      obtain ⟨p, hp⟩ : ∃ p, lam j p ≠ lam j' p := by
        by_contra h
        push Not at h
        exact hne (funext h)
      set s' := s.filter (fun i => lam i p ≠ lam j p) with hs'
      have hs's : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : j ∈ s' := h ▸ hj
        exact (Finset.mem_filter.mp this).2 rfl
      -- apply `T p - lam j p`
      have happ : ∑ i ∈ s', (g i * (lam i p - lam j p)) • e i ∈ V := by
        have h1 : T p (∑ i ∈ s, g i • e i) - lam j p • ∑ i ∈ s, g i • e i ∈ V :=
          V.sub_mem (hV p _ hsum) (V.smul_mem _ hsum)
        have h2 : T p (∑ i ∈ s, g i • e i) - lam j p • ∑ i ∈ s, g i • e i =
            ∑ i ∈ s, (g i * (lam i p - lam j p)) • e i := by
          simp only [map_sum, map_smul, hT, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        have h3 : ∑ i ∈ s, (g i * (lam i p - lam j p)) • e i =
            ∑ i ∈ s', (g i * (lam i p - lam j p)) • e i := by
          rw [hs', Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rfl
          · push Not at h
            rw [h, sub_self, mul_zero, zero_smul]
        rw [← h3, ← h2]
        exact h1
      have hzero' : ∀ i ∈ s', g i = 0 := by
        intro i hi
        have := ih s' hs's (fun i => g i * (lam i p - lam j p)) happ i hi
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      -- the remaining indices
      set s'' := s.filter (fun i => lam i p = lam j p) with hs''
      have hs''s : s'' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : j' ∈ s'' := h ▸ hj'
        exact hp ((Finset.mem_filter.mp this).2).symm
      have hrest : ∑ i ∈ s'', g i • e i ∈ V := by
        have hsplit : ∑ i ∈ s, g i • e i = ∑ i ∈ s'', g i • e i + ∑ i ∈ s', g i • e i := by
          rw [hs'', hs', Finset.sum_filter_add_sum_filter_not]
        have hz : ∑ i ∈ s', g i • e i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hzero' i hi, zero_smul]
        rw [hsplit, hz, add_zero] at hsum
        exact hsum
      intro i hi
      by_cases h : lam i p = lam j p
      · exact ih s'' hs''s g hrest i (Finset.mem_filter.mpr ⟨hi, h⟩)
      · exact hzero' i (Finset.mem_filter.mpr ⟨hi, h⟩)

end Module.End

/-! ### Two primes in a residue class and the separation of eigenvalue systems -/

/-- **Two primes in an invertible residue class.** For `N ≠ 0` (`[NeZero N]`) and a unit `a` of
`ZMod N`, there are two different primes `p₁ ≠ p₂` whose residues modulo `N` are `a`. This is
Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_eq_mod`, applied twice. -/
theorem Nat.exists_two_primes_natCast_eq {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ (p₁ : ZMod N) = a ∧ (p₂ : ZMod N) = a := by
  obtain ⟨p₁, -, hp₁, h₁⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha 0
  obtain ⟨p₂, hlt, hp₂, h₂⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha p₁
  exact ⟨p₁, p₂, hp₁, hp₂, Nat.ne_of_lt hlt, h₁, h₂⟩

namespace DirichletCharacter

/-- The value of a character raised to level `N` at a natural number prime to `N`. -/
private theorem changeLevel_apply_natCast_of_coprime {N u : ℕ} (hu : u ∣ N)
    (ψ : DirichletCharacter ℂ u) {p : ℕ} (hp : p.Coprime N) :
    changeLevel hu ψ (p : ZMod N) = ψ (p : ZMod u) := by
  have h := changeLevel_eq_cast_of_dvd ψ hu (ZMod.unitOfCoprime p hp)
  rw [ZMod.coe_unitOfCoprime] at h
  rw [h, ZMod.cast_natCast hu]

/-- If `ψ φ` induces `χ`, then `ψ(p) φ(p) = χ(p)` for `p` prime to the level of `χ`. -/
private theorem mul_apply_of_changeLevel_mul {N u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hu : u ∣ N) (hv : v ∣ N) {χ : DirichletCharacter ℂ N}
    (hχ : changeLevel hu ψ * changeLevel hv φ = χ) {p : ℕ} (hp : p.Coprime N) :
    ψ (p : ZMod u) * φ (p : ZMod v) = χ (p : ZMod N) := by
  rw [← hχ, MulChar.mul_apply, changeLevel_apply_natCast_of_coprime hu ψ hp,
    changeLevel_apply_natCast_of_coprime hv φ hp]

/-- **The numbers `ψ(p) + φ(p) p` determine a pair of primitive characters.** Let `N ≠ 0`
(`[NeZero N]`), and let `ψ`, `φ`, `ψ'`, `φ'` be primitive Dirichlet characters modulo `u`, `v`,
`u'`, `v'`, where `u`, `v`, `u'`, `v'` divide `N`. If `ψ(p) + φ(p) p = ψ'(p) + φ'(p) p` for every
prime `p ∤ N`, then `u = u'`, `v = v'`, and `ψ` and `φ` are `ψ'` and `φ'`, as heterogeneous
equalities. -/
theorem eq_and_heq_of_forall_prime_add_mul_eq {N : ℕ} [NeZero N] {u v u' v' : ℕ}
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (ψ' : DirichletCharacter ℂ u') (φ' : DirichletCharacter ℂ v')
    (hu : u ∣ N) (hv : v ∣ N) (hu' : u' ∣ N) (hv' : v' ∣ N)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hψ' : ψ'.IsPrimitive) (hφ' : φ'.IsPrimitive)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ψ (p : ZMod u) + φ (p : ZMod v) * p = ψ' (p : ZMod u') + φ' (p : ZMod v') * p) :
    u = u' ∧ v = v' ∧ HEq ψ ψ' ∧ HEq φ φ' := by
  -- equality of the characters raised to level `N`
  have key : ∀ a : (ZMod N)ˣ, changeLevel hu ψ a = changeLevel hu' ψ' a ∧
      changeLevel hv φ a = changeLevel hv' φ' a := by
    intro a
    obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂⟩ := Nat.exists_two_primes_natCast_eq a.isUnit
    have hc₁ : p₁.Coprime N := (ZMod.isUnit_iff_coprime p₁ N).mp (h₁ ▸ a.isUnit)
    have hc₂ : p₂.Coprime N := (ZMod.isUnit_iff_coprime p₂ N).mp (h₂ ▸ a.isUnit)
    have hn₁ : ¬ p₁ ∣ N := fun hd => hp₁.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc₁ hd)
    have hn₂ : ¬ p₂ ∣ N := fun hd => hp₂.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc₂ hd)
    have e₁ := h p₁ hp₁ hn₁
    have e₂ := h p₂ hp₂ hn₂
    rw [← changeLevel_apply_natCast_of_coprime hu ψ hc₁,
      ← changeLevel_apply_natCast_of_coprime hv φ hc₁,
      ← changeLevel_apply_natCast_of_coprime hu' ψ' hc₁,
      ← changeLevel_apply_natCast_of_coprime hv' φ' hc₁, h₁] at e₁
    rw [← changeLevel_apply_natCast_of_coprime hu ψ hc₂,
      ← changeLevel_apply_natCast_of_coprime hv φ hc₂,
      ← changeLevel_apply_natCast_of_coprime hu' ψ' hc₂,
      ← changeLevel_apply_natCast_of_coprime hv' φ' hc₂, h₂] at e₂
    have hdiff : (changeLevel hv φ a - changeLevel hv' φ' a) * ((p₁ : ℂ) - p₂) = 0 := by
      linear_combination e₁ - e₂
    have hp : (p₁ : ℂ) - p₂ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hB : changeLevel hv φ a = changeLevel hv' φ' a :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hp)
    refine ⟨?_, hB⟩
    rw [hB] at e₁
    exact add_right_cancel e₁
  have hψψ : changeLevel hu ψ = changeLevel hu' ψ' := MulChar.ext fun a => (key a).1
  have hφφ : changeLevel hv φ = changeLevel hv' φ' := MulChar.ext fun a => (key a).2
  -- the levels agree: they are the common conductor
  have huu : u = u' := by
    have h1 := conductor_changeLevel ψ hu
    have h2 := conductor_changeLevel ψ' hu'
    rw [hψψ, h2, (isPrimitive_def ψ').mp hψ', (isPrimitive_def ψ).mp hψ] at h1
    exact h1.symm
  have hvv : v = v' := by
    have h1 := conductor_changeLevel φ hv
    have h2 := conductor_changeLevel φ' hv'
    rw [hφφ, h2, (isPrimitive_def φ').mp hφ', (isPrimitive_def φ).mp hφ] at h1
    exact h1.symm
  subst huu hvv
  exact ⟨rfl, rfl, heq_of_eq (changeLevel_injective hu hψψ),
    heq_of_eq (changeLevel_injective hv hφφ)⟩

end DirichletCharacter

/-! ### A density bound for `σ(m) / m` along a residue class -/

namespace ArithmeticFunction

/-- A finite set of naturals in `[X, 2X)` whose members are pairwise congruent modulo `k`
has at most `X / k + 1` elements. -/
private lemma card_le_of_modEq (X k : ℕ) (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ m ∈ S, X ≤ m ∧ m < 2 * X) (hmod : ∀ m ∈ S, ∀ m' ∈ S, m ≡ m' [MOD k]) :
    S.card ≤ X / k + 1 := by
  have key : S.card ≤ (range (X / k + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m - X) / k) ?_ ?_
    · intro m hm
      have h1 := hS m hm
      have h2 : (m - X) / k ≤ X / k := Nat.div_le_div_right (by omega)
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro m hm m' hm' h
      have h1 := hS m hm
      have h2 := hS m' hm'
      have hq : (m - X) / k = (m' - X) / k := h
      have hr : (m - X) ≡ (m' - X) [MOD k] :=
        Nat.ModEq.add_right_cancel' X (by
          rw [Nat.sub_add_cancel h1.1, Nat.sub_add_cancel h2.1]
          exact hmod m hm m' hm')
      have e1 := Nat.div_add_mod (m - X) k
      have e2 := Nat.div_add_mod (m' - X) k
      rw [hq, show (m - X) % k = (m' - X) % k from hr] at e1
      have h3 : m - X = m' - X := e1.symm.trans e2
      have := hk
      omega
  simpa using key

/-- At least `X / N - 2` integers in `[X, 2X)` are congruent to `1` modulo `N`. -/
private lemma card_progression_ge (N X : ℕ) (hN : 0 < N) :
    X ≤ N * (((Ico X (2 * X)).filter (fun m => m % N = 1 % N)).card + 2) := by
  have hsub : (Ico (X / N + 1) ((2 * X - 1) / N)).image (fun q => N * q + 1) ⊆
      (Ico X (2 * X)).filter (fun m => m % N = 1 % N) := by
    intro m hm
    simp only [mem_image, mem_Ico] at hm
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
    simp only [mem_filter, mem_Ico]
    have a1 := Nat.lt_mul_div_succ X hN
    rw [mul_add, mul_one] at a1
    have a2 := Nat.mul_le_mul_left N hq1
    rw [mul_add, mul_one] at a2
    have a3 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hq2)
    rw [Nat.mul_succ] at a3
    have a4 := Nat.mul_div_le (2 * X - 1) N
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.mul_add_mod]
  have hinj : Function.Injective (fun q : ℕ => N * q + 1) := by
    intro a b h
    have h' : N * a = N * b := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_left hN h'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico] at hcard
  have b1 : (2 * X - 1) / N ≤
      ((Ico X (2 * X)).filter (fun m => m % N = 1 % N)).card + X / N + 1 := by omega
  have b2 := Nat.mul_le_mul_left N b1
  rw [mul_add, mul_add, mul_one] at b2
  have b3 := Nat.lt_mul_div_succ (2 * X - 1) hN
  rw [mul_add, mul_one] at b3
  have b4 := Nat.mul_div_le X N
  rw [mul_add]
  omega

/-- `∑_{e < M} 1 / e² ≤ 7 / 4` (the `e = 0` term is `0`). -/
private lemma sum_inv_sq_le (M : ℕ) : ∑ e ∈ range M, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 7 / 4 := by
  have key : ∀ n : ℕ,
      ∑ e ∈ range (n + 3), (1 : ℝ) / (e : ℝ) ^ 2 ≤ 7 / 4 - 1 / ((n : ℝ) + 2) := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_succ]
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by ring, Finset.sum_range_succ]
      have h1 : (1 : ℝ) / ((n : ℝ) + 3) ^ 2 ≤ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
      have h3 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
      rw [h2, h3]
      linarith
  calc ∑ e ∈ range M, (1 : ℝ) / (e : ℝ) ^ 2
      ≤ ∑ e ∈ range (M + 3), (1 : ℝ) / (e : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
    _ ≤ 7 / 4 - 1 / ((M : ℝ) + 2) := key M
    _ ≤ 7 / 4 := by
        have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 2) := by positivity
        linarith

/-- A crude bound for the harmonic sum: `∑_{e < M} 1 / e ≤ K + M / K` for any `K > 0`. -/
private lemma harmonic_le (M K : ℕ) (hK : 0 < K) :
    ∑ e ∈ range M, (1 : ℝ) / e ≤ K + M / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ e ∈ range M, (1 : ℝ) / e ≤ 1 / K + (if e < K then 1 else 0) := by
    intro e _
    split_ifs with h
    · have h2 : (1 : ℝ) / e ≤ 1 := by
        rcases Nat.eq_zero_or_pos e with rfl | he
        · simp
        · rw [div_le_one (by exact_mod_cast he)]
          exact_mod_cast he
      have h3 : (0 : ℝ) ≤ 1 / K := by positivity
      linarith
    · have h2 : (1 : ℝ) / e ≤ 1 / K :=
        one_div_le_one_div_of_le hK' (by exact_mod_cast not_lt.mp h)
      linarith
  have hc : ((range M).filter (fun e => e < K)).card ≤ K := by
    calc ((range M).filter (fun e => e < K)).card ≤ (range K).card :=
          Finset.card_le_card (fun e he => by
            simp only [mem_filter, mem_range] at he ⊢
            exact he.2)
      _ = K := Finset.card_range K
  have hc' : (((range M).filter (fun e => e < K)).card : ℝ) ≤ K := by exact_mod_cast hc
  calc ∑ e ∈ range M, (1 : ℝ) / e
      ≤ ∑ e ∈ range M, ((1 : ℝ) / K + (if e < K then 1 else 0)) := Finset.sum_le_sum h1
    _ = M * (1 / K) + ((range M).filter (fun e => e < K)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_boole]
    _ ≤ K + M / K := by
        rw [mul_one_div]
        linarith

/-- `σ(m) = m · ∑_{e ∣ m} 1 / e`. -/
private lemma sigma_one_eq_mul_sum (m : ℕ) :
    ((sigma 1 m : ℕ) : ℝ) = m * ∑ e ∈ m.divisors, (1 : ℝ) / e := by
  rw [sigma_one_apply, Finset.mul_sum, ← Nat.sum_div_divisors m (fun d => d), Nat.cast_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  change ((m / d : ℕ) : ℝ) = (m : ℝ) * (1 / (d : ℝ))
  rw [Nat.cast_div hdm hd0, mul_one_div]

/-- Upper bound for the sum of `σ(m) / m` over the progression. -/
private lemma sum_divisors_inv_le (N X : ℕ) (hN : 0 < N) (hX : 0 < X) :
    ∑ m ∈ (Ico X (2 * X)).filter (fun m => m % N = 1 % N), ∑ e ∈ m.divisors, (1 : ℝ) / e ≤
      7 / 4 * ((X : ℝ) / N) + ∑ e ∈ range (2 * X), (1 : ℝ) / e := by
  set A := (Ico X (2 * X)).filter (fun m => m % N = 1 % N) with hA
  have hmemA : ∀ m ∈ A, X ≤ m ∧ m < 2 * X ∧ m % N = 1 % N := by
    intro m hm
    simp only [hA, mem_filter, mem_Ico] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have h1 : ∀ m ∈ A, ∑ e ∈ m.divisors, (1 : ℝ) / e =
      ∑ e ∈ range (2 * X), if e ∣ m then (1 : ℝ) / e else 0 := by
    intro m hm
    obtain ⟨hm1, hm2, -⟩ := hmemA m hm
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    constructor
    · rintro ⟨he, -⟩
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) he) hm2, he⟩
    · rintro ⟨-, he⟩
      exact ⟨he, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : ∀ e ∈ range (2 * X), (∑ m ∈ A, if e ∣ m then (1 : ℝ) / e else 0) ≤
      (X : ℝ) / N * ((1 : ℝ) / (e : ℝ) ^ 2) + (1 : ℝ) / e := by
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have hc : (A.filter (fun m => e ∣ m)).card ≤ X / (e * N) + 1 := by
        apply card_le_of_modEq X (e * N) (Nat.mul_pos he hN)
        · intro m hm
          obtain ⟨a, b, -⟩ := hmemA m (Finset.mem_filter.mp hm).1
          exact ⟨a, b⟩
        · intro m hm m' hm'
          obtain ⟨hmA, hem⟩ := Finset.mem_filter.mp hm
          obtain ⟨hmA', hem'⟩ := Finset.mem_filter.mp hm'
          obtain ⟨-, -, hmN⟩ := hmemA m hmA
          obtain ⟨-, -, hmN'⟩ := hmemA m' hmA'
          have hg : Nat.gcd m N = Nat.gcd 1 N := Nat.ModEq.gcd_eq hmN
          have hmc : Nat.Coprime m N := hg.trans (Nat.gcd_one_left N)
          have hcop : Nat.Coprime e N := Nat.Coprime.coprime_dvd_left hem hmc
          have hNm : m ≡ m' [MOD N] := hmN.trans hmN'.symm
          have hem2 : m ≡ m' [MOD e] :=
            (Nat.modEq_zero_iff_dvd.mpr hem).trans (Nat.modEq_zero_iff_dvd.mpr hem').symm
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hem2, hNm⟩
      have h3 : ((A.filter (fun m => e ∣ m)).card : ℝ) ≤ ((X / (e * N) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      have h4 := Nat.cast_div_le (α := ℝ) (m := X) (n := e * N)
      push_cast at h4
      have hc' : ((A.filter (fun m => e ∣ m)).card : ℝ) ≤ (X : ℝ) / (e * N) + 1 := by
        linarith
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have he0 : (e : ℝ) ≠ 0 := he'.ne'
      have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
      calc ((A.filter (fun m => e ∣ m)).card : ℝ) * (1 / e)
          ≤ ((X : ℝ) / (e * N) + 1) * (1 / e) :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = (X : ℝ) / N * ((1 : ℝ) / (e : ℝ) ^ 2) + (1 : ℝ) / e := by
            field_simp
  calc ∑ e ∈ range (2 * X), ∑ m ∈ A, (if e ∣ m then (1 : ℝ) / e else 0)
      ≤ ∑ e ∈ range (2 * X), ((X : ℝ) / N * ((1 : ℝ) / (e : ℝ) ^ 2) + (1 : ℝ) / e) :=
        Finset.sum_le_sum h2
    _ = (X : ℝ) / N * ∑ e ∈ range (2 * X), (1 : ℝ) / (e : ℝ) ^ 2 +
          ∑ e ∈ range (2 * X), (1 : ℝ) / e := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 7 / 4 * ((X : ℝ) / N) + ∑ e ∈ range (2 * X), (1 : ℝ) / e := by
        have h4 := sum_inv_sq_le (2 * X)
        have h5 : (0 : ℝ) ≤ (X : ℝ) / N := by positivity
        have h6 := mul_le_mul_of_nonneg_left h4 h5
        linarith

/-- **A density bound for `σ(m) / m` along a residue class.** For `N > 0` there is `X₀` such that
for every `X ≥ X₀`, at least `X / (8 N)` of the integers `m ∈ [X, 2X)` with `m ≡ 1 (mod N)`
satisfy `8 σ(m) ≤ 15 m`, that is, `σ(m) / m ≤ 15 / 8`. -/
theorem exists_le_card_filter_sigma_le (N : ℕ) (hN : 0 < N) : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    X ≤ 8 * N * ((Finset.Ico X (2 * X)).filter
      (fun m => m % N = 1 % N ∧ 8 * sigma 1 m ≤ 15 * m)).card := by
  refine ⟨34000 * N ^ 2, fun X hX => ?_⟩
  have hN2 : 0 < 34000 * N ^ 2 := by positivity
  have hX0 : 0 < X := by omega
  have hup := sum_divisors_inv_le N X hN hX0
  have hA2 := card_progression_ge N X hN
  have hH := harmonic_le (2 * X) (256 * N) (by omega)
  set A := (Ico X (2 * X)).filter (fun m => m % N = 1 % N) with hA
  set T := (Ico X (2 * X)).filter
    (fun m => m % N = 1 % N ∧ 8 * sigma 1 m ≤ 15 * m) with hT
  have hTA : T = A.filter (fun m => 8 * sigma 1 m ≤ 15 * m) := by
    rw [hT, hA, Finset.filter_filter]
  have hlow : (15 / 8 : ℝ) * A.card - 7 / 8 * T.card ≤
      ∑ m ∈ A, ∑ e ∈ m.divisors, (1 : ℝ) / e := by
    have hpt : ∀ m ∈ A, (15 / 8 : ℝ) -
        7 / 8 * (if 8 * sigma 1 m ≤ 15 * m then 1 else 0) ≤
        ∑ e ∈ m.divisors, (1 : ℝ) / e := by
      intro m hm
      have hmX : X ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hm0 : 0 < m := by omega
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      split_ifs with h
      · have h1 : (1 : ℝ) ≤ ∑ e ∈ m.divisors, (1 : ℝ) / e := by
          have := Finset.single_le_sum (f := fun e : ℕ => (1 : ℝ) / e)
            (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i))
            (Nat.one_mem_divisors.mpr hm0.ne')
          simpa using this
        linarith
      · have h' : 15 * m < 8 * sigma 1 m := not_le.mp h
        have h'' : (15 : ℝ) * m < 8 * ((sigma 1 m : ℕ) : ℝ) := by
          exact_mod_cast h'
        rw [sigma_one_eq_mul_sum m] at h''
        have h3 : (15 : ℝ) < 8 * ∑ e ∈ m.divisors, (1 : ℝ) / e := by nlinarith
        linarith
    calc (15 / 8 : ℝ) * A.card - 7 / 8 * T.card
        = ∑ m ∈ A, ((15 / 8 : ℝ) -
            7 / 8 * (if 8 * sigma 1 m ≤ 15 * m then 1 else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.sum_boole, ← hTA]
          ring
      _ ≤ _ := Finset.sum_le_sum hpt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hXr : (34000 : ℝ) * N ^ 2 ≤ X := by exact_mod_cast hX
  have hAr : (X : ℝ) ≤ N * ((A.card : ℝ) + 2) := by exact_mod_cast hA2
  set y : ℝ := (X : ℝ) / N with hy_def
  have hy : (X : ℝ) = N * y := by
    rw [hy_def]
    field_simp
  have hy1 : y ≤ A.card + 2 := by
    have h : (N : ℝ) * y ≤ N * ((A.card : ℝ) + 2) := by rw [← hy]; exact hAr
    exact le_of_mul_le_mul_left h hNpos
  have hy2 : 34000 * (N : ℝ) ≤ y := by
    have h : (N : ℝ) * (34000 * N) ≤ N * y := by rw [← hy]; nlinarith
    exact le_of_mul_le_mul_left h hNpos
  have hH' : ∑ e ∈ range (2 * X), (1 : ℝ) / e ≤ 256 * N + y / 128 := by
    have e2 : ((2 * X : ℕ) : ℝ) / ((256 * N : ℕ) : ℝ) = y / 128 := by
      rw [hy_def]
      push_cast
      field_simp
      ring
    have e1 : ((256 * N : ℕ) : ℝ) = 256 * N := by push_cast; ring
    rw [e2, e1] at hH
    exact hH
  have ht : y ≤ 8 * T.card := by linarith
  suffices h : (X : ℝ) ≤ 8 * N * T.card by exact_mod_cast h
  rw [hy]
  nlinarith [mul_le_mul_of_nonneg_left ht hNpos.le]

end ArithmeticFunction

/-! ### Twisted divisor sums and Hecke operators -/

namespace EisensteinSeries

/-- **Twisted divisor sums.** For `k : ℕ` and Dirichlet characters `ψ` modulo `u` and `φ` modulo
`v`, `sigmaChar k ψ φ n = ∑_{d ∣ n} ψ(n / d) φ(d) d ^ k`, the divisor sum `σ_k^{ψ,φ}(n)` of
Diamond–Shurman, §4.5. It is `0` for `n = 0`, which has no divisors in Mathlib's convention, and
for the trivial characters modulo `1` it is `σ_k` (`sigmaChar_one_one`).

It is defined for every pair `(ψ, φ)`, and `∑_{n ≥ 1} σ_k^{ψ,φ}(n) qⁿ` is a formal divisor-sum
series. Only for admissible pairs, in particular with `ψ(-1) φ(-1) = (-1) ^ (k + 1)`, are the
`σ_k^{ψ,φ}(n)`, `n ≥ 1`, up to a constant factor, the coefficients of the Eisenstein series
`E_{k+1}^{ψ,φ}` of weight `k + 1` with character `ψ φ`; in weight two the trivial pair is a
separate exception, as `E₂` is not modular. -/
def sigmaChar (k : ℕ) {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, ψ ((n / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ) ^ k

/-- For all `k`, `ψ` and `φ`, `σ_k^{ψ,φ}(0) = 0`. -/
@[simp] theorem sigmaChar_zero (k : ℕ) {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) : sigmaChar k ψ φ 0 = 0 := by
  simp [sigmaChar]

/-- For a prime `p` and all `k`, `ψ` and `φ`, `σ_k^{ψ,φ}(p) = ψ(p) + φ(p) p ^ k`. -/
theorem sigmaChar_prime (k : ℕ) {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {p : ℕ} (hp : p.Prime) :
    sigmaChar k ψ φ p = ψ (p : ZMod u) + φ (p : ZMod v) * (p : ℂ) ^ k := by
  rw [sigmaChar, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp [Nat.div_self hp.pos]

/-- For the trivial characters modulo `1` and all `k` and `n`, `σ_k^{1,1}(n) = σ_k(n)`. -/
theorem sigmaChar_one_one (k n : ℕ) :
    sigmaChar k (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n =
      (ArithmeticFunction.sigma k n : ℂ) := by
  have h1 : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := fun x => by
    rw [Subsingleton.elim x 1, map_one]
  simp only [sigmaChar, h1, one_mul, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]

/-- For completely multiplicative `β` and a prime `p`, the part of `∑_{e ∣ pM} α(pM / e) β(e)`
over the divisors `e` divisible by `p` is `β(p) ∑_{e ∣ M} α(M / e) β(e)`. -/
private theorem sum_divisors_mul_filter_dvd (α β : ℕ → ℂ) (hβ : ∀ a b, β (a * b) = β a * β b)
    {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ e ∈ (p * M).divisors with p ∣ e, α (p * M / e) * β e =
      β p * ∑ e ∈ M.divisors, α (M / e) * β e := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun e => e / p) (fun e => p * e) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨hdvd, hne⟩, k, rfl⟩ := he
    rw [Nat.mul_div_cancel_left k hp.pos]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd, right_ne_zero_of_mul hne⟩
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    exact ⟨⟨Nat.mul_dvd_mul_left p he.1, mul_ne_zero hp.ne_zero he.2⟩, dvd_mul_right p e⟩
  · intro e he
    simp only [Finset.mem_filter] at he
    exact Nat.mul_div_cancel' he.2
  · intro e _
    exact Nat.mul_div_cancel_left e hp.pos
  · intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨-, k, rfl⟩ := he
    simp only [Nat.mul_div_cancel_left k hp.pos, Nat.mul_div_mul_left M k hp.pos, hβ]
    ring

/-- The prime recursion for `h(n) = ∑_{e ∣ n} α(n / e) β(e)` with `α`, `β` completely
multiplicative: `h(pn) + α(p) β(p) h(n / p) = (α(p) + β(p)) h(n)`, the second term only when
`p ∣ n`. -/
private theorem sum_divisors_mul_prime (α β : ℕ → ℂ) (hα : ∀ a b, α (a * b) = α a * α b)
    (hβ : ∀ a b, β (a * b) = β a * β b) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ e ∈ (p * n).divisors, α (p * n / e) * β e) +
        α p * β p * (if p ∣ n then ∑ e ∈ (n / p).divisors, α (n / p / e) * β e else 0) =
      (α p + β p) * ∑ e ∈ n.divisors, α (n / e) * β e := by
  have h1 := Finset.sum_filter_add_sum_filter_not (p * n).divisors (fun e => p ∣ e)
    (fun e => α (p * n / e) * β e)
  have h2 := Finset.sum_filter_add_sum_filter_not n.divisors (fun e => p ∣ e)
    (fun e => α (n / e) * β e)
  have h3 := sum_divisors_mul_filter_dvd α β hβ hp n
  have h4 : ∑ e ∈ (p * n).divisors with ¬ p ∣ e, α (p * n / e) * β e =
      α p * ∑ e ∈ n.divisors with ¬ p ∣ e, α (n / e) * β e := by
    have hset : Finset.filter (fun e => ¬ p ∣ e) (p * n).divisors =
        Finset.filter (fun e => ¬ p ∣ e) n.divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨he, hne⟩, hpe⟩
        exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hpe).symm.dvd_of_dvd_mul_left he,
          right_ne_zero_of_mul hne⟩, hpe⟩
      · rintro ⟨⟨he, hne⟩, hpe⟩
        exact ⟨⟨he.mul_left p, mul_ne_zero hp.ne_zero hne⟩, hpe⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Nat.mul_div_assoc p he.1.1, hα]
    ring
  have h5 : ∑ e ∈ n.divisors with p ∣ e, α (n / e) * β e =
      if p ∣ n then β p * ∑ e ∈ (n / p).divisors, α (n / p / e) * β e else 0 := by
    split_ifs with hpn
    · obtain ⟨k, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left k hp.pos]
      exact sum_divisors_mul_filter_dvd α β hβ hp k
    · refine Finset.sum_eq_zero fun e he => ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at he
      exact absurd (he.2.trans he.1.1) hpn
  split_ifs at h5 ⊢ <;> linear_combination -h1 + α p * h2 + h3 + h4 - α p * h5

/-- **Twisted divisor sums are formal Hecke eigensystems.** For `k : ℕ` and Dirichlet characters
`ψ` modulo `u` and `φ` modulo `v`, the sequence `σ_k^{ψ,φ}` satisfies
`FormalHecke.IsEigensystem` with coefficient of the Hecke recurrence `ψ(ℓ) φ(ℓ) ℓ ^ k`:
`σ_k^{ψ,φ}(1) = 1`, and for every prime `ℓ` and every `n`,
`σ_k^{ψ,φ}(ℓ n) + ψ(ℓ) φ(ℓ) ℓ ^ k σ_k^{ψ,φ}(n / ℓ) = σ_k^{ψ,φ}(ℓ) σ_k^{ψ,φ}(n)`,
the middle term read as `0` when `ℓ ∤ n`. Here `σ_k^{ψ,φ}(ℓ) = ψ(ℓ) + φ(ℓ) ℓ ^ k`
(`sigmaChar_prime`). The coefficient `ψ(ℓ) φ(ℓ) ℓ ^ k` is not the value of the nebentypus: for the
trivial characters it is `ℓ ^ k`, while the character value at a good prime is `1`. -/
theorem isEigensystem_sigmaChar (k : ℕ) {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) :
    FormalHecke.IsEigensystem (fun ℓ : ℕ => ψ (ℓ : ZMod u) * φ (ℓ : ZMod v) * (ℓ : ℂ) ^ k)
      (sigmaChar k ψ φ) := by
  refine ⟨by simp [sigmaChar], fun ℓ hℓ n => ?_⟩
  have key := sum_divisors_mul_prime (fun d => ψ (d : ZMod u))
    (fun e => φ (e : ZMod v) * (e : ℂ) ^ k) (fun a b => by simp only [Nat.cast_mul, map_mul])
    (fun a b => by simp only [Nat.cast_mul, map_mul, mul_pow]; ring) hℓ n
  have hsum : ∀ m : ℕ, sigmaChar k ψ φ m =
      ∑ e ∈ m.divisors, ψ ((m / e : ℕ) : ZMod u) * (φ (e : ZMod v) * (e : ℂ) ^ k) :=
    fun m => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [sigmaChar_prime k ψ φ hℓ, hsum, hsum, hsum]
  split_ifs at key ⊢ <;> linear_combination key

/-! ### The Hecke operators on power series -/

open PowerSeries

/-- `U_p` commutes with `V_t` when `p` and `t` are coprime and `t ≠ 0`. -/
private theorem heckeU_heckeV_comm {p t : ℕ} (ht : t ≠ 0) (hpt : p.Coprime t)
    (f : PowerSeries ℂ) : heckeU p (heckeV t f) = heckeV t (heckeU p f) := by
  ext n
  simp only [coeff_heckeU, coeff_heckeV]
  by_cases htn : t ∣ n
  · obtain ⟨m, rfl⟩ := htn
    have h1 : t ∣ p * (t * m) := (dvd_mul_right t m).mul_left p
    have h2 : p * (t * m) / t = p * (t * m / t) := by
      rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero ht), Nat.mul_left_comm,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht)]
    simp only [h1, dvd_mul_right, ↓reduceIte, h2]
  · have h1 : ¬ t ∣ p * n := fun h => htn ((Nat.Coprime.dvd_mul_left hpt.symm).mp h)
    simp only [h1, htn, ↓reduceIte]

/-- The coefficients of `V_p (V_t f)`. -/
private theorem coeff_heckeV_heckeV (p t : ℕ) (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (heckeV p (heckeV t f)) = if p * t ∣ n then coeff (n / (p * t)) f else 0 := by
  simp only [coeff_heckeV]
  by_cases hpn : p ∣ n
  · simp only [hpn, ↓reduceIte, Nat.div_div_eq_div_mul]
    by_cases h : p * t ∣ n
    · simp only [(Nat.dvd_div_iff_mul_dvd hpn).mpr h, h, ↓reduceIte]
    · have h' : ¬ t ∣ n / p := fun h' => h ((Nat.dvd_div_iff_mul_dvd hpn).mp h')
      simp only [h', h, ↓reduceIte]
  · have h' : ¬ p * t ∣ n := fun h => hpn (dvd_trans (dvd_mul_right p t) h)
    simp only [hpn, h', ↓reduceIte]

/-- `V_p` and `V_t` commute. -/
private theorem heckeV_heckeV_comm (p t : ℕ) (f : PowerSeries ℂ) :
    heckeV p (heckeV t f) = heckeV t (heckeV p f) := by
  ext n
  rw [coeff_heckeV_heckeV, coeff_heckeV_heckeV, mul_comm p t]

/-- For `t ≠ 0`, Mathlib's substitution `X ↦ X ^ t` is `V_t`. -/
private theorem expand_eq_heckeV {t : ℕ} (ht : t ≠ 0) (f : PowerSeries ℂ) :
    expand t ht f = heckeV t f := by
  ext n
  rw [coeff_expand, coeff_heckeV]

/-- The weight-two Hecke operator `U_p + c p V_p` on power series. -/
private def heckeOp (c : ℂ) (p : ℕ) : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ :=
  heckeU p + (c * p) • heckeV p

private theorem heckeOp_apply (c : ℂ) (p : ℕ) (f : PowerSeries ℂ) :
    heckeOp c p f = heckeU p f + (c * p) • heckeV p f :=
  rfl

/-- `U_p + c p V_p` commutes with `V_t` when `p` and `t` are coprime and `t ≠ 0`. -/
private theorem heckeOp_heckeV (c : ℂ) {p t : ℕ} (ht : t ≠ 0) (hpt : p.Coprime t)
    (f : PowerSeries ℂ) : heckeOp c p (heckeV t f) = heckeV t (heckeOp c p f) := by
  rw [heckeOp_apply, heckeOp_apply, heckeU_heckeV_comm ht hpt, heckeV_heckeV_comm, map_add,
    map_smul]

/-- `∑ σ₁^{ψ,φ}(n) qⁿ` is an eigenvector of `U_p + ψ(p) φ(p) p V_p` with eigenvalue
`ψ(p) + φ(p) p`, for every prime `p`. -/
private theorem heckeOp_mk_sigmaChar {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {p : ℕ} (hp : p.Prime) :
    heckeOp (ψ (p : ZMod u) * φ (p : ZMod v)) p (mk (sigmaChar 1 ψ φ)) =
      (ψ (p : ZMod u) + φ (p : ZMod v) * p) • mk (sigmaChar 1 ψ φ) := by
  ext n
  have h := (isEigensystem_sigmaChar 1 ψ φ).2 p hp n
  beta_reduce at h
  rw [sigmaChar_prime 1 ψ φ hp, pow_one] at h
  rw [heckeOp_apply, map_add, coeff_smul, coeff_smul, coeff_heckeU, coeff_heckeV, smul_eq_mul,
    smul_eq_mul]
  simp only [coeff_mk]
  split_ifs at h ⊢ <;> linear_combination h

/-! ### Power series of mean square `O(M²)` -/

/-- The partial sums `∑_{n < M} ‖a_n‖ ^ 2` of the squared coefficients of a power series. -/
private def msSum (f : PowerSeries ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ range M, ‖coeff n f‖ ^ 2

private theorem msSum_nonneg (f : PowerSeries ℂ) (M : ℕ) : 0 ≤ msSum f M :=
  sum_nonneg fun _ _ => by positivity

/-- `‖x + y‖ ^ 2 ≤ 2 ‖x‖ ^ 2 + 2 ‖y‖ ^ 2`. -/
private theorem norm_add_sq_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hxy := norm_nonneg (x + y)
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ hxy h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem isBigO_msSum_add {f g : PowerSeries ℂ}
    (hf : msSum f =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2)
    (hg : msSum g =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2) :
    msSum (f + g) =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.trans ?_ ((hf.const_mul_left 2).add (hg.const_mul_left 2))
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun M => ?_)
  have h1 := msSum_nonneg f M
  have h2 := msSum_nonneg g M
  rw [one_mul, Real.norm_of_nonneg (msSum_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  simp only [msSum, mul_sum, ← sum_add_distrib, map_add]
  exact sum_le_sum fun n _ => norm_add_sq_le_two _ _

private theorem msSum_smul (c : ℂ) (f : PowerSeries ℂ) :
    msSum (c • f) = fun M => ‖c‖ ^ 2 * msSum f M := by
  funext M
  simp only [msSum, mul_sum, coeff_smul, smul_eq_mul, norm_mul, mul_pow]

/-- The power series whose coefficients have mean square `O(M ^ 2)`, the bound of
`CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO` in weight two. -/
private def meanSquareTwo : Submodule ℂ (PowerSeries ℂ) where
  carrier := {f | msSum f =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2}
  zero_mem' := by
    change msSum 0 =O[Filter.atTop] _
    have h0 : msSum (0 : PowerSeries ℂ) = fun _ => 0 := by
      funext M
      simp [msSum]
    rw [h0]
    exact Asymptotics.isBigO_zero _ _
  add_mem' hf hg := isBigO_msSum_add hf hg
  smul_mem' c f hf := by
    change msSum (c • f) =O[Filter.atTop] _
    rw [msSum_smul]
    exact Asymptotics.IsBigO.const_mul_left hf _

/-- `meanSquareTwo` is stable under `U_p` for `p ≠ 0`. -/
private theorem heckeU_mem {p : ℕ} (hp : p ≠ 0) {f : PowerSeries ℂ} (hf : f ∈ meanSquareTwo) :
    heckeU p f ∈ meanSquareTwo := by
  have hf' : msSum f =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2 := hf
  have hp' : 0 < p := Nat.pos_of_ne_zero hp
  have hle : ∀ M : ℕ, msSum (heckeU p f) M ≤ msSum f (p * M) := by
    intro M
    have hinj : Set.InjOn (fun n => p * n) (range M : Set ℕ) := fun x _ y _ hxy =>
      Nat.eq_of_mul_eq_mul_left hp' hxy
    have hsub : (range M).image (fun n => p * n) ⊆ range (p * M) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hn) hp')
    calc msSum (heckeU p f) M = ∑ x ∈ (range M).image (fun n => p * n), ‖coeff x f‖ ^ 2 := by
          rw [sum_image (f := fun x => ‖coeff x f‖ ^ 2) hinj]
          simp only [msSum, coeff_heckeU]
      _ ≤ msSum f (p * M) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have htend : Filter.Tendsto (fun M : ℕ => p * M) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left M hp') Filter.tendsto_id
  have h1 : (fun M : ℕ => msSum f (p * M)) =O[Filter.atTop]
      fun M : ℕ => ((p * M : ℕ) : ℝ) ^ 2 :=
    hf'.comp_tendsto htend
  have h2 : (fun M : ℕ => ((p * M : ℕ) : ℝ) ^ 2) =O[Filter.atTop]
      fun M : ℕ => (M : ℝ) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun M => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by push_cast; ring)
  change msSum (heckeU p f) =O[Filter.atTop] _
  refine Asymptotics.IsBigO.trans ?_ (h1.trans h2)
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun M => ?_)
  rw [one_mul, Real.norm_of_nonneg (msSum_nonneg _ _), Real.norm_of_nonneg (msSum_nonneg _ _)]
  exact hle M

/-- `meanSquareTwo` is stable under `V_p`. -/
private theorem heckeV_mem (p : ℕ) {f : PowerSeries ℂ} (hf : f ∈ meanSquareTwo) :
    heckeV p f ∈ meanSquareTwo := by
  have hf' : msSum f =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2 := hf
  have hle : ∀ M : ℕ, msSum (heckeV p f) M ≤ msSum f M := by
    intro M
    have h1 : msSum (heckeV p f) M =
        ∑ n ∈ (range M).filter (fun n => p ∣ n), ‖coeff (n / p) f‖ ^ 2 := by
      rw [msSum, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases h : p ∣ n <;> simp [coeff_heckeV, h]
    have hinj : Set.InjOn (fun n => n / p) ((range M).filter (fun n => p ∣ n) : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simp only at hxy
      rw [← Nat.div_mul_cancel hx', ← Nat.div_mul_cancel hy', hxy]
    have hsub : ((range M).filter (fun n => p ∣ n)).image (fun n => n / p) ⊆ range M := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr
        (lt_of_le_of_lt (Nat.div_le_self n p) (mem_range.mp (mem_filter.mp hn).1))
    rw [h1, ← sum_image (f := fun x => ‖coeff x f‖ ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  change msSum (heckeV p f) =O[Filter.atTop] _
  refine Asymptotics.IsBigO.trans ?_ hf'
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun M => ?_)
  rw [one_mul, Real.norm_of_nonneg (msSum_nonneg _ _), Real.norm_of_nonneg (msSum_nonneg _ _)]
  exact hle M

/-- `meanSquareTwo` is stable under `U_p + c p V_p` for `p ≠ 0`. -/
private theorem heckeOp_mem (c : ℂ) {p : ℕ} (hp : p ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ meanSquareTwo) : heckeOp c p f ∈ meanSquareTwo := by
  rw [heckeOp_apply]
  exact meanSquareTwo.add_mem (heckeU_mem hp hf) (meanSquareTwo.smul_mem _ (heckeV_mem p hf))

/-! ### One system of eigenvalues -/

/-- `m ≡ 1 (mod N)` implies that `m` is prime to `N`. -/
private theorem coprime_of_mod_eq_one_mod {N m : ℕ} (h : m % N = 1 % N) : m.Coprime N := by
  have h' : Nat.ModEq N m 1 := h
  rw [Nat.Coprime, h'.gcd_eq, Nat.gcd_one_left]

/-- `m ≡ 1 (mod N)` and `v ∣ N` give `(m : ZMod v) = 1`. -/
private theorem natCast_eq_one_of_mod {N v m : ℕ} (hv : v ∣ N) (h : m % N = 1 % N) :
    (m : ZMod v) = 1 := by
  have h' : Nat.ModEq v m 1 := Nat.ModEq.of_dvd hv h
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact h'

/-- The lower bound `‖σ₁^{ψ,φ}(m)‖ ≥ 2 m - σ(m)` for `m > 0` with `m ≡ 1 (mod N)` and `v ∣ N`. -/
private theorem sub_sigma_le_norm_sigmaChar {N u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hv : v ∣ N) {m : ℕ} (hm : 0 < m) (hmN : m % N = 1 % N) :
    2 * (m : ℝ) - (ArithmeticFunction.sigma 1 m : ℝ) ≤ ‖sigmaChar 1 ψ φ m‖ := by
  have hmem : m ∈ m.divisors := Nat.mem_divisors_self m hm.ne'
  have hsplit : sigmaChar 1 ψ φ m = ψ ((m / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ) ^ 1 +
      ∑ d ∈ m.divisors.erase m, ψ ((m / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ) ^ 1 := by
    rw [sigmaChar, ← add_sum_erase _ _ hmem]
  have hlead : ψ ((m / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ) ^ 1 = m := by
    rw [Nat.div_self hm, Nat.cast_one, map_one, natCast_eq_one_of_mod hv hmN, map_one, one_mul,
      one_mul, pow_one]
  have hrest : ‖∑ d ∈ m.divisors.erase m,
      ψ ((m / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ) ^ 1‖ ≤
      ∑ d ∈ m.divisors.erase m, (d : ℝ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    rw [norm_mul, norm_mul, pow_one, Complex.norm_natCast]
    have h1 := DirichletCharacter.norm_le_one ψ ((m / d : ℕ) : ZMod u)
    have h2 := DirichletCharacter.norm_le_one φ (d : ZMod v)
    calc ‖ψ ((m / d : ℕ) : ZMod u)‖ * ‖φ (d : ZMod v)‖ * (d : ℝ) ≤ 1 * 1 * (d : ℝ) := by
          gcongr
      _ = d := by ring
  have hsigma : (ArithmeticFunction.sigma 1 m : ℝ) =
      m + ∑ d ∈ m.divisors.erase m, (d : ℝ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← add_sum_erase _ _ hmem]
    push_cast
    ring
  rw [hsplit, hlead]
  have htri := norm_sub_norm_le (m : ℂ) (-(∑ d ∈ m.divisors.erase m,
    ψ ((m / d : ℕ) : ZMod u) * φ (d : ZMod v) * (d : ℂ) ^ 1))
  rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast] at htri
  linarith

/-- The coefficient of `q ^ (s₀ m)` in `∑_{t ∈ T} c_t V_t f`, for `m` prime to `N`, a finite set
`T` of divisors of `N ≠ 0` and `s₀ ∈ T` the least `t ∈ T` with `c_t ≠ 0`, is `c_{s₀} a_m`. -/
private theorem coeff_sum_heckeV_mul {N : ℕ} (hN : N ≠ 0) (f : PowerSeries ℂ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ∣ N) (c : ℕ → ℂ) {s₀ : ℕ} (hs₀ : s₀ ∈ T)
    (hmin : ∀ t ∈ T, c t ≠ 0 → s₀ ≤ t) {m : ℕ} (hm : m.Coprime N) :
    coeff (s₀ * m) (∑ t ∈ T, c t • heckeV t f) = c s₀ * coeff m f := by
  classical
  have hs₀pos : 0 < s₀ :=
    Nat.pos_of_ne_zero fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hT s₀ hs₀))
  rw [map_sum, ← add_sum_erase _ _ hs₀]
  have hmain : coeff (s₀ * m) (c s₀ • heckeV s₀ f) = c s₀ * coeff m f := by
    simp [coeff_heckeV, Nat.mul_div_cancel_left _ hs₀pos]
  rw [hmain, add_eq_left]
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨hts, htT⟩ := mem_erase.mp ht
  by_cases hc : c t = 0
  · simp [hc]
  · have hle := hmin t htT hc
    have hndvd : ¬ t ∣ s₀ * m := by
      intro hd
      have hcop : t.Coprime m := Nat.Coprime.coprime_dvd_left (hT t htT) hm.symm
      have hts' : t ∣ s₀ := hcop.dvd_of_dvd_mul_right hd
      exact hts (le_antisymm (Nat.le_of_dvd hs₀pos hts') hle)
    simp [coeff_heckeV, hndvd]

/-- **One system of eigenvalues grows too fast.** Let `N ≠ 0`, `ψ` a Dirichlet character modulo
`u`, `φ` one modulo `v ∣ N`, `T` a finite set of divisors of `N` and `c : ℕ → ℂ`. If
`∑_{t ∈ T} c_t V_t (∑ σ₁^{ψ,φ}(n) qⁿ)` has mean square `O(M²)`, then `c_t = 0` for all `t ∈ T`. -/
private theorem coeff_eq_zero_of_mem_meanSquareTwo {N u v : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hv : v ∣ N) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ∣ N) (c : ℕ → ℂ)
    (h : ∑ t ∈ T, c t • heckeV t (mk (sigmaChar 1 ψ φ)) ∈ meanSquareTwo) :
    ∀ t ∈ T, c t = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hN0 : N ≠ 0 := NeZero.ne N
  set T' := T.filter (fun t => c t ≠ 0) with hT'
  have hT'ne : T'.Nonempty := by
    obtain ⟨t, ht, hct⟩ := hne
    exact ⟨t, mem_filter.mpr ⟨ht, hct⟩⟩
  set s₀ := T'.min' hT'ne with hs₀def
  have hs₀T' : s₀ ∈ T' := min'_mem T' hT'ne
  have hs₀T : s₀ ∈ T := (mem_filter.mp hs₀T').1
  have hcs₀ : c s₀ ≠ 0 := (mem_filter.mp hs₀T').2
  have hmin : ∀ t ∈ T, c t ≠ 0 → s₀ ≤ t := fun t ht hct =>
    min'_le T' t (mem_filter.mpr ⟨ht, hct⟩)
  have hs₀pos : 0 < s₀ :=
    Nat.pos_of_ne_zero fun h0 => hN0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hT s₀ hs₀T))
  set F := ∑ t ∈ T, c t • heckeV t (mk (sigmaChar 1 ψ φ)) with hF
  have hF' : msSum F =O[Filter.atTop] fun M : ℕ => (M : ℝ) ^ 2 := h
  obtain ⟨C, hC⟩ := hF'.bound
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨X₀, hX₀⟩ :=
    ArithmeticFunction.exists_le_card_filter_sigma_le N (Nat.pos_of_ne_zero hN0)
  set κ : ℝ := ‖c s₀‖ ^ 2 with hκ
  have hκpos : 0 < κ := by positivity
  set B : ℝ := 2048 * N * C * (s₀ : ℝ) ^ 2 / κ with hB
  set X : ℕ := max (max X₀ M₀) (max 1 (⌈B⌉₊ + 1)) with hXdef
  have hX₀X : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₀X : M₀ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXB : B < (X : ℝ) := by
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by
      have : ⌈B⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
      exact_mod_cast this
    linarith
  set A := (Ico X (2 * X)).filter
    (fun m => m % N = 1 % N ∧ 8 * ArithmeticFunction.sigma 1 m ≤ 15 * m) with hA
  have hcard : (X : ℝ) ≤ 8 * N * A.card := by exact_mod_cast hX₀ X hX₀X
  -- each `m ∈ A` contributes at least `κ (X / 8) ^ 2`
  have hterm : ∀ m ∈ A, κ * ((X : ℝ) / 8) ^ 2 ≤ ‖coeff (s₀ * m) F‖ ^ 2 := by
    intro m hm
    obtain ⟨hmI, hmN, hms⟩ := mem_filter.mp hm
    obtain ⟨hXm, hm2X⟩ := mem_Ico.mp hmI
    have hmpos : 0 < m := lt_of_lt_of_le (by omega) hXm
    rw [hF, coeff_sum_heckeV_mul hN0 _ T hT c hs₀T hmin (coprime_of_mod_eq_one_mod hmN),
      coeff_mk, norm_mul, mul_pow]
    have hlow := sub_sigma_le_norm_sigmaChar ψ φ hv hmpos hmN
    have hs8 : (8 : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) ≤ 15 * (m : ℝ) := by
      exact_mod_cast hms
    have hXm' : (X : ℝ) ≤ (m : ℝ) := by exact_mod_cast hXm
    have hfm : (X : ℝ) / 8 ≤ ‖sigmaChar 1 ψ φ m‖ := by linarith
    have hX8 : (0 : ℝ) ≤ (X : ℝ) / 8 := by positivity
    have := pow_le_pow_left₀ hX8 hfm 2
    exact mul_le_mul_of_nonneg_left this hκpos.le
  -- the image of `A` under `m ↦ s₀ m` lies in `[0, 2 s₀ X)`
  have hinj : Set.InjOn (fun m => s₀ * m) (A : Set ℕ) := fun x _ y _ hxy =>
    Nat.eq_of_mul_eq_mul_left hs₀pos hxy
  have hsub : A.image (fun m => s₀ * m) ⊆ range (2 * s₀ * X) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hmI, -⟩ := mem_filter.mp hm
    obtain ⟨-, hm2X⟩ := mem_Ico.mp hmI
    refine mem_range.mpr ?_
    calc s₀ * m < s₀ * (2 * X) := Nat.mul_lt_mul_of_pos_left hm2X hs₀pos
      _ = 2 * s₀ * X := by ring
  have hlower : (A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) ≤ msSum F (2 * s₀ * X) := by
    calc (A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) = ∑ m ∈ A, κ * ((X : ℝ) / 8) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ A, ‖coeff (s₀ * m) F‖ ^ 2 := sum_le_sum hterm
      _ = ∑ n ∈ A.image (fun m => s₀ * m), ‖coeff n F‖ ^ 2 :=
          (sum_image (f := fun n => ‖coeff n F‖ ^ 2) hinj).symm
      _ ≤ msSum F (2 * s₀ * X) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hupper : msSum F (2 * s₀ * X) ≤ C * ((2 * s₀ * X : ℕ) : ℝ) ^ 2 := by
    have hle : M₀ ≤ 2 * s₀ * X :=
      le_trans hM₀X (Nat.le_mul_of_pos_left X (Nat.mul_pos two_pos hs₀pos))
    have h1 := hM₀ (2 * s₀ * X) hle
    rwa [Real.norm_of_nonneg (msSum_nonneg _ _), Real.norm_of_nonneg (by positivity)] at h1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  -- combine: `κ X³ / (512 N) ≤ 4 C s₀² X²`
  have hcomb : κ * (X : ℝ) ^ 3 ≤ 2048 * N * C * (s₀ : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
    have h1 : (X : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) ≤ 8 * N * A.card * (κ * ((X : ℝ) / 8) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : (8 * N * A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) ≤
        8 * N * (C * ((2 * s₀ * X : ℕ) : ℝ) ^ 2) := by
      have := le_trans hlower hupper
      calc (8 * N * A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2) =
            8 * N * ((A.card : ℝ) * (κ * ((X : ℝ) / 8) ^ 2)) := by ring
        _ ≤ 8 * N * (C * ((2 * s₀ * X : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    push_cast at h2
    nlinarith
  have hfinal : κ * (X : ℝ) ≤ 2048 * N * C * (s₀ : ℝ) ^ 2 := by
    have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
    have : κ * (X : ℝ) * (X : ℝ) ^ 2 ≤ 2048 * N * C * (s₀ : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right this hX2
  have hBX : B * κ = 2048 * N * C * (s₀ : ℝ) ^ 2 := by
    rw [hB]
    field_simp
  have : (X : ℝ) * κ ≤ B * κ := by rw [hBX]; linarith
  have := le_of_mul_le_mul_right this hκpos
  linarith

/-! ### The triples `(ψ, φ, t)` and the main results -/

/-- **The triples `(ψ, φ, t)` for a character `χ` modulo `N`.** A primitive Dirichlet character `ψ`
modulo `u`, a primitive Dirichlet character `φ` modulo `v` and a natural number `t ≠ 0`, with
`u ∣ N`, `v ∣ N` and `t u v ∣ N`, such that `ψ φ` induces `χ`: the product of the characters modulo
`N` induced by `ψ` and `φ` is `χ`. These are the triples of Diamond–Shurman, §4.5–4.6, that index
the Eisenstein series `E₂^{ψ,φ,t}` with character `χ`, except that no parity condition is imposed
and the pair `u = v = 1` of trivial characters is allowed. For odd `χ` the series of the triples
are formal divisor-sum series only, as every modular form of weight two with an odd character is
zero (see the module docstring). -/
structure CharacterTriple (N : ℕ) (χ : DirichletCharacter ℂ N) where
  /-- The level of `ψ`. -/
  u : ℕ
  /-- The level of `φ`. -/
  v : ℕ
  /-- The first character, a Dirichlet character modulo `u`. -/
  ψ : DirichletCharacter ℂ u
  /-- The second character, a Dirichlet character modulo `v`. -/
  φ : DirichletCharacter ℂ v
  /-- The dilation parameter. -/
  t : ℕ
  /-- `ψ` is primitive. -/
  isPrimitive_ψ : ψ.IsPrimitive
  /-- `φ` is primitive. -/
  isPrimitive_φ : φ.IsPrimitive
  /-- `u` divides `N`. -/
  u_dvd : u ∣ N
  /-- `v` divides `N`. -/
  v_dvd : v ∣ N
  /-- `t` is not zero. -/
  t_ne_zero : t ≠ 0
  /-- `t u v` divides `N`. -/
  mul_mul_dvd : t * u * v ∣ N
  /-- `ψ φ` induces `χ`. -/
  changeLevel_mul_changeLevel :
    DirichletCharacter.changeLevel u_dvd ψ * DirichletCharacter.changeLevel v_dvd φ = χ

namespace CharacterTriple

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

private theorem t_dvd (T : CharacterTriple N χ) : T.t ∣ N :=
  dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) T.mul_mul_dvd

private theorem ext_of_heq {i j : CharacterTriple N χ} (hu : i.u = j.u) (hv : i.v = j.v)
    (ht : i.t = j.t) (hψ : HEq i.ψ j.ψ) (hφ : HEq i.φ j.φ) : i = j := by
  rcases i with ⟨u, v, ψ, φ, t, _, _, _, _, _, _, _⟩
  rcases j with ⟨u', v', ψ', φ', t', _, _, _, _, _, _, _⟩
  dsimp only at hu hv ht hψ hφ
  subst hu hv ht
  cases hψ
  cases hφ
  rfl

end CharacterTriple

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

private theorem sigmaChar_congr {u v u' v' : ℕ} {ψ : DirichletCharacter ℂ u}
    {ψ' : DirichletCharacter ℂ u'} {φ : DirichletCharacter ℂ v} {φ' : DirichletCharacter ℂ v'}
    (hu : u = u') (hv : v = v') (hψ : HEq ψ ψ') (hφ : HEq φ φ') :
    sigmaChar 1 ψ φ = sigmaChar 1 ψ' φ' := by
  subst hu hv
  cases hψ
  cases hφ
  rfl

/-- The power series of a triple, with the dilation written as `V_t`. -/
private def seriesV (T : CharacterTriple N χ) : PowerSeries ℂ :=
  heckeV T.t (mk (sigmaChar 1 T.ψ T.φ))

/-- The Hecke eigenvalues `ψ(p) + φ(p) p` of a triple. -/
private def eig (T : CharacterTriple N χ) (p : ℕ) : ℂ :=
  T.ψ (p : ZMod T.u) + T.φ (p : ZMod T.v) * p

private theorem heckeOp_seriesV (T : CharacterTriple N χ) {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) : heckeOp (χ (p : ZMod N)) p (seriesV T) = eig T p • seriesV T := by
  have hpt : p.Coprime T.t := Nat.Coprime.coprime_dvd_right T.t_dvd hpN
  rw [seriesV, ← DirichletCharacter.mul_apply_of_changeLevel_mul T.ψ T.φ T.u_dvd T.v_dvd
    T.changeLevel_mul_changeLevel hpN, heckeOp_heckeV _ T.t_ne_zero hpt,
    heckeOp_mk_sigmaChar _ _ hp, map_smul, eig]

private theorem filter_eq_singleton_of_injOn {ι : Type*} {s : Finset ι}
    {τ : ι → ℕ} (hτ : Set.InjOn τ s) {k : ι} (hk : k ∈ s) :
    s.filter (fun k' => τ k' = τ k) = {k} := by
  ext k'
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hk', h⟩
    exact hτ hk' hk h
  · rintro rfl
    exact ⟨hk, rfl⟩

private theorem sum_reindex {ι : Type*} (s : Finset ι) (τ : ι → ℕ)
    (hτ : Set.InjOn τ s) (D : ℕ → PowerSeries ℂ) (e : ι → PowerSeries ℂ)
    (he : ∀ k ∈ s, e k = D (τ k)) (g : ι → ℂ) :
    ∑ k ∈ s, g k • e k = ∑ t ∈ s.image τ, (∑ k ∈ s.filter (fun k' => τ k' = t), g k) • D t := by
  rw [sum_image hτ]
  refine sum_congr rfl fun k hk => ?_
  rw [filter_eq_singleton_of_injOn hτ hk, sum_singleton, he k hk]

private theorem sum_filter_eq_of_injOn {ι : Type*} {s : Finset ι} {τ : ι → ℕ}
    (hτ : Set.InjOn τ s) (g : ι → ℂ) {k : ι} (hk : k ∈ s) :
    ∑ k' ∈ s.filter (fun k' => τ k' = τ k), g k' = g k := by
  rw [filter_eq_singleton_of_injOn hτ hk, sum_singleton]

/-- **One system of eigenvalues**: a combination in `meanSquareTwo` of the series of triples with
the same eigenvalues at the primes `p ∤ N` is the trivial combination. -/
private theorem block [NeZero N] (s : Finset (CharacterTriple N χ))
    (g : CharacterTriple N χ → ℂ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, (fun p : {p : ℕ // p.Prime ∧ p.Coprime N} => eig i p.1) =
      (fun p => eig j p.1))
    (h : ∑ k ∈ s, g k • seriesV k ∈ meanSquareTwo) : ∀ k ∈ s, g k = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hprime : ∀ i ∈ s, ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      i.ψ (p : ZMod i.u) + i.φ (p : ZMod i.v) * p =
        i₀.ψ (p : ZMod i₀.u) + i₀.φ (p : ZMod i₀.v) * p :=
    fun i hi p hp hpN =>
      congrFun (hs i hi i₀ hi₀) ⟨p, hp, (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN⟩
  have hsame : ∀ i ∈ s, i.u = i₀.u ∧ i.v = i₀.v ∧ HEq i.ψ i₀.ψ ∧ HEq i.φ i₀.φ :=
    fun i hi => DirichletCharacter.eq_and_heq_of_forall_prime_add_mul_eq i.ψ i.φ i₀.ψ i₀.φ
      i.u_dvd i.v_dvd i₀.u_dvd i₀.v_dvd i.isPrimitive_ψ i.isPrimitive_φ i₀.isPrimitive_ψ
      i₀.isPrimitive_φ (hprime i hi)
  have he : ∀ k ∈ s, seriesV k = heckeV k.t (mk (sigmaChar 1 i₀.ψ i₀.φ)) := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hsame k hk
    rw [seriesV, sigmaChar_congr h1 h2 h3 h4]
  have hinj : Set.InjOn CharacterTriple.t (s : Set (CharacterTriple N χ)) := by
    intro k hk k' hk' hkk
    obtain ⟨h1, h2, h3, h4⟩ := hsame k hk
    obtain ⟨h1', h2', h3', h4'⟩ := hsame k' hk'
    exact CharacterTriple.ext_of_heq (h1.trans h1'.symm) (h2.trans h2'.symm) hkk
      (h3.trans h3'.symm) (h4.trans h4'.symm)
  have hre := sum_reindex s CharacterTriple.t hinj
    (fun t => heckeV t (mk (sigmaChar 1 i₀.ψ i₀.φ))) seriesV he g
  rw [hre] at h
  have hzero := coeff_eq_zero_of_mem_meanSquareTwo i₀.ψ i₀.φ i₀.v_dvd (s.image CharacterTriple.t)
    (fun t ht => by
      obtain ⟨k, -, rfl⟩ := mem_image.mp ht
      exact k.t_dvd) _ h
  intro k hk
  rw [← sum_filter_eq_of_injOn hinj g hk]
  exact hzero _ (mem_image_of_mem _ hk)

/-- A combination in `meanSquareTwo` of the series of the triples is the trivial combination. -/
private theorem eq_zero_of_sum_mem_meanSquareTwo [NeZero N] (s : Finset (CharacterTriple N χ))
    (g : CharacterTriple N χ → ℂ) (h : ∑ k ∈ s, g k • seriesV k ∈ meanSquareTwo) :
    ∀ k ∈ s, g k = 0 :=
  Module.End.coeff_eq_zero_of_sum_smul_mem
    (fun p : {p : ℕ // p.Prime ∧ p.Coprime N} => heckeOp (χ (p.1 : ZMod N)) p.1) seriesV
    (fun k p => eig k p.1) (fun k p => heckeOp_seriesV k p.2.1 p.2.2) meanSquareTwo
    (fun p _ hx => heckeOp_mem _ p.2.1.ne_zero hx) (fun s g hs h => block s g hs h) s g h

private theorem expand_sigmaChar_eq_seriesV (T : CharacterTriple N χ) :
    expand T.t T.t_ne_zero (mk (sigmaChar 1 T.ψ T.φ)) = seriesV T :=
  expand_eq_heckeV T.t_ne_zero _

/-- **Linear independence of the weight-two Eisenstein coefficient series.** Let `N ≠ 0`
(`[NeZero N]`) and `χ` a Dirichlet character modulo `N`. The power series
`∑_n σ₁^{ψ,φ}(n) q^{t n}` (`PowerSeries.expand t` of `∑_n σ₁^{ψ,φ}(n) qⁿ`), indexed by the triples
`(ψ, φ, t)` of `CharacterTriple N χ`, are linearly independent over `ℂ`. -/
theorem linearIndependent_expand_sigmaChar (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) :
    LinearIndependent ℂ (fun T : CharacterTriple N χ =>
      PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ))) := by
  have hfam : (fun T : CharacterTriple N χ =>
      PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ))) = seriesV :=
    funext expand_sigmaChar_eq_seriesV
  rw [hfam, linearIndependent_iff']
  intro s g hsum i hi
  exact eq_zero_of_sum_mem_meanSquareTwo s g (hsum ▸ meanSquareTwo.zero_mem) i hi

/-- **Cusp forms and the Eisenstein coefficient series.** Let `N ≠ 0` (`[NeZero N]`) and `χ` a
Dirichlet character modulo `N`. A cusp form `g` of weight two on `Γ₁(N)` whose `q`-expansion lies
in the `ℂ`-span of the power series `∑_n σ₁^{ψ,φ}(n) q^{t n}`, over the triples `(ψ, φ, t)` of
`CharacterTriple N χ`, is zero. -/
theorem eq_zero_of_qExpansion_mem_span (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (g : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (h : UpperHalfPlane.qExpansion 1 g ∈ Submodule.span ℂ (Set.range fun T : CharacterTriple N χ =>
      PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ)))) :
    g = 0 := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  have hc' : ∑ k ∈ c.support, c k • seriesV k = UpperHalfPlane.qExpansion 1 g := by
    rw [← hc, Finsupp.sum]
    refine sum_congr rfl fun k _ => ?_
    rw [expand_sigmaChar_eq_seriesV]
  have hmem : ∑ k ∈ c.support, c k • seriesV k ∈ meanSquareTwo := by
    rw [hc']
    have hO := CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO (k := 2) g
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hO
    exact hO
  have hzero := eq_zero_of_sum_mem_meanSquareTwo c.support c hmem
  have hq : UpperHalfPlane.qExpansion 1 g = 0 := by
    rw [← hc', sum_eq_zero fun k hk => by rw [hzero k hk, zero_smul]]
  have h1 : (1 : ℝ) ∈
      ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    have := Subgroup.strictWidthInfty_mem_strictPeriods
      ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at this
  refine ModularFormClass.eq_of_forall_qCoeff_eq h1 fun n => ?_
  rw [ModularFormClass.qCoeff_eq, ModularFormClass.qCoeff_eq, hq, FunLike.coe_zero,
    UpperHalfPlane.qExpansion_zero, map_zero]

end EisensteinSeries

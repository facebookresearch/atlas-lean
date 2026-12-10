/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Bombieri–Vinogradov: reduction to primitive characters

Every Dirichlet character is induced by a unique primitive character; sums over all non-principal
characters of all moduli up to $Q$, weighted by $1/\varphi(q)$, are bounded by sums over primitive
characters.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open Finset

/-- **Primitive character on integers coprime to the modulus.** For a Dirichlet character $\chi$
modulo $q$ and a natural number $n$ coprime to $q$, $\chi^*(n) = \chi(n)$, where $\chi^*$ is the
primitive character inducing $\chi$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 5. -/
theorem primitiveCharacter_apply_natCast_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : n.Coprime q) : χ.primitiveCharacter n = χ n := by
  have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hn))
  simpa using h

/-- **A character is determined by its primitive character.** For $q \ne 0$, the map sending a
Dirichlet character $\chi$ modulo $q$ to the pair (conductor of $\chi$, primitive character of
$\chi$) is injective.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 5. -/
theorem primitiveSigma_injective (q : ℕ) [NeZero q] :
    Function.Injective (fun χ : DirichletCharacter ℂ q =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ d, DirichletCharacter ℂ d)) := by
  intro χ₁ χ₂ h
  have key : ∀ s t : Σ d, DirichletCharacter ℂ d, s = t → ∀ n : ℕ,
      s.2 (n : ZMod s.1) = t.2 (n : ZMod t.1) := by
    rintro s t rfl n; rfl
  apply MulChar.ext
  intro u
  have hu : (u : ZMod q) = ((u : ZMod q).val : ZMod q) := (ZMod.natCast_zmod_val _).symm
  have hc : ((u : ZMod q).val).Coprime q := ZMod.val_coe_unit_coprime u
  rw [hu, ← primitiveCharacter_apply_natCast_of_coprime χ₁ hc,
    ← primitiveCharacter_apply_natCast_of_coprime χ₂ hc]
  exact key _ _ h _

open Classical in
/-- **Sorting characters by their primitive characters.** For $q \ne 0$ and a non-negative
function $G$ on pairs $(d, \psi)$ of a modulus and a Dirichlet character modulo $d$,
$$\sum_{\chi \bmod q,\ \chi \ne \chi_0} G(\chi^*) \le \sum_{d \mid q,\ d \ge 2}\
\sideset{}{^*}\sum_{\psi \bmod d} G(d, \psi),$$
where $\chi^*$ is the primitive character (with its conductor) inducing $\chi$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28. -/
theorem sum_nontrivial_le_sum_primitive {q : ℕ} [NeZero q]
    (G : (Σ d, DirichletCharacter ℂ d) → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        G ⟨χ.conductor, χ.primitiveCharacter⟩ ≤
      ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d),
        ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), G ⟨d, ψ⟩ := by
  classical
  set σ := fun χ : DirichletCharacter ℂ q =>
    (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ d, DirichletCharacter ℂ d)
  rw [← Finset.sum_sigma]
  rw [← Finset.sum_image (f := G) (g := σ) fun a _ b _ hab => primitiveSigma_injective q hab]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => hG s
  intro s hs
  simp only [mem_image, mem_filter, mem_univ, true_and] at hs
  obtain ⟨χ, hχ, rfl⟩ := hs
  simp only [σ, mem_sigma, mem_filter, Nat.mem_divisors]
  refine ⟨⟨⟨χ.conductor_dvd_level, NeZero.ne q⟩, ?_⟩,
    ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have h0 := χ.conductor_ne_zero
  have h1 : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  omega

/-- **Reciprocal totients over multiples.** For natural numbers $d \ge 1$ and $Q$,
$\sum_{q \le Q,\ d \mid q} 1/\varphi(q) \le \varphi(d)^{-1} \sum_{k \le Q} 1/\varphi(k)$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28. -/
theorem sum_dvd_inv_totient_le {d : ℕ} (hd : 0 < d) (Q : ℕ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / q.totient ≤
      (1 / d.totient) * ∑ k ∈ Icc 1 Q, (1 : ℝ) / k.totient := by
  classical
  have himage : (Icc 1 Q).filter (fun q => d ∣ q) =
      ((Icc 1 Q).filter (fun k => d * k ≤ Q)).image (fun k => d * k) := by
    ext q
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hq1, hqQ⟩, k, rfl⟩
      refine ⟨k, ⟨⟨?_, ?_⟩, hqQ⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hq1
        · exact hk
      · exact le_trans (Nat.le_mul_of_pos_left k hd) hqQ
    · rintro ⟨k, ⟨⟨hk1, _⟩, hkQ⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega)), hkQ⟩,
        dvd_mul_right _ _⟩
  rw [himage, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h), Finset.mul_sum]
  calc ∑ k ∈ (Icc 1 Q).filter (fun k => d * k ≤ Q), (1 : ℝ) / (d * k).totient
      ≤ ∑ k ∈ (Icc 1 Q).filter (fun k => d * k ≤ Q), (1 : ℝ) / d.totient * (1 / k.totient) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
        have hdt : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
        have hkt : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk1
        rw [one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.totient_super_multiplicative d k
    _ ≤ ∑ k ∈ Icc 1 Q, (1 : ℝ) / d.totient * (1 / k.totient) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

open Classical in
/-- **Reduction to primitive characters.** For a natural number $Q$ and a non-negative function
$G$ on pairs $(d, \psi)$ of a modulus and a Dirichlet character modulo $d$,
$$\sum_{q \le Q} \frac{1}{\varphi(q)} \sum_{\chi \bmod q,\ \chi \ne \chi_0} G(\chi^*) \le
\Bigl(\sum_{k \le Q} \frac{1}{\varphi(k)}\Bigr) \sum_{2 \le d \le Q} \frac{1}{\varphi(d)}
\sideset{}{^*}\sum_{\psi \bmod d} G(d, \psi),$$
where $\chi^*$ is the primitive character (with its conductor) inducing $\chi$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28. -/
theorem sum_moduli_le_sum_primitive (Q : ℕ)
    (G : (Σ d, DirichletCharacter ℂ d) → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          G ⟨χ.conductor, χ.primitiveCharacter⟩ ≤
      (∑ k ∈ Icc 1 Q, (1 : ℝ) / k.totient) *
        ∑ d ∈ Icc 2 Q, (1 : ℝ) / d.totient *
          ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), G ⟨d, ψ⟩ := by
  have hH : ∀ d, 0 ≤ ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
      G ⟨d, ψ⟩ := fun d => Finset.sum_nonneg fun _ _ => hG _
  have step1 : ∀ q ∈ Icc 1 Q, (1 : ℝ) / q.totient *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          G ⟨χ.conductor, χ.primitiveCharacter⟩ ≤
      ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), (1 : ℝ) / q.totient *
        ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), G ⟨d, ψ⟩ := by
    intro q hq
    have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
    rw [← Finset.mul_sum]
    have h := sum_nontrivial_le_sum_primitive (q := q) G hG
    have h0 : (0 : ℝ) ≤ 1 / q.totient := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h0
    convert h using 3
  refine (Finset.sum_le_sum step1).trans ?_
  rw [Finset.sum_comm' (t' := Icc 2 Q) (s' := fun d => (Icc 1 Q).filter (fun q => d ∣ q))]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← Finset.sum_mul]
    have h := sum_dvd_inv_totient_le (by have := (mem_Icc.mp hd).1; omega : 0 < d) Q
    calc (∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / q.totient) *
          ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), G ⟨d, ψ⟩
        ≤ ((1 / d.totient) * ∑ k ∈ Icc 1 Q, (1 : ℝ) / k.totient) *
          ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), G ⟨d, ψ⟩ :=
          mul_le_mul_of_nonneg_right h (hH d)
      _ = _ := by ring
  · intro q d
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hq1, hqQ⟩, ⟨hdq, hq0⟩, hd2⟩
      exact ⟨⟨⟨hq1, hqQ⟩, hdq⟩, hd2, le_trans (Nat.le_of_dvd (by omega) hdq) hqQ⟩
    · rintro ⟨⟨⟨hq1, hqQ⟩, hdq⟩, hd2, hdQ⟩
      exact ⟨⟨hq1, hqQ⟩, ⟨hdq, by omega⟩, hd2⟩

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

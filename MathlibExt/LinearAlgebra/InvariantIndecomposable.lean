/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Invariant direct summands and a full-length Jordan block -/

open Module LinearMap Polynomial Submodule

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private abbrev shift (T : End ℂ V) (a : ℂ) := T - algebraMap ℂ (End ℂ V) a

private lemma exact_power_minpoly (T : End ℂ V) (a : ℂ) (n : ℕ)
    (h : shift T a ^ n = 0) (sharp : ∀ k < n, shift T a ^ k ≠ 0) :
    minpoly ℂ T = (X - C a) ^ n := by
  have hd := minpoly.dvd ℂ T (p := (X - C a) ^ n) (by simpa [shift] using h)
  obtain ⟨k, hkn, hk⟩ := (dvd_prime_pow (irreducible_X_sub_C a).prime n).mp hd
  have eqn := eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral T))
    ((monic_X_sub_C a).pow k) hk
  have hzero := minpoly.aeval ℂ T
  rw [eqn] at hzero
  have hp : shift T a ^ k = 0 := by simpa [shift] using hzero
  exact (show k = n by by_contra he; exact sharp k (by omega) hp) ▸ eqn

omit [FiniteDimensional ℂ V] in
private lemma split_blocks {I : Type*} (d : I → ℕ) (μ : I → ℂ)
    (b : Basis (Σ i, Fin (d i + 1)) ℂ V) (T : End ℂ V)
    (h₀ : ∀ i, T (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩)
    (hind : ∀ U W : Submodule ℂ V, U ∈ T.invtSubmodule → W ∈ T.invtSubmodule → IsCompl U W →
      U = ⊥ ∨ W = ⊥) : Subsingleton I := by
  classical
  let space (p : I → Prop) := span ℂ (b '' {t | p t.1})
  have inv (p) : space p ∈ T.invtSubmodule := by
    apply (mem_invtSubmodule T).mpr
    apply span_le.mpr
    rintro _ ⟨⟨i, j⟩, hi, rfl⟩
    have hm (t : Fin (d i + 1)) : b ⟨i, t⟩ ∈ space p := subset_span ⟨⟨i, t⟩, hi, rfl⟩
    change T (b ⟨i, j⟩) ∈ space p
    refine Fin.cases ?_ (fun q => ?_) j
    · rw [h₀]; exact (space p).smul_mem _ (hm _)
    · rw [hs]; exact (space p).add_mem ((space p).smul_mem _ (hm _)) (hm _)
  have nonzero (p : I → Prop) (i : I) (hi : p i) : space p ≠ ⊥ := by
    intro hz
    have hm : b ⟨i, 0⟩ ∈ space p := subset_span ⟨⟨i, 0⟩,hi,rfl⟩
    exact b.ne_zero ⟨i, 0⟩ (by simpa [hz] using hm)
  constructor; intro i j; by_contra hij
  let p := fun a => a = i
  have hcompl : IsCompl (space p) (space fun t => ¬p t) :=
    b.linearIndependent.isCompl_span_image b.span_eq
      (isCompl_compl (x := {t : Σ i, Fin (d i + 1) | p t.1}))
  exact (hind _ _ (inv p) (inv (fun t => ¬p t)) hcompl).elim (nonzero p i rfl)
    (nonzero (fun t => ¬p t) j (Ne.symm hij))

omit [FiniteDimensional ℂ V] in
private lemma shift_chain_powers (T : End ℂ V) (a : ℂ) (d : ℕ) (u : Fin (d + 1) → V)
    (h₀ : T (u 0) = a • u 0) (hs : ∀ j : Fin d, T (u j.succ) = a • u j.succ + u j.castSucc)
    (j : Fin (d + 1)) : (shift T a ^ j.val) (u j) = u 0 ∧ (shift T a ^ (j.val + 1)) (u j) = 0 := by
  have hz : shift T a (u 0) = 0 := by simp [shift, h₀, Algebra.algebraMap_eq_smul_one]
  have hsub (q : Fin d) : shift T a (u q.succ) = u q.castSucc := by
    simp [shift, hs, Algebra.algebraMap_eq_smul_one]
  induction j using Fin.induction with
  | zero => simpa using hz
  | succ q ih =>
    rw [Fin.val_succ, pow_succ (shift T a) q.val, mul_apply_eq_comp, hsub,
      pow_succ, mul_apply_eq_comp]
    simpa [hsub, ← mul_apply_eq_comp, ← pow_succ] using ih

private lemma power_on_summand (N : End ℂ V) (U : Submodule ℂ V)
    (hU : ∀ x ∈ U, N x ∈ U) {k n : ℕ} (hn : N ^ n = 0) (hk : finrank ℂ U ≤ k)
    (x : V) (hx : x ∈ U) : (N ^ k) x = 0 := by
  let R := N.restrict hU
  have hR : R ^ n = 0 := by
    ext y; simp [R, Module.End.pow_restrict, hn]
  have htop := ker_pow_le_ker_pow_finrank R n
  rw [hR, ker_zero, top_le_iff, ker_eq_top] at htop
  have more : R ^ k = 0 := pow_eq_zero_of_le hk htop
  change (N.restrict hU) ^ k = 0 at more
  rw [Module.End.pow_restrict k hU] at more
  exact congrArg (fun f : End ℂ U => (f ⟨x, hx⟩ : V)) more

/-- **Invariant direct summands and the minimal polynomial.**
Let $T$ be an endomorphism of a finite-dimensional complex vector space $V$. There is no direct
sum $V=U\oplus W$ with $U$ and $W$ both nonzero and $T$-invariant if and only if the minimal
polynomial of $T$ is $(X-\lambda)^{\dim V}$ for some $\lambda\in\mathbb C$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8C, Exercise 14, p. 325](https://linear.axler.net/LADR4e.pdf#page=339), for nonzero complex
spaces. The zero-dimensional case is derived here. -/
public theorem no_invariant_direct_sum_iff_minpoly (T : End ℂ V) :
    (∀ U W : Submodule ℂ V, U ∈ T.invtSubmodule → W ∈ T.invtSubmodule → IsCompl U W →
      U = ⊥ ∨ W = ⊥) ↔ ∃ a : ℂ, minpoly ℂ T = (X - C a) ^ finrank ℂ V := by
  classical
  constructor
  · intro hind
    obtain ⟨k, d, μ, b, h₀, hs, _⟩ := exists_jordanBasis_of_charpoly_splits T (IsAlgClosed.splits _)
    have := split_blocks d μ b T h₀ hs hind
    cases k with
    | zero =>
      have hdim : finrank ℂ V = 0 := by simpa using finrank_eq_card_basis b
      refine ⟨0, ?_⟩; rw [hdim]; apply exact_power_minpoly
      · apply b.ext; rintro ⟨i, -⟩; exact i.elim0
      · omega
    | succ k =>
      let i : Fin (k + 1) := 0
      have hdim : finrank ℂ V = d i + 1 := by
        rw [finrank_eq_card_basis b, Fintype.card_sigma, Finset.sum_eq_single i]
        · simp
        · intro j _ h; exact (h (Subsingleton.elim ..)).elim
        · simp
      let u (j : Fin (d i + 1)) := b ⟨i, j⟩
      have step := shift_chain_powers T (μ i) (d i) u (h₀ i) (hs i)
      refine ⟨μ i, ?_⟩; rw [hdim]; apply exact_power_minpoly
      · apply b.ext; rintro ⟨t, j⟩; obtain rfl := Subsingleton.elim i t
        have hj : u j ∈ ker (shift T (μ i) ^ (j.val + 1)) := (step j).2
        have h := ker_pow_le_ker_pow_finrank (shift T (μ i)) _ hj
        rw [hdim] at h; exact h
      · intro l hl he
        let j : Fin (d i + 1) := ⟨l, hl⟩
        have hz : (shift T (μ i) ^ j.val) (u j) = 0 := by rw [show j.val = l from rfl, he]; rfl
        exact b.ne_zero ⟨i, 0⟩ ((step j).1.symm.trans hz)
  · rintro ⟨a, hmin⟩ U W hU hW hsum
    by_contra! hn
    let n := finrank ℂ V
    let N := shift T a
    have hnil : N ^ n = 0 := by
      have h := minpoly.aeval ℂ T; rw [hmin] at h; simpa [N, n, shift] using h
    have stable (S : Submodule ℂ V) (hS : S ∈ T.invtSubmodule) : ∀ x ∈ S, N x ∈ S := by
      intro x hx; exact S.sub_mem ((mem_invtSubmodule T).mp hS hx) (S.smul_mem a hx)
    have dimsum := Submodule.finrank_add_eq_of_isCompl hsum
    have hpos (S : Submodule ℂ V) (hS : S ≠ ⊥) : 0 < finrank ℂ S := by
      have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hS); simpa using h
    have h₁ := hpos U hn.1; have h₂ := hpos W hn.2
    have ht : N ^ (n - 1) = 0 := by
      apply LinearMap.ext; intro x
      have hx : x ∈ U ⊔ W := by rw [hsum.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, power_on_summand N U (stable U hU) hnil (by dsimp [n]; omega) u hu,
        power_on_summand N W (stable W hW) hnil (by dsimp [n]; omega) w hw, add_zero]; rfl
    have divides := minpoly.dvd ℂ T (p := (X - C a) ^ (n - 1)) (by simpa [N, shift] using ht)
    rw [hmin] at divides
    have deg := natDegree_le_of_dvd divides (pow_ne_zero _ (X_sub_C_ne_zero a))
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at deg
    dsimp [n] at deg; omega

end Module.End

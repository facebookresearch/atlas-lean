/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleLocalEulerFactors
public import MathlibExt.NumberTheory.LSeries.OesterleEulerValueBound

/-!
# Oesterlé's change of parameters below `U`

Let `D` be a fundamental discriminant and `P` the set of ramified primes below `U`, and suppose that
at most one split prime lies below `U`, and that such a prime is at least `V`. Suppose the Dirichlet
series with coefficients `g_n` converges absolutely on `Re s > 3/2` and equals the product of these
Euler factors there. Under (C1), (C2) and `b = ν_D` at prime powers, the parameters of Oesterlé's
Euler factors can then be changed without changing the factors on `Re s > 1/2`, so that the factors
below `U` have the shape assumed in (3.5.2)–(3.5.4)
(`MetaMathlibExt.OesterleFundamentalIdentity.exists_params_localShapeBelow`). The proof changes the
parameters only at the inert and ramified primes below `U`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex
open scoped LSeries.notation

/-- **The change of parameters below `U`.** Let `D` be a fundamental discriminant and `χ_D` its
Kronecker symbol, let `G = ∑ g_n n^{-s}` converge absolutely on `Re s > 3/2` and equal there the
product of Oesterlé's factors `G_p = eulerFactor α β α' β' p`, with (C2)
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` and (C1) `|g_n n^{-1/2}| ≤ ∑_{kl = n} b_k b_l`, and assume that
`b` agrees with `ν_D = |μ| ⋆ χ_D` at prime powers. Let `U`, `V` be real numbers and `P` a finite set
of primes such that
* `P` consists of the primes `p < U` with `χ_D(p) = 0` (the ramified primes below `U`);
* every prime `p < U` with `χ_D(p) ≠ 0, -1` is at least `V`, and there is at most one such prime.
Then there are parameters `α̃, β̃, α̃', β̃'` satisfying (C2), with the same Euler factors as
`α, β, α', β'` on `Re s > 1/2` at every prime (so the same partial Euler products `G(U', s)` there,
for every `U'`), for which the factors below `U` have Oesterlé's shape
(`LocalShapeBelow α̃ β̃ α̃' β̃' P U V`).

The theorem asserts only these properties of the new parameters. The proof chooses them as
follows: at each inert prime `p < U` the parameters become `(0, 0, 0, 0)`, at each ramified prime
`p < U` they become `(a, b, 0, 0)` with the `a`, `b` of the local Euler factors, and they are
unchanged elsewhere.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1) and (C2) (p. 314), as used in
§3.5 for (3.5.2)–(3.5.4) (p. 318); the change of parameters is recomputed. -/
theorem exists_params_localShapeBelow {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {g α β α' β' : ℕ → ℂ} {b : ℕ → ℝ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (hC1 : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ (b ⍟ b) n)
    (hb : ∀ p : ℕ, p.Prime → ∀ i, b (p ^ i) = (AbsMoebiusKronecker.nu D (p ^ i) : ℝ))
    {P : Finset ℕ} {U V : ℝ}
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p : ℝ) < U ∧ kroneckerSym D p = 0)
    (hV : ∀ p : ℕ, p.Prime → (p : ℝ) < U → kroneckerSym D p ≠ 0 → kroneckerSym D p ≠ -1 →
      V ≤ p)
    (hone : ∀ p q : ℕ, p.Prime → q.Prime → (p : ℝ) < U → (q : ℝ) < U →
      kroneckerSym D p ≠ 0 → kroneckerSym D p ≠ -1 →
      kroneckerSym D q ≠ 0 → kroneckerSym D q ≠ -1 → p = q) :
    ∃ α₁ β₁ α₁' β₁' : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖α₁ p‖ ≤ √p ∧ ‖β₁ p‖ ≤ √p ∧ ‖α₁' p‖ ≤ √p ∧ ‖β₁' p‖ ≤ √p) ∧
      (∀ p : ℕ, p.Prime → ∀ s : ℂ, 1 / 2 < s.re →
        eulerFactor α₁ β₁ α₁' β₁' p s = eulerFactor α β α' β' p s) ∧
      (∀ U' : ℝ, ∀ s : ℂ, 1 / 2 < s.re →
        partialEuler α₁ β₁ α₁' β₁' U' s = partialEuler α β α' β' U' s) ∧
      LocalShapeBelow α₁ β₁ α₁' β₁' P U V := by
  classical
  -- `b 1 = ν_D(1) = 1`, so `b` is `b 1 · ν_D` at the powers of each prime
  have hb' : ∀ p : ℕ, p.Prime → ∀ i,
      b (p ^ i) = b 1 * (AbsMoebiusKronecker.nu D (p ^ i) : ℝ) := by
    intro p hp i
    have h1 : b 1 = 1 := by
      have h := hb p hp 0
      rw [pow_zero] at h
      rw [h, AbsMoebiusKronecker.nu, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
        Finset.sum_singleton]
      simp [AbsMoebiusKronecker.absMoebius, toArithmeticFunction, kroneckerSym_one]
    rw [h1, one_mul, hb p hp i]
  have hS0 := fun p (hp : p.Prime) =>
    eulerFactor_shape_of_kroneckerSym hD hg hprod hC2 hC1 hp (hb' p hp)
  -- the local parameters at ramified primes
  have hram : ∀ p : ℕ, ∃ u v : ℂ, p.Prime → kroneckerSym D p = 0 →
      (u = α p ∨ u = β p ∨ u = 0) ∧ (v = α p ∨ v = β p ∨ v = 0) ∧ ∀ s : ℂ, 1 / 2 < s.re →
        eulerFactor α β α' β' p s = eulerFactor (fun _ => u) (fun _ => v) 0 0 p s := by
    intro p
    by_cases h : p.Prime ∧ kroneckerSym D p = 0
    · obtain ⟨u, v, h1, h2, h3⟩ := (hS0 p h.1).2 h.2
      exact ⟨u, v, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun hp h0 => absurd ⟨hp, h0⟩ h⟩
  choose u v huv using hram
  -- the new parameters
  set inert : ℕ → Prop := fun p => (p : ℝ) < U ∧ kroneckerSym D p = -1
  set ram : ℕ → Prop := fun p => (p : ℝ) < U ∧ kroneckerSym D p = 0
  set α₁ : ℕ → ℂ := fun p => if inert p then 0 else if ram p then u p else α p
  set β₁ : ℕ → ℂ := fun p => if inert p then 0 else if ram p then v p else β p
  set α₁' : ℕ → ℂ := fun p => if inert p ∨ ram p then 0 else α' p
  set β₁' : ℕ → ℂ := fun p => if inert p ∨ ram p then 0 else β' p
  -- at an inert prime below `U` the new factor is `1`
  have htriv : ∀ p, inert p → ∀ s, eulerFactor α₁ β₁ α₁' β₁' p s = 1 := fun p hi s => by
    simp [eulerFactor, α₁, β₁, α₁', β₁', hi]
  have hagree : ∀ p : ℕ, p.Prime → ∀ s : ℂ, 1 / 2 < s.re →
      eulerFactor α₁ β₁ α₁' β₁' p s = eulerFactor α β α' β' p s := by
    intro p hp s hs
    by_cases hi : inert p
    · rw [htriv p hi s, (hS0 p hp).1 hi.2 s hs]
    · by_cases hr : ram p
      · rw [(huv p hp hr.2).2.2 s hs]
        simp [eulerFactor, α₁, β₁, α₁', β₁', hi, hr]
      · simp [eulerFactor, α₁, β₁, α₁', β₁', hi, hr]
  have hsq : ∀ p : ℕ, (0 : ℝ) ≤ √p := fun p => Real.sqrt_nonneg _
  refine ⟨α₁, β₁, α₁', β₁', fun p hp => ?_, hagree, fun U' s hs => ?_, ?_, ?_, ?_⟩
  · obtain ⟨ha, hb', ha', hb''⟩ := hC2 p hp
    have hcase : ∀ w : ℂ, (w = α p ∨ w = β p ∨ w = 0) → ‖w‖ ≤ √p := by
      rintro w (rfl | rfl | rfl)
      · exact ha
      · exact hb'
      · simp
    by_cases hi : inert p
    · simp [α₁, β₁, α₁', β₁', hi, hsq]
    · by_cases hr : ram p
      · obtain ⟨h1, h2, -⟩ := huv p hp hr.2
        simp only [α₁, β₁, α₁', β₁', hi, hr, ite_false, ite_true, or_true, norm_zero]
        exact ⟨hcase _ h1, hcase _ h2, hsq p, hsq p⟩
      · simp only [α₁, β₁, α₁', β₁', hi, hr, ite_false, or_self]
        exact ⟨ha, hb', ha', hb''⟩
  · unfold partialEuler
    exact Finset.prod_congr rfl fun p hp => hagree p (Finset.mem_filter.1 hp).2 s hs
  · intro p hp
    obtain ⟨hpp, hpU, h0⟩ := (hP p).1 hp
    have hr : ram p := ⟨hpU, h0⟩
    exact ⟨hpp, hpU, by simp [α₁', hr], by simp [β₁', hr]⟩
  · intro p hp hpU hpP
    by_cases hm : kroneckerSym D p = -1
    · exact Or.inr (htriv p ⟨hpU, hm⟩)
    · by_cases h0 : kroneckerSym D p = 0
      · exact absurd ((hP p).2 ⟨hp, hpU, h0⟩) hpP
      · exact Or.inl (hV p hp hpU h0 hm)
  · intro p q hp hq hpU hqU hpP hqP hpn hqn
    have key : ∀ r : ℕ, r.Prime → (r : ℝ) < U → r ∉ P →
        ¬ (∀ s, eulerFactor α₁ β₁ α₁' β₁' r s = 1) →
        kroneckerSym D r ≠ 0 ∧ kroneckerSym D r ≠ -1 := fun r hr hrU hrP hrn =>
      ⟨fun h0 => hrP ((hP r).2 ⟨hr, hrU, h0⟩), fun hm => hrn (htriv r ⟨hrU, hm⟩)⟩
    obtain ⟨hp0, hpm⟩ := key p hp hpU hpP hpn
    obtain ⟨hq0, hqm⟩ := key q hq hqU hqP hqn
    exact hone p q hp hq hpU hqU hp0 hpm hq0 hqm

end OesterleFundamentalIdentity
end MetaMathlibExt

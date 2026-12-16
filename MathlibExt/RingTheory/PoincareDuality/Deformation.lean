/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.GradedSubspace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-!
# Deformations of Hodge–Riemann forms

Using the semicontinuity, limit and path lemmas for signatures of real symmetric bilinear forms
(`MathlibExt.RingTheory.PoincareDuality.Signature`), we prove, following K. Adiprasito, J. Huh
and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188 (2018), proof of
Proposition 7.16 (numbered as in arXiv:1511.02888):

* `IsPoincareDualityAlgebra.hodgeRiemann_of_isPreconnected`: if `HL(ℓ t)` holds along a family
  `ℓ t ∈ A 1` with continuous Hodge–Riemann forms on a preconnected set, then `HR(ℓ t₀)` implies
  `HR(ℓ t₁)`;
* `IsPoincareDualityAlgebra.hodgeRiemann_of_segment`: the case of the segment
  `ℓ t = (1 - t) ℓ₀ + t ℓ₁`, `t ∈ [0, 1]`;
* `satisfiesHodgeRiemann_eventually`: a graded family of subspaces satisfies `HR(ℓ t)` eventually
  along a filter when the Hodge–Riemann forms converge to symmetric forms nondegenerate on the
  pieces with the right positive indices.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open Module Finset Filter Topology


variable {R : Type*} [CommRing R] [Algebra ℝ R]

namespace IsPoincareDualityAlgebra

variable {A : ℕ → Submodule ℝ R} {r : ℕ} {deg : R →ₗ[ℝ] ℝ}
  (hA : IsPoincareDualityAlgebra A r deg)
include hA

/-- **Deformation of the Hodge–Riemann relations along hard Lefschetz classes.** Let $R$ be a
Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`
(`IsPoincareDualityAlgebra A r deg`). Let $X$ be a topological space, $s \subseteq X$ a
preconnected set and $\ell : X \to R$ (`ℓ`) a map such that for every $t \in s$,
$\ell(t) \in A^1$ (`A 1`) and $\ell(t)$ satisfies hard Lefschetz
(`HardLefschetz A r (ℓ t)`), and such that for all $q \in \mathbb{N}$ and $x, y \in R$ the
value $Q^q_{\ell(t)}(x, y)$ of the Hodge–Riemann pairing `hodgeRiemannPairing r deg (ℓ t) q`
is continuous in $t$ on $s$. If $\ell(t_0)$ satisfies the Hodge–Riemann relations
(`HodgeRiemann A r deg (ℓ t₀)`) for some $t_0 \in s$, then $\ell(t_1)$ satisfies them
(`HodgeRiemann A r deg (ℓ t₁)`) for every $t_1 \in s$. -/
theorem hodgeRiemann_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {ℓ : X → R} (hℓ : ∀ t ∈ s, ℓ t ∈ A 1)
    (hHL : ∀ t ∈ s, HardLefschetz A r (ℓ t))
    (hcont : ∀ q x y, ContinuousOn (fun t => hodgeRiemannPairing r deg (ℓ t) q x y) s)
    {t₀ t₁ : X} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) (hHR : HodgeRiemann A r deg (ℓ t₀)) :
    HodgeRiemann A r deg (ℓ t₁) := by
  have hnd : ∀ t ∈ s, ∀ q, 2 * q ≤ r →
      ((hodgeRiemannPairing r deg (ℓ t) q).restrict (A q)).Nondegenerate := by
    intro t ht q hq
    rw [← hodgeRiemannForm_eq_restrict]
    exact (hA.hardLefschetz_iff_nondegenerate (hℓ t ht)).mp (hHL t ht) q hq
  rw [hA.hodgeRiemann_iff_signature (hℓ t₀ ht₀)] at hHR
  rw [hA.hodgeRiemann_iff_signature (hℓ t₁ ht₁)]
  intro q hq
  refine ⟨by rw [hodgeRiemannForm_eq_restrict]; exact hnd t₁ ht₁ q hq, ?_⟩
  have := hA.finiteDimensional q
  rw [← (hHR q hq).2, hodgeRiemannForm_eq_restrict, hodgeRiemannForm_eq_restrict,
    (LinearMap.BilinForm.sig_eq_of_isPreconnected hs
      (B := fun t => (hodgeRiemannPairing r deg (ℓ t) q).restrict (A q))
      (fun x y => hcont q x y) (fun t _ => (hodgeRiemannPairing_isSymm r deg (ℓ t) q).restrict _)
      (fun t ht => hnd t ht q hq) ht₁ ht₀).1]

omit hA in
/-- Along the segment `ℓ t = (1 - t) ℓ₀ + t ℓ₁`, the values `φ (ℓ t ^ k z)` of a linear functional
depend continuously on `t`. -/
theorem continuous_apply_segment_pow_mul (φ : R →ₗ[ℝ] ℝ) (ℓ₀ ℓ₁ : R) (k : ℕ) (z : R) :
    Continuous fun t : ℝ => φ (((1 - t) • ℓ₀ + t • ℓ₁) ^ k * z) := by
  induction k generalizing z with
  | zero => simpa using continuous_const
  | succ k ih =>
    have h : ∀ t : ℝ, φ (((1 - t) • ℓ₀ + t • ℓ₁) ^ (k + 1) * z) =
        φ (((1 - t) • ℓ₀ + t • ℓ₁) ^ k * (ℓ₀ * z)) +
          t * φ (((1 - t) • ℓ₀ + t • ℓ₁) ^ k * ((ℓ₁ - ℓ₀) * z)) := by
      intro t
      rw [pow_succ, mul_assoc, show ((1 - t) • ℓ₀ + t • ℓ₁) * z = ℓ₀ * z + t • ((ℓ₁ - ℓ₀) * z) by
        simp only [add_mul, smul_mul_assoc, sub_mul, smul_sub, sub_smul, one_smul]; abel,
        mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
    simp only [h]
    exact (ih _).add (continuous_id.mul (ih _))

/-- **Hodge–Riemann relations along a segment of hard Lefschetz classes.** Let $R$ be a
Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`
(`IsPoincareDualityAlgebra A r deg`). If $\ell_0, \ell_1 \in A^1$ (`A 1`), the class
$(1 - t)\ell_0 + t\ell_1$ satisfies hard Lefschetz (`HardLefschetz A r`) for every
$t \in [0, 1]$, and $\ell_0$ satisfies the Hodge–Riemann relations (`HodgeRiemann A r deg ℓ₀`),
then $\ell_1$ satisfies them (`HodgeRiemann A r deg ℓ₁`).

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Proposition 7.16 (abstract form). -/
theorem hodgeRiemann_of_segment {ℓ₀ ℓ₁ : R} (hℓ₀ : ℓ₀ ∈ A 1) (hℓ₁ : ℓ₁ ∈ A 1)
    (hHL : ∀ t ∈ Set.Icc (0 : ℝ) 1, HardLefschetz A r ((1 - t) • ℓ₀ + t • ℓ₁))
    (hHR : HodgeRiemann A r deg ℓ₀) : HodgeRiemann A r deg ℓ₁ := by
  have h := hA.hodgeRiemann_of_isPreconnected (ℓ := fun t : ℝ => (1 - t) • ℓ₀ + t • ℓ₁)
    isPreconnected_Icc (fun t _ => add_mem (Submodule.smul_mem _ _ hℓ₀)
      (Submodule.smul_mem _ _ hℓ₁)) hHL ?_ (t₀ := 0) (t₁ := 1)
    (by simp) (by simp) (by simpa using hHR)
  · simpa using h
  · intro q x y
    refine Continuous.continuousOn ?_
    simp only [hodgeRiemannPairing_apply]
    refine continuous_const.mul ?_
    simp only [mul_left_comm x]
    exact continuous_apply_segment_pow_mul deg ℓ₀ ℓ₁ _ (x * y)

end IsPoincareDualityAlgebra

/-- **Limit lemma for `HR` of graded subspaces.** Let `t ↦ ℓ t` be a family of classes and `V` a
graded family of subspaces of a finite-dimensional `R`. Suppose that for each `q` with `2 q ≤ r`
the Hodge–Riemann pairings `Q_{ℓ t}^q (x, y)` converge along `l` to `B₀ q x y`, where `B₀ q` is
symmetric and nondegenerate on `V q` with positive index `∑_{i ≤ q} (-1)^i dim V (q - i)`. Then
eventually along `l`, `V` satisfies `HR(ℓ t)`. -/
theorem satisfiesHodgeRiemann_eventually [FiniteDimensional ℝ R] {r : ℕ} {deg : R →ₗ[ℝ] ℝ}
    {X : Type*} {l : Filter X} {ℓ : X → R} {V : ℕ → Submodule ℝ R}
    (B₀ : ℕ → LinearMap.BilinForm ℝ R)
    (hB : ∀ q, 2 * q ≤ r → ∀ x y,
      Tendsto (fun t => hodgeRiemannPairing r deg (ℓ t) q x y) l (𝓝 (B₀ q x y)))
    (hB₀s : ∀ q, 2 * q ≤ r → (B₀ q).IsSymm)
    (hB₀ : ∀ q, 2 * q ≤ r → ((B₀ q).restrict (V q)).Nondegenerate ∧
      (sigPos ((B₀ q).restrict (V q)).toQuadraticMap : ℤ) = altDimSum V q) :
    ∀ᶠ t in l, SatisfiesHodgeRiemann r deg (ℓ t) V := by
  have hfin : ∀ q ∈ Finset.range (r + 1), ∀ᶠ t in l, 2 * q ≤ r →
      ((hodgeRiemannPairing r deg (ℓ t) q).restrict (V q)).Nondegenerate ∧
      (sigPos ((hodgeRiemannPairing r deg (ℓ t) q).restrict (V q)).toQuadraticMap : ℤ) =
        altDimSum V q := by
    intro q _
    by_cases hq : 2 * q ≤ r
    · filter_upwards [LinearMap.BilinForm.eventually_nondegenerate_and_sig_eq_of_tendsto
        (B := fun t => (hodgeRiemannPairing r deg (ℓ t) q).restrict (V q))
        (B₀ := (B₀ q).restrict (V q)) (fun x y => hB q hq x y)
        (Eventually.of_forall fun t => (hodgeRiemannPairing_isSymm r deg (ℓ t) q).restrict _)
        ((hB₀s q hq).restrict _) (hB₀ q hq).1] with t ht _
      exact ⟨ht.1, by rw [ht.2.1]; exact (hB₀ q hq).2⟩
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [(eventually_all_finset _).2 hfin] with t ht q hq
  exact ht q (Finset.mem_range.mpr (by omega)) hq

end MathlibExt.RingTheory.PoincareDuality

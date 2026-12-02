/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PoonenCurveQuadrics
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# At most twelve points of Poonen's two quadrics lie outside $y_1y_2z \ne 0$

For $q$ odd, the curve $X$ of the proof of Lemma 2.3 of Poonen's "Characterizing integers among
rational numbers with a universal-existential formula" is the part of the intersection of the
quadrics `PoonenCurve.quadricsOdd c a` where $y_1y_2z \ne 0$. Over any field, for $c \ne 0$, the
common zeros of the quadrics in $\mathbb{P}^3(K)$ with $y_1y_2z = 0$ form a set of extended
cardinality at most $12$, so a finite set of at most $12$ points
(`PoonenCurve.encard_boundary_le_twelve`).
-/

set_option autoImplicit false

@[expose] public section

open MvPolynomial

namespace PoonenCurve

variable {K : Type*} [Field K]

-- For `c ≠ 0`, the solutions of `c * y ^ 2 = d` are among `y₀` and `-y₀`, for some `y₀`.
private theorem exists_eq_or_eq_neg {c : K} (hc : c ≠ 0) (d : K) :
    ∃ y₀ : K, ∀ y, c * y ^ 2 = d → y = y₀ ∨ y = -y₀ := by
  by_cases h : ∃ y, c * y ^ 2 = d
  · obtain ⟨y₀, hy₀⟩ := h
    refine ⟨y₀, fun y hy => ?_⟩
    have h0 : c * ((y - y₀) * (y + y₀)) = 0 := by linear_combination hy - hy₀
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hc) with h0 | h0
    · exact Or.inl (by linear_combination h0)
    · exact Or.inr (by linear_combination h0)
  · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ h⟩

-- The two quadrics at a multiple `w = t • v` of a common zero `v`.
private theorem eqs_of_forall {c a t : K} {v w : Fin 4 → K}
    (hp : ∀ i, eval v (quadricsOdd c a i) = 0) (hw : w = t • v) :
    w 0 ^ 2 - c * w 1 ^ 2 - w 3 ^ 2 = 0 ∧ (a / 2 * w 3 - w 0) ^ 2 - c * w 2 ^ 2 - w 3 ^ 2 = 0 := by
  have h0 : v 0 ^ 2 - c * v 1 ^ 2 - v 3 ^ 2 = 0 := by simpa [quadricsOdd] using hp 0
  have h1 : (a / 2 * v 3 - v 0) ^ 2 - c * v 2 ^ 2 - v 3 ^ 2 = 0 := by
    simpa [quadricsOdd] using hp 1
  subst hw
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨by linear_combination t ^ 2 * h0, by linear_combination t ^ 2 * h1⟩

-- A common zero with `z = 0` and `y₁ y₂ = 0` is the zero vector.
private theorem eq_zero_of_eqs {c a : K} (hc : c ≠ 0) {v : Fin 4 → K}
    (hp : ∀ i, eval v (quadricsOdd c a i) = 0) (h3 : v 3 = 0) (h : v 1 * v 2 = 0) : v = 0 := by
  obtain ⟨E0, E1⟩ := eqs_of_forall hp (one_smul K v).symm
  rw [h3] at E0 E1
  have h0 : v 0 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.1
    (by linear_combination v 0 ^ 2 * E0 + c * v 1 ^ 2 * E1 + c ^ 2 * v 1 * v 2 * h)
  rw [h0] at E0 E1
  have h1 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (by linear_combination -E0 : c * v 1 ^ 2 = 0)).resolve_left hc)
  have h2 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (by linear_combination -E1 : c * v 2 ^ 2 = 0)).resolve_left hc)
  exact funext fun j => by fin_cases j <;> assumption

-- A set of points `p` with `p.rep k ≠ 0` and `(p.rep k)⁻¹ • p.rep` among four vectors is finite,
-- with at most four elements.
private theorem finite_and_ncard_le_four {s : Set (Projectivization K (Fin 4 → K))} (k : Fin 4)
    {v₁ v₂ v₃ v₄ : Fin 4 → K}
    (h : ∀ p ∈ s, p.rep k ≠ 0 ∧ (p.rep k)⁻¹ • p.rep ∈ ({v₁, v₂, v₃, v₄} : Set (Fin 4 → K))) :
    s.Finite ∧ s.ncard ≤ 4 := by
  classical
  have ht : ({v₁, v₂, v₃, v₄} : Set (Fin 4 → K)).ncard ≤ 4 := by
    rw [show ({v₁, v₂, v₃, v₄} : Set (Fin 4 → K)) = ↑({v₁, v₂, v₃, v₄} : Finset (Fin 4 → K)) by
      simp, Set.ncard_coe_finset]
    exact Finset.card_le_four
  have hinj : Set.InjOn (fun p : Projectivization K (Fin 4 → K) => (p.rep k)⁻¹ • p.rep) s := by
    intro p hp q hq hpq
    rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨p.rep k * (q.rep k)⁻¹, ?_⟩
    have := congrArg (fun w => p.rep k • w) hpq
    simp only [smul_smul, mul_inv_cancel₀ (h p hp).1, one_smul] at this
    exact this.symm
  exact ⟨Set.Finite.of_finite_image ((Set.toFinite _).subset (by
      rintro _ ⟨p, hp, rfl⟩
      exact (h p hp).2)) hinj,
    (Set.ncard_le_ncard_of_injOn _ (fun p hp => (h p hp).2) hinj).trans ht⟩

-- The points with `y₁ = 0`: `z ≠ 0`, and `(x₁ : 0 : y₂ : 1)` has `x₁ = ±1`, so `cy₂²` is fixed.
private theorem boundary_y₁ {c : K} (hc : c ≠ 0) (a : K) : ∃ v₁ v₂ v₃ v₄ : Fin 4 → K,
    ∀ p : Projectivization K (Fin 4 → K), (∀ i, eval p.rep (quadricsOdd c a i) = 0) →
      p.rep 1 = 0 → p.rep 3 ≠ 0 ∧ (p.rep 3)⁻¹ • p.rep ∈ ({v₁, v₂, v₃, v₄} : Set (Fin 4 → K)) := by
  obtain ⟨u, hu⟩ := exists_eq_or_eq_neg hc ((a / 2 - 1) ^ 2 - 1)
  obtain ⟨u', hu'⟩ := exists_eq_or_eq_neg hc ((a / 2 + 1) ^ 2 - 1)
  refine ⟨![1, 0, u, 1], ![1, 0, -u, 1], ![-1, 0, u', 1], ![-1, 0, -u', 1], fun p hp h1 => ?_⟩
  have h3 : p.rep 3 ≠ 0 := fun h3 => p.rep_ne_zero (eq_zero_of_eqs hc hp h3 (by simp [h1]))
  refine ⟨h3, ?_⟩
  set w := (p.rep 3)⁻¹ • p.rep with hw
  obtain ⟨E0, E1⟩ := eqs_of_forall hp hw
  have w1 : w 1 = 0 := by simp [hw, h1]
  have w3 : w 3 = 1 := by simp [hw, h3]
  rw [w1, w3] at E0
  rw [w3] at E1
  rw [show w = ![w 0, 0, w 2, 1] from funext fun j => by fin_cases j <;> simp [w1, w3]]
  rcases mul_eq_zero.1 (by linear_combination E0 : (w 0 - 1) * (w 0 + 1) = 0) with h | h
  · have hx : w 0 = 1 := by linear_combination h
    rcases hu (w 2) (by rw [hx] at E1; linear_combination -E1) with h' | h' <;> simp [hx, h']
  · have hx : w 0 = -1 := by linear_combination h
    rcases hu' (w 2) (by rw [hx] at E1; linear_combination -E1) with h' | h' <;> simp [hx, h']

-- The points with `y₂ = 0`: `z ≠ 0`, and `(x₁ : y₁ : 0 : 1)` has `x₁ = a/2 ± 1`, so `cy₁²` is
-- fixed.
private theorem boundary_y₂ {c : K} (hc : c ≠ 0) (a : K) : ∃ v₁ v₂ v₃ v₄ : Fin 4 → K,
    ∀ p : Projectivization K (Fin 4 → K), (∀ i, eval p.rep (quadricsOdd c a i) = 0) →
      p.rep 2 = 0 → p.rep 3 ≠ 0 ∧ (p.rep 3)⁻¹ • p.rep ∈ ({v₁, v₂, v₃, v₄} : Set (Fin 4 → K)) := by
  obtain ⟨u, hu⟩ := exists_eq_or_eq_neg hc ((a / 2 - 1) ^ 2 - 1)
  obtain ⟨u', hu'⟩ := exists_eq_or_eq_neg hc ((a / 2 + 1) ^ 2 - 1)
  refine ⟨![a / 2 - 1, u, 0, 1], ![a / 2 - 1, -u, 0, 1], ![a / 2 + 1, u', 0, 1],
    ![a / 2 + 1, -u', 0, 1], fun p hp h2 => ?_⟩
  have h3 : p.rep 3 ≠ 0 := fun h3 => p.rep_ne_zero (eq_zero_of_eqs hc hp h3 (by simp [h2]))
  refine ⟨h3, ?_⟩
  set w := (p.rep 3)⁻¹ • p.rep with hw
  obtain ⟨E0, E1⟩ := eqs_of_forall hp hw
  have w2 : w 2 = 0 := by simp [hw, h2]
  have w3 : w 3 = 1 := by simp [hw, h3]
  rw [w3] at E0
  rw [w2, w3] at E1
  rw [show w = ![w 0, w 1, 0, 1] from funext fun j => by fin_cases j <;> simp [w2, w3]]
  rcases mul_eq_zero.1 (by linear_combination E1 :
    (a / 2 - w 0 - 1) * (a / 2 - w 0 + 1) = 0) with h | h
  · have hx : w 0 = a / 2 - 1 := by linear_combination -h
    rcases hu (w 1) (by rw [hx] at E0; linear_combination -E0) with h' | h' <;> simp [hx, h']
  · have hx : w 0 = a / 2 + 1 := by linear_combination -h
    rcases hu' (w 1) (by rw [hx] at E0; linear_combination -E0) with h' | h' <;> simp [hx, h']

-- The points with `z = 0`: `y₁ ≠ 0`, and `(x₁ : 1 : y₂ : 0)` has `x₁² = c` and `cy₂² = c`.
private theorem boundary_z {c : K} (hc : c ≠ 0) (a : K) : ∃ v₁ v₂ v₃ v₄ : Fin 4 → K,
    ∀ p : Projectivization K (Fin 4 → K), (∀ i, eval p.rep (quadricsOdd c a i) = 0) →
      p.rep 3 = 0 → p.rep 1 ≠ 0 ∧ (p.rep 1)⁻¹ • p.rep ∈ ({v₁, v₂, v₃, v₄} : Set (Fin 4 → K)) := by
  obtain ⟨g, hg⟩ := exists_eq_or_eq_neg one_ne_zero c
  obtain ⟨m, hm⟩ := exists_eq_or_eq_neg hc c
  refine ⟨![g, 1, m, 0], ![g, 1, -m, 0], ![-g, 1, m, 0], ![-g, 1, -m, 0], fun p hp h3 => ?_⟩
  have h1 : p.rep 1 ≠ 0 := fun h1 => p.rep_ne_zero (eq_zero_of_eqs hc hp h3 (by simp [h1]))
  refine ⟨h1, ?_⟩
  set w := (p.rep 1)⁻¹ • p.rep with hw
  obtain ⟨E0, E1⟩ := eqs_of_forall hp hw
  have w1 : w 1 = 1 := by simp [hw, h1]
  have w3 : w 3 = 0 := by simp [hw, h3]
  rw [w1, w3] at E0
  rw [w3] at E1
  rw [show w = ![w 0, 1, w 2, 0] from funext fun j => by fin_cases j <;> simp [w1, w3]]
  rcases hg (w 0) (by linear_combination E0) with h | h <;>
    rcases hm (w 2) (by linear_combination E0 - E1) with h' | h' <;> simp [h, h']

/-- **At most $12$ boundary points, for $q$ odd.** Let $K$ be a field and $c \ne 0$. The set of
points $(x_1 : y_1 : y_2 : z)$ of $\mathbb{P}^3(K)$ that lie on both quadrics
`PoonenCurve.quadricsOdd c a` and on one of the hyperplanes $y_1 = 0$, $y_2 = 0$, $z = 0$ has
extended cardinality (`Set.encard`) at most $12$: it is finite, with at most $12$ elements.

The proof bounds each hyperplane separately: on $y_1 = 0$ and on $y_2 = 0$ a point has $z \ne 0$
and $x_1/z$ has at most two possible values, each leaving at most two for the remaining
coordinate; on $z = 0$ a point is $(\gamma : 1 : \pm 1 : 0)$ with $\gamma^2 = c$. The theorem states
only the bound for the union, in $\mathbb{P}^3(K)$. Poonen's set $S$ below lies on the
normalization of the projective closure of $X$, over $\overline{\mathbb{F}}_q$, in the inverse
images of these hyperplanes; this theorem does not state that correspondence.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"$X = \overline{X}' - S$ for some finite subscheme with at most 12 geometric points, contained in
the inverse images of three hyperplanes: $y_1 = 0$, $y_2 = 0$, and the one at infinity." -/
theorem encard_boundary_le_twelve {c : K} (hc : c ≠ 0) (a : K) :
    {p : Projectivization K (Fin 4 → K) | (∀ i, eval p.rep (quadricsOdd c a i) = 0) ∧
      p.rep 1 * p.rep 2 * p.rep 3 = 0}.encard ≤ 12 := by
  refine Set.encard_le_coe_iff_finite_ncard_le.2 ?_
  set S : Fin 4 → Set (Projectivization K (Fin 4 → K)) :=
    fun j => {p | (∀ i, eval p.rep (quadricsOdd c a i) = 0) ∧ p.rep j = 0}
  obtain ⟨_, _, _, _, h₁⟩ := boundary_y₁ hc a
  obtain ⟨_, _, _, _, h₂⟩ := boundary_y₂ hc a
  obtain ⟨_, _, _, _, h₃⟩ := boundary_z hc a
  obtain ⟨f₁, e₁⟩ := finite_and_ncard_le_four (s := S 1) 3 fun p hp => h₁ p hp.1 hp.2
  obtain ⟨f₂, e₂⟩ := finite_and_ncard_le_four (s := S 2) 3 fun p hp => h₂ p hp.1 hp.2
  obtain ⟨f₃, e₃⟩ := finite_and_ncard_le_four (s := S 3) 1 fun p hp => h₃ p hp.1 hp.2
  have hsub : {p : Projectivization K (Fin 4 → K) | (∀ i, eval p.rep (quadricsOdd c a i) = 0) ∧
      p.rep 1 * p.rep 2 * p.rep 3 = 0} ⊆ S 1 ∪ S 2 ∪ S 3 := by
    rintro p ⟨hp, h0⟩
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl ((mul_eq_zero.1 h0).imp (⟨hp, ·⟩) (⟨hp, ·⟩))
    · exact Or.inr ⟨hp, h0⟩
  refine ⟨((f₁.union f₂).union f₃).subset hsub, ?_⟩
  calc _ ≤ (S 1 ∪ S 2 ∪ S 3).ncard := Set.ncard_le_ncard hsub ((f₁.union f₂).union f₃)
    _ ≤ (S 1).ncard + (S 2).ncard + (S 3).ncard :=
        (Set.ncard_union_le _ _).trans (add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 12 := by omega

end PoonenCurve

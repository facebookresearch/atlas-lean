/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.AffineUniqueness
public import Domains.Economics.Preference.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected utility with closed mixture contours

Oyama's form of the expected-utility theorem for finitely many prizes. A relation `R` on
lotteries `StdSimplex ℝ X` (`R p q` reads `p ≿ q`) has *closed mixture contours* (continuity,
Definition 5.1) if for all lotteries `p q r` the weight sets
`{α ∈ [0, 1] | α p + (1 - α) q ≿ r}` and `{α ∈ [0, 1] | r ≿ α p + (1 - α) q}` are closed. Both
sets lie in the closed interval `[0, 1]`, so being closed in `ℝ` is the same as being closed in
`[0, 1]`.

Independence (Definition 5.2) is Atlas's `SatisfiesIndependence`, stated for weights in
`(0, 1]`. The weight `1` adds nothing (`satisfiesIndependence_iff_lt_one`); the weight `0`
must stay excluded, since independence at weight `0` forces every two lotteries to be
indifferent (`forall_of_independence_zero`).

Closed mixture contours give the Archimedean property of `exists_isExpectedUtilityRepresentation`
from completeness alone: for `p ≻ q ≻ r`, the endpoint weight `1` lies outside the closed set
`{α | q ≿ α p + (1 - α) r}` and the endpoint `0` outside `{α | α p + (1 - α) r ≿ q}`, so
open neighbourhoods of the endpoints supply the two weights. Conversely an expected-utility
representation makes `R` complete and transitive, independent, and gives closed contours because
expected utility is affine in the mixing weight.

A strict comparison between two lotteries pins the representation down: two representations
agreeing on the expected utilities of a strictly ranked pair coincide, and the positive affine
transformation relating two representations is unique, with slope and intercept computed from
that pair.

## Main definitions

* `upperMixtureContour`, `lowerMixtureContour`: the weight sets of Definition 5.1.
* `SatisfiesMixtureContinuity`: all mixture contours are closed.
* `MathlibExt.Economics.Preference.ofExpectedUtility`: the preference induced by a Bernoulli
  utility.

## Main results

* `satisfiesArchimedean_of_mixtureContinuity`: closed contours imply the Archimedean property.
* `exists_isExpectedUtilityRepresentation_iff`: Proposition 5.1 for a relation on lotteries.
* `MathlibExt.Economics.Preference.exists_isExpectedUtilityRepresentation_iff`: Proposition 5.1
  for a bundled preference on lotteries.
* `IsExpectedUtilityRepresentation.existsUnique_pos_affine`,
  `IsExpectedUtilityRepresentation.eq_of_strictPref`: identification of the representation.

## References

* D. Oyama, *Microeconomics I, 5. Choice under Uncertainty*, lecture slides, University of Tokyo
  (May 22, 2025): Definitions 5.1 (continuity) and 5.2 (independence), Proposition 5.1.
-/

namespace MathlibExt.Economics.ExpectedUtility

open Convexity Filter Topology

variable {X : Type*}

/-- The upper mixture contour `{α ∈ [0, 1] | α p + (1 - α) q ≿ r}` (Oyama, Definition 5.1). -/
def upperMixtureContour (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop)
    (p q r : StdSimplex ℝ X) : Set ℝ :=
  {α | ∃ (h0 : 0 ≤ α) (h1 : α ≤ 1), R (mix α h0 h1 p q) r}

/-- The lower mixture contour `{α ∈ [0, 1] | r ≿ α p + (1 - α) q}` (Oyama, Definition 5.1). -/
def lowerMixtureContour (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop)
    (p q r : StdSimplex ℝ X) : Set ℝ :=
  {α | ∃ (h0 : 0 ≤ α) (h1 : α ≤ 1), R r (mix α h0 h1 p q)}

/-- Continuity of a relation on lotteries (Oyama, Definition 5.1): for all lotteries `p q r`
the upper and lower mixture contours, sets of weights in `[0, 1]`, are closed. -/
def SatisfiesMixtureContinuity (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop) : Prop :=
  ∀ p q r : StdSimplex ℝ X,
    IsClosed (upperMixtureContour R p q r) ∧ IsClosed (lowerMixtureContour R p q r)

/-- Membership in the upper mixture contour, for a weight known to lie in `[0, 1]`. -/
theorem mem_upperMixtureContour_iff {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop}
    {p q r : StdSimplex ℝ X} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α ∈ upperMixtureContour R p q r ↔ R (mix α h0 h1 p q) r :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨h0, h1, h⟩⟩

/-- Membership in the lower mixture contour, for a weight known to lie in `[0, 1]`. -/
theorem mem_lowerMixtureContour_iff {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop}
    {p q r : StdSimplex ℝ X} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α ∈ lowerMixtureContour R p q r ↔ R r (mix α h0 h1 p q) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨h0, h1, h⟩⟩

/-- The upper mixture contour consists of weights in `[0, 1]`. -/
theorem upperMixtureContour_subset_Icc (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop)
    (p q r : StdSimplex ℝ X) : upperMixtureContour R p q r ⊆ Set.Icc 0 1 :=
  fun _ ⟨h0, h1, _⟩ => ⟨h0, h1⟩

/-- The lower mixture contour consists of weights in `[0, 1]`. -/
theorem lowerMixtureContour_subset_Icc (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop)
    (p q r : StdSimplex ℝ X) : lowerMixtureContour R p q r ⊆ Set.Icc 0 1 :=
  fun _ ⟨h0, h1, _⟩ => ⟨h0, h1⟩

/-! ### The endpoints of independence -/

/-- The weight `1` adds nothing to independence: `SatisfiesIndependence` (weights in `(0, 1]`)
is equivalent to Oyama's Definition 5.2 with weights in the open interval `(0, 1)`, because
`1 p + 0 r = p`. -/
theorem satisfiesIndependence_iff_lt_one {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop} :
    SatisfiesIndependence R ↔
      ∀ (p q r : StdSimplex ℝ X) (α : ℝ) (h0 : 0 < α) (h1 : α < 1),
        R p q ↔ R (mix α h0.le h1.le p r) (mix α h0.le h1.le q r) := by
  refine ⟨fun h p q r α h0 h1 => h p q r α h0 h1.le, fun h p q r α h0 h1 => ?_⟩
  rcases h1.lt_or_eq with h1' | rfl
  · exact h p q r α h0 h1'
  · rw [mix_one, mix_one]

/-- Comparisons are not reflected at weight `0`: both zero-weight mixtures with `r` are `r`.
For a reflexive relation, requiring the independence equivalence at weight `0` as well forces
every lottery to be weakly preferred to every other, so independence is stated for positive
weights only. -/
theorem forall_of_independence_zero {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop}
    (hrefl : ∀ p, R p p)
    (h : ∀ p q r : StdSimplex ℝ X,
      R p q ↔ R (mix 0 le_rfl zero_le_one p r) (mix 0 le_rfl zero_le_one q r)) :
    ∀ p q, R p q := by
  intro p q
  rw [h p q p, mix_zero, mix_zero]
  exact hrefl p

/-! ### From closed contours to the Archimedean property -/

/-- Closed mixture contours imply the Archimedean property, using completeness only. For
`p ≻ q ≻ r`, weights near `1` lie outside the closed set `{α | q ≿ α p + (1 - α) r}`, which
misses `1`, and weights near `0` lie outside the closed set `{α | α p + (1 - α) r ≿ q}`, which
misses `0`. -/
theorem satisfiesArchimedean_of_mixtureContinuity
    {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop}
    (hcomplete : ∀ p q, R p q ∨ R q p) (hC : SatisfiesMixtureContinuity R) :
    SatisfiesArchimedean R := by
  intro p q r hpq hqr
  have h1 : (1 : ℝ) ∉ lowerMixtureContour R p r q := by
    rintro ⟨_, _, h⟩
    rw [mix_one] at h
    exact hpq.2 h
  have h0 : (0 : ℝ) ∉ upperMixtureContour R p r q := by
    rintro ⟨_, _, h⟩
    rw [mix_zero] at h
    exact hqr.2 h
  obtain ⟨α, hαL, hα0, hα1⟩ :
      ∃ α, α ∉ lowerMixtureContour R p r q ∧ 0 < α ∧ α < 1 := by
    have e1 : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∉ lowerMixtureContour R p r q :=
      mem_nhdsWithin_of_mem_nhds ((hC p r q).2.isOpen_compl.mem_nhds h1)
    have e2 : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨α, hα, hα'⟩ := (e1.and e2).exists
    exact ⟨α, hα, hα'.1, hα'.2⟩
  obtain ⟨β, hβU, hβ0, hβ1⟩ :
      ∃ β, β ∉ upperMixtureContour R p r q ∧ 0 < β ∧ β < 1 := by
    have e1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∉ upperMixtureContour R p r q :=
      mem_nhdsWithin_of_mem_nhds ((hC p r q).1.isOpen_compl.mem_nhds h0)
    have e2 : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨β, hβ, hβ'⟩ := (e1.and e2).exists
    exact ⟨β, hβ, hβ'.1, hβ'.2⟩
  refine ⟨α, β, hα0, hα1, hβ0, hβ1, ?_, ?_⟩
  · have hn : ¬ R q (mix α hα0.le hα1.le p r) := fun h => hαL ⟨_, _, h⟩
    exact ⟨(hcomplete _ _).resolve_right hn, hn⟩
  · have hn : ¬ R (mix β hβ0.le hβ1.le p r) q := fun h => hβU ⟨_, _, h⟩
    exact ⟨(hcomplete _ _).resolve_left hn, hn⟩

/-! ### Consequences of an expected-utility representation -/

section Representation

variable [Fintype X] {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop} {u : X → ℝ}

/-- A relation with an expected-utility representation is complete and transitive. -/
theorem IsExpectedUtilityRepresentation.isPreferenceRelation
    (hu : IsExpectedUtilityRepresentation R u) : IsPreferenceRelation R := by
  refine ⟨fun p q => ?_, fun p q r hpq hqr => ?_⟩
  · rw [hu p q, hu q p]
    exact le_total _ _
  · rw [hu] at hpq hqr ⊢
    exact hqr.trans hpq

/-- A relation with an expected-utility representation satisfies independence: expected
utility is affine in the mixing weight, and a positive weight cancels. -/
theorem IsExpectedUtilityRepresentation.satisfiesIndependence
    (hu : IsExpectedUtilityRepresentation R u) : SatisfiesIndependence R := by
  intro p q r α h0 h1
  rw [hu, hu, expectedUtility_mix, expectedUtility_mix, add_le_add_iff_right,
    mul_le_mul_iff_of_pos_left h0]

/-- Under an expected-utility representation, the upper mixture contour is the set of weights
`α ∈ [0, 1]` with `E_r[u] ≤ α E_p[u] + (1 - α) E_q[u]`. -/
theorem IsExpectedUtilityRepresentation.upperMixtureContour_eq
    (hu : IsExpectedUtilityRepresentation R u) (p q r : StdSimplex ℝ X) :
    upperMixtureContour R p q r = Set.Icc 0 1 ∩
      {α | expectedUtility u r ≤ α * expectedUtility u p + (1 - α) * expectedUtility u q} := by
  ext α
  constructor
  · rintro ⟨h0, h1, h⟩
    rw [hu, expectedUtility_mix] at h
    exact ⟨⟨h0, h1⟩, h⟩
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨h0, h1, ?_⟩
    rw [hu, expectedUtility_mix]
    exact h

/-- Under an expected-utility representation, the lower mixture contour is the set of weights
`α ∈ [0, 1]` with `α E_p[u] + (1 - α) E_q[u] ≤ E_r[u]`. -/
theorem IsExpectedUtilityRepresentation.lowerMixtureContour_eq
    (hu : IsExpectedUtilityRepresentation R u) (p q r : StdSimplex ℝ X) :
    lowerMixtureContour R p q r = Set.Icc 0 1 ∩
      {α | α * expectedUtility u p + (1 - α) * expectedUtility u q ≤ expectedUtility u r} := by
  ext α
  constructor
  · rintro ⟨h0, h1, h⟩
    rw [hu, expectedUtility_mix] at h
    exact ⟨⟨h0, h1⟩, h⟩
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨h0, h1, ?_⟩
    rw [hu, expectedUtility_mix]
    exact h

/-- A relation with an expected-utility representation has closed mixture contours. -/
theorem IsExpectedUtilityRepresentation.satisfiesMixtureContinuity
    (hu : IsExpectedUtilityRepresentation R u) : SatisfiesMixtureContinuity R := by
  intro p q r
  rw [hu.upperMixtureContour_eq, hu.lowerMixtureContour_eq]
  exact ⟨isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop)),
    isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)⟩

end Representation

/-! ### Proposition 5.1 -/

/-- **Expected-utility theorem with closed mixture contours** (Oyama, Proposition 5.1), for a
relation on lotteries over a finite prize type: it has an expected-utility representation if
and only if it is complete and transitive, satisfies independence, and has closed mixture
contours. -/
theorem exists_isExpectedUtilityRepresentation_iff [Fintype X]
    {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop} :
    (∃ u : X → ℝ, IsExpectedUtilityRepresentation R u) ↔
      IsPreferenceRelation R ∧ SatisfiesIndependence R ∧ SatisfiesMixtureContinuity R := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨hu.isPreferenceRelation, hu.satisfiesIndependence, hu.satisfiesMixtureContinuity⟩
  · rintro ⟨hR, hI, hC⟩
    exact exists_isExpectedUtilityRepresentation hR hI
      (satisfiesArchimedean_of_mixtureContinuity hR.1 hC)

/-! ### Identification from a strict comparison -/

section Identification

variable [Fintype X] {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop} {u v : X → ℝ}

private theorem expectedUtility_mul_add (a b : ℝ) (u : X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (fun x => a * u x + b) p = a * expectedUtility u p + b := by
  unfold expectedUtility
  calc ∑ x, p.weights x * (a * u x + b)
      = (∑ x, a * (p.weights x * u x)) + ∑ x, p.weights x * b := by
        simp only [mul_add, mul_left_comm (p.weights _) a, Finset.sum_add_distrib]
    _ = a * (∑ x, p.weights x * u x) + b := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, p.total_of_fintype, one_mul]

/-- Under an expected-utility representation, strict preference is a strict inequality of
expected utilities. -/
theorem IsExpectedUtilityRepresentation.strictPref_iff
    (hu : IsExpectedUtilityRepresentation R u) (p q : StdSimplex ℝ X) :
    StrictPref R p q ↔ expectedUtility u q < expectedUtility u p := by
  rw [StrictPref, hu p q, hu q p, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Under a strict comparison `p ≻ q`, the slope and intercept of any affine expression
`v = a u + b` of a utility through a representation `u` are determined by the expected
utilities of `p` and `q`. -/
theorem IsExpectedUtilityRepresentation.affine_coeffs_eq
    (hu : IsExpectedUtilityRepresentation R u) {p q : StdSimplex ℝ X} (hpq : StrictPref R p q)
    {a b : ℝ} (hv : ∀ x, v x = a * u x + b) :
    a = (expectedUtility v p - expectedUtility v q) /
        (expectedUtility u p - expectedUtility u q) ∧
      b = expectedUtility v q - a * expectedUtility u q := by
  have hlt := (hu.strictPref_iff p q).1 hpq
  have hne : expectedUtility u p - expectedUtility u q ≠ 0 := sub_ne_zero.2 hlt.ne'
  have hfun : v = fun x => a * u x + b := funext hv
  have hvp : expectedUtility v p = a * expectedUtility u p + b := by
    rw [hfun, expectedUtility_mul_add]
  have hvq : expectedUtility v q = a * expectedUtility u q + b := by
    rw [hfun, expectedUtility_mul_add]
  constructor
  · rw [hvp, hvq, eq_div_iff hne]
    ring
  · rw [hvq]
    ring

/-- **Identification of the affine transformation.** If `u` and `v` both represent `R` and some
lottery is strictly preferred to another, there is exactly one pair `(a, b)` with `a > 0` and
`v = a u + b`. Without a strict comparison uniqueness fails: every pair `(a, 0)` relates the
zero utility to itself. -/
theorem IsExpectedUtilityRepresentation.existsUnique_pos_affine
    (hu : IsExpectedUtilityRepresentation R u) (hv : IsExpectedUtilityRepresentation R v)
    {p q : StdSimplex ℝ X} (hpq : StrictPref R p q) :
    ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ ∀ x, v x = ab.1 * u x + ab.2 := by
  obtain ⟨a, b, ha, hab⟩ := hu.exists_pos_affine hv
  refine ⟨(a, b), ⟨ha, hab⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨-, hab'⟩
  obtain ⟨h1, h2⟩ := hu.affine_coeffs_eq hpq hab
  obtain ⟨h1', h2'⟩ := hu.affine_coeffs_eq hpq hab'
  simp only at h1' h2'
  have hA : a' = a := h1'.trans h1.symm
  refine Prod.ext hA ?_
  simp only
  rw [h2', h2, hA]

/-- **Normalized representations coincide.** Two expected-utility representations of `R` that
give the same expected utilities to a strictly ranked pair `p ≻ q` are equal. -/
theorem IsExpectedUtilityRepresentation.eq_of_strictPref
    (hu : IsExpectedUtilityRepresentation R u) (hv : IsExpectedUtilityRepresentation R v)
    {p q : StdSimplex ℝ X} (hpq : StrictPref R p q)
    (hp : expectedUtility v p = expectedUtility u p)
    (hq : expectedUtility v q = expectedUtility u q) : u = v := by
  obtain ⟨a, b, -, hab⟩ := hu.exists_pos_affine hv
  obtain ⟨h1, h2⟩ := hu.affine_coeffs_eq hpq hab
  have hlt := (hu.strictPref_iff p q).1 hpq
  have hne : expectedUtility u p - expectedUtility u q ≠ 0 := sub_ne_zero.2 hlt.ne'
  rw [hp, hq, div_self hne] at h1
  rw [hq, h1, one_mul, sub_self] at h2
  funext x
  rw [hab x, h1, h2, one_mul, add_zero]

end Identification

end MathlibExt.Economics.ExpectedUtility

/-! ### Bundled preferences on lotteries -/

namespace MathlibExt.Economics.Preference

open Convexity MathlibExt.Economics.ExpectedUtility

variable {X : Type*}

/-- A bundled preference on lotteries is a complete transitive relation in the sense of
`ExpectedUtility.IsPreferenceRelation`. -/
theorem isPreferenceRelation (P : Preference (StdSimplex ℝ X)) : IsPreferenceRelation P.R :=
  ⟨P.complete, fun _ _ _ => P.trans⟩

/-- The preference on lotteries induced by a Bernoulli utility `u`: `p ≿ q` if and only if
`E_q[u] ≤ E_p[u]`. -/
def ofExpectedUtility [Fintype X] (u : X → ℝ) : Preference (StdSimplex ℝ X) where
  R p q := expectedUtility u q ≤ expectedUtility u p
  complete _ _ := le_total _ _
  trans hpq hqr := hqr.trans hpq

/-- `u` represents the preference it induces. -/
theorem isExpectedUtilityRepresentation_ofExpectedUtility [Fintype X] (u : X → ℝ) :
    IsExpectedUtilityRepresentation (ofExpectedUtility u).R u :=
  fun _ _ => Iff.rfl

/-- **Expected-utility theorem with closed mixture contours for a bundled preference** (Oyama,
Proposition 5.1): a complete transitive preference on lotteries over a finite prize type has an
expected-utility representation if and only if it satisfies independence and has closed mixture
contours. -/
theorem exists_isExpectedUtilityRepresentation_iff [Fintype X]
    (P : Preference (StdSimplex ℝ X)) :
    (∃ u : X → ℝ, IsExpectedUtilityRepresentation P.R u) ↔
      SatisfiesIndependence P.R ∧ SatisfiesMixtureContinuity P.R := by
  rw [ExpectedUtility.exists_isExpectedUtilityRepresentation_iff]
  exact and_iff_right P.isPreferenceRelation

end MathlibExt.Economics.Preference

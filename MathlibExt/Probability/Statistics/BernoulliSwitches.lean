/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.Statistics.Identifiability

/-!
# One light, two switches: what each record identifies

Two independent switches are on with probabilities `p` and `q` in `[0, 1]`. With `1` for on and
`0` for off, their values `(A, B)` have the product law `Ber(1, 0, p) ⊗ Ber(1, 0, q)` on `ℝ × ℝ`,
where `Ber(1, 0, r)` gives mass `r` to `1` and `1 - r` to `0`. A light shows the product
`Y = A * B`. Its law is the multiplicative convolution `Ber(1, 0, p) ∗ₘ Ber(1, 0, q)`, which is
`Ber(1, 0, p * q)`: it identifies the product `p * q` and neither factor. The law
`firstSwitchAndLightLaw (p, q)` of the first switch together with the light identifies `p`
everywhere and the pair `(p, q)` when `p > 0`. At `p = 0` it is the point mass at `(0, 0)` for
every `q`, so it does not identify `q`.

## Main definitions

* `firstSwitchAndLightLaw`: the law of the first switch and the light.

## Main results

* `bernoulliSwitches_identification`: what the light, and the first switch with the light,
  identify.

## Implementation notes

The switches are modelled through their joint law. Any independent pair of random variables with
these Bernoulli laws has the product law as joint law (`ProbabilityTheory.IndepFun.hasLaw_prod`),
and the law of their product is the multiplicative convolution
(`ProbabilityTheory.IndepFun.hasLaw_mul`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

namespace MathlibExt.Probability.Statistics

/-- **Law of the first switch and the light.** For $\theta = (p, q) \in [0, 1]^2$, the law on
$\mathbb{R}^2$ of $(A, AB)$ when $(A, B)$ has the product law
$\mathrm{Ber}(p) \otimes \mathrm{Ber}(q)$, where $\mathrm{Ber}(r) = r\,\delta_1 + (1 - r)\,\delta_0$
is the Bernoulli law on $\mathbb{R}$ with success probability $r$: the image of that product law
under $(a, b) \mapsto (a, ab)$.

Source: introduced here. -/
noncomputable def firstSwitchAndLightLaw (θ : I × I) : Measure (ℝ × ℝ) :=
  ((bernoulliMeasure (1 : ℝ) 0 θ.1).prod (bernoulliMeasure 1 0 θ.2)).map fun x => (x.1, x.1 * x.2)

-- The product of independent Bernoulli variables with success probabilities `p` and `q` is a
-- Bernoulli variable with success probability `p * q`.
private lemma bernoulliMeasure_mconv_bernoulliMeasure (p q : I) :
    bernoulliMeasure (1 : ℝ) 0 p ∗ₘ bernoulliMeasure 1 0 q = bernoulliMeasure 1 0 (p * q) := by
  have h0 : Measure.dirac (0 : ℝ) ∗ₘ bernoulliMeasure 1 0 q = Measure.dirac 0 := by
    rw [Measure.dirac_mconv]
    simp
  have hmul : toNNReal (p * q) = toNNReal p * toNNReal q := by ext; simp
  have hsymm : toNNReal (σ (p * q)) = toNNReal p * toNNReal (σ q) + toNNReal (σ p) := by
    ext; simp; ring
  rw [bernoulliMeasure_def (1 : ℝ) 0 p, Measure.add_mconv, ENNReal.smul_def, ENNReal.smul_def,
    Measure.mconv_smul_left, Measure.mconv_smul_left, Measure.dirac_one_mconv, h0,
    bernoulliMeasure_def (1 : ℝ) 0 (p * q), hmul, hsymm, bernoulliMeasure_def (1 : ℝ) 0 q]
  rw [← ENNReal.smul_def, ← ENNReal.smul_def, smul_add, smul_smul, smul_smul, add_assoc, add_smul]

-- A Bernoulli law on `{0, 1}` determines its success probability.
private lemma bernoulliMeasure_one_zero_injective :
    Function.Injective (bernoulliMeasure (1 : ℝ) 0) := by
  intro r r' h
  have h1 := congrArg (fun μ : Measure ℝ => μ.real {1}) h
  simp only [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton (1 : ℝ))
    (Set.mem_singleton 1) (by norm_num : (0 : ℝ) ∉ ({1} : Set ℝ))] at h1
  exact Subtype.ext h1

private lemma measurable_firstSwitchAndLight :
    Measurable fun x : ℝ × ℝ => (x.1, x.1 * x.2) := by
  fun_prop

-- The first switch is on with probability `p`.
private lemma firstSwitchAndLightLaw_real_fst (θ : I × I) :
    (firstSwitchAndLightLaw θ).real ({1} ×ˢ Set.univ) = θ.1 := by
  have hpre : (fun x : ℝ × ℝ => (x.1, x.1 * x.2)) ⁻¹' ({1} ×ˢ Set.univ) = {1} ×ˢ Set.univ := by
    ext x
    simp
  rw [firstSwitchAndLightLaw, map_measureReal_apply measurable_firstSwitchAndLight
    ((measurableSet_singleton 1).prod MeasurableSet.univ), hpre, measureReal_prod_prod,
    probReal_univ, mul_one, bernoulliMeasure_real_apply_of_mem_of_notMem _
    (measurableSet_singleton (1 : ℝ)) (Set.mem_singleton 1) (by norm_num)]

-- The first switch and the light are both on with probability `p * q`.
private lemma firstSwitchAndLightLaw_real_one_one (θ : I × I) :
    (firstSwitchAndLightLaw θ).real {(1, 1)} = θ.1 * θ.2 := by
  have hpre : (fun x : ℝ × ℝ => (x.1, x.1 * x.2)) ⁻¹' {(1, 1)} = {1} ×ˢ {1} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by simpa using h⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [firstSwitchAndLightLaw, map_measureReal_apply measurable_firstSwitchAndLight
    (measurableSet_singleton _), hpre, measureReal_prod_prod]
  simp only [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton (1 : ℝ))
    (Set.mem_singleton 1) (by norm_num : (0 : ℝ) ∉ ({1} : Set ℝ))]

/-- **What the light and the first switch identify.** For $p, q \in [0, 1]$, model two
independent switches by the product law $\mu_{p,q} = \mathrm{Ber}(p) \otimes \mathrm{Ber}(q)$ of
their values $(A, B)$ in $\{0, 1\}^2 \subset \mathbb{R}^2$, where
$\mathrm{Ber}(r) = r\,\delta_1 + (1 - r)\,\delta_0$ is the Bernoulli law with success probability
$r$. Let $L_{p,q}$ be the law of the light $Y = AB$, the image of $\mu_{p,q}$ under
$(a, b) \mapsto ab$ (the multiplicative convolution of the two Bernoulli laws), and let $R_{p,q}$
be the law of the record $(A, Y)$, the image of $\mu_{p,q}$ under $(a, b) \mapsto (a, ab)$. A real
function $\tau$ of the pair is identified by a family of laws $(P_{p,q})$ when
$P_{p,q} = P_{p',q'}$ implies $\tau(p, q) = \tau(p', q')$. Then:

- for all pairs $(p, q)$ and $(p', q')$ in $[0, 1]^2$, $L_{p,q} = L_{p',q'}$ if and only if
  $pq = p'q'$;
- the family $L$ identifies $pq$, but it identifies neither $p$ nor $q$;
- the family $R$ identifies $p$;
- for every pair $(p, q)$ with $p > 0$, every pair $(p', q')$ with $R_{p,q} = R_{p',q'}$ equals
  $(p, q)$;
- for every $q \in [0, 1]$, $R_{0,q}$ is the point mass at $(0, 0)$;
- the family $R$ does not identify $q$.

Source: derived here. -/
theorem bernoulliSwitches_identification :
    (∀ θ θ' : I × I,
        bernoulliMeasure (1 : ℝ) 0 θ.1 ∗ₘ bernoulliMeasure 1 0 θ.2 =
            bernoulliMeasure (1 : ℝ) 0 θ'.1 ∗ₘ bernoulliMeasure 1 0 θ'.2 ↔
          (θ.1 : ℝ) * θ.2 = θ'.1 * θ'.2) ∧
    IsIdentifiedBy (fun θ : I × I => bernoulliMeasure (1 : ℝ) 0 θ.1 ∗ₘ bernoulliMeasure 1 0 θ.2)
        (fun θ => (θ.1 : ℝ) * θ.2) ∧
      ¬ IsIdentifiedBy
        (fun θ : I × I => bernoulliMeasure (1 : ℝ) 0 θ.1 ∗ₘ bernoulliMeasure 1 0 θ.2)
        (fun θ => (θ.1 : ℝ)) ∧
      ¬ IsIdentifiedBy
        (fun θ : I × I => bernoulliMeasure (1 : ℝ) 0 θ.1 ∗ₘ bernoulliMeasure 1 0 θ.2)
        (fun θ => (θ.2 : ℝ)) ∧
    IsIdentifiedBy firstSwitchAndLightLaw (fun θ => (θ.1 : ℝ)) ∧
    (∀ θ θ' : I × I, 0 < (θ.1 : ℝ) →
      firstSwitchAndLightLaw θ = firstSwitchAndLightLaw θ' → θ' = θ) ∧
    (∀ q : I, firstSwitchAndLightLaw (0, q) = Measure.dirac (0, 0)) ∧
    ¬ IsIdentifiedBy firstSwitchAndLightLaw (fun θ => (θ.2 : ℝ)) := by
  have hL : ∀ θ θ' : I × I,
      bernoulliMeasure (1 : ℝ) 0 θ.1 ∗ₘ bernoulliMeasure 1 0 θ.2 =
          bernoulliMeasure (1 : ℝ) 0 θ'.1 ∗ₘ bernoulliMeasure 1 0 θ'.2 ↔
        (θ.1 : ℝ) * θ.2 = θ'.1 * θ'.2 := by
    intro θ θ'
    rw [bernoulliMeasure_mconv_bernoulliMeasure, bernoulliMeasure_mconv_bernoulliMeasure,
      bernoulliMeasure_one_zero_injective.eq_iff, ← Subtype.coe_inj, Set.Icc.coe_mul,
      Set.Icc.coe_mul]
  have hR0 : ∀ q : I, firstSwitchAndLightLaw (0, q) = Measure.dirac (0, 0) := by
    intro q
    rw [firstSwitchAndLightLaw, bernoulliMeasure_zero, Measure.dirac_prod,
      Measure.map_map measurable_firstSwitchAndLight measurable_prodMk_left]
    have hconst : ((fun x : ℝ × ℝ => (x.1, x.1 * x.2)) ∘ Prod.mk (0 : ℝ)) =
        fun _ => ((0 : ℝ), (0 : ℝ)) := by
      funext b
      simp
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  refine ⟨hL, fun θ θ' h => (hL θ θ').1 h, ?_, ?_, ?_, ?_, hR0, ?_⟩
  · exact not_isIdentifiedBy_of_eq_of_ne (θ := (0, 0)) (θ' := (1, 0))
      ((hL _ _).2 (by simp)) (by simp)
  · exact not_isIdentifiedBy_of_eq_of_ne (θ := (0, 0)) (θ' := (0, 1))
      ((hL _ _).2 (by simp)) (by simp)
  · intro θ θ' h
    change (θ.1 : ℝ) = θ'.1
    rw [← firstSwitchAndLightLaw_real_fst θ, ← firstSwitchAndLightLaw_real_fst θ', h]
  · intro θ θ' hp h
    have h1 : (θ.1 : ℝ) = θ'.1 := by
      rw [← firstSwitchAndLightLaw_real_fst θ, ← firstSwitchAndLightLaw_real_fst θ', h]
    have h2 : (θ.1 : ℝ) * θ.2 = θ'.1 * θ'.2 := by
      rw [← firstSwitchAndLightLaw_real_one_one θ, ← firstSwitchAndLightLaw_real_one_one θ', h]
    rw [← h1] at h2
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext (mul_left_cancel₀ hp.ne' h2).symm)
  · exact not_isIdentifiedBy_of_eq_of_ne (θ := (0, 0)) (θ' := (0, 1))
      ((hR0 0).trans (hR0 1).symm) (by simp)

end MathlibExt.Probability.Statistics

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.ShrinkingRegions
public import CSLibExt.MachineLearning.OptimisticOptimization.WeaklyLipschitz

/-!
# Regions of small suboptimality

For a tree of coverings whose regions shrink geometrically with constants `ν₁`, `ρ` and `ν₂` for a
dissimilarity `ℓ`, and a family of probability measures on `[0, 1]` whose mean-payoff function `f`
is weakly Lipschitz with respect to `ℓ`: if the suboptimality `f* - sup_{P_{h,i}} f` of a node
`(h, i)` is at most `c ν₁ ρ^h`, then every arm of its region is `max{2c, c + 1} ν₁ ρ^h`-optimal.
This is the lemma on the regions of small suboptimality in the analysis of hierarchical optimistic
optimization (HOO).

## Main statements

* `TreeOfCoverings.ShrinksGeometrically.sub_le_meanPayoff_of_suboptimality_le`: the bound
  `f* - max{2c, c + 1} ν₁ ρ^h ≤ f(y)` on the region of a node of suboptimality at most `c ν₁ ρ^h`.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.1, Lemma 3.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

namespace TreeOfCoverings

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {T : TreeOfCoverings X}
  {ℓ : Dissimilarity X} {ν₁ ρ ν₂ : ℝ}

/-- **Regions of small suboptimality.** Let $(P_{h,i})$ be a tree of coverings of a nonempty
measurable space $\mathcal X$ and $\ell$ a dissimilarity on $\mathcal X$ such that the regions
shrink geometrically with constants $\nu_1$, $\rho$ and $\nu_2$, and let $f$ be the mean-payoff
function of a family $(\nu_x)_{x \in \mathcal X}$ of probability measures on $[0, 1]$, weakly
Lipschitz with respect to $\ell$, with best mean payoff $f^* = \sup_{\mathcal X} f$. For a node
$(h, i)$, let $f^*_{h,i} = \sup_{P_{h,i}} f$ and let $\Delta_{h,i} = f^* - f^*_{h,i}$ be the
suboptimality of the node. If $\Delta_{h,i} \le c \nu_1 \rho^h$ for a real number $c$, then every
arm of $P_{h,i}$ is $\max\{2c, c + 1\} \nu_1 \rho^h$-optimal:

$$
f(y) \ge f^* - \max\{2c, c + 1\} \nu_1 \rho^h \quad \text{for every } y \in P_{h,i}.
$$

The source states the lemma for $c \ge 0$: "Under Assumptions A1 and A2, if the suboptimality factor
$\Delta_{h,i}$ of a region $P_{h,i}$ is bounded by $c \nu_1 \rho^h$ for some $c \geqslant 0$, then
all arms in $P_{h,i}$ are $\max\{2c, c + 1\} \nu_1 \rho^h$-optimal" (Lemma 3, p. 1668). It applies
the lemma with $c = 0$ in the proof of its Lemma 15 (p. 1679), and with $c = 2$ in the proof of its
Theorem 6 (p. 1682). This declaration takes every real $c$, an extension to $c < 0$. The source's
proof gives the bound for every real $c$: its last step,
$c \nu_1 \rho^h + \max\{c \nu_1 \rho^h, \nu_1 \rho^h\} = \max\{2c, c + 1\} \nu_1 \rho^h$, needs only
$\nu_1 \rho^h \ge 0$, which follows from condition 1 of geometrically shrinking regions at $x = y$,
as $\ell(y, y) = 0$. For $c < 0$ the hypothesis then gives $\Delta_{h,i} \le c \nu_1 \rho^h \le 0$.

As in `ShrinksGeometrically`, $\rho^h$ is the real power `ρ ^ (h : ℝ)`. For noisy evaluations, a
Markov kernel, the family is $x \mapsto \nu_x$, through the coercion of `NoisyEvaluations X`.

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Section 4.1, Lemma 3 and its proof (p. 1668); the proofs
of Lemma 15 (p. 1679) and Theorem 6 (p. 1682). -/
theorem ShrinksGeometrically.sub_le_meanPayoff_of_suboptimality_le
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) {ν : X → Measure I}
    [∀ x, IsProbabilityMeasure (ν x)] (hf : IsWeaklyLipschitz ν ℓ) {h : ℕ} {i : Fin (2 ^ h)}
    {c : ℝ}
    (hΔ : bestMeanPayoff ν - ⨆ x : T.region h i, meanPayoff ν x ≤ c * (ν₁ * ρ ^ (h : ℝ)))
    {y : X} (hy : y ∈ T.region h i) :
    bestMeanPayoff ν - max (2 * c) (c + 1) * (ν₁ * ρ ^ (h : ℝ)) ≤ meanPayoff ν y := by
  set r := ν₁ * ρ ^ (h : ℝ)
  set S := ⨆ x : T.region h i, meanPayoff ν x
  have hne : Nonempty (T.region h i) := (hT.region_nonempty h i).to_subtype
  -- The diameter bound gives `ℓ x y ≤ r` on the region, and so `0 ≤ r`.
  have hdiam : ∀ x ∈ T.region h i, ℓ x y ≤ r := fun x hx ↦ (hT h).1 i x hx y hy
  have hr : 0 ≤ r := (ℓ.apply_self y).symm.le.trans (hdiam y hy)
  have hbdd : BddAbove (Set.range fun x : T.region h i ↦ meanPayoff ν x) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact meanPayoff_le_one ν x⟩
  -- The source's argument, with an arm `x` of the region within `η` of the supremum `S`.
  have key : ∀ η > 0, bestMeanPayoff ν - meanPayoff ν y ≤ c * r + max (c * r) r + 2 * η := by
    intro η hη
    obtain ⟨⟨x, hx⟩, hxS⟩ := exists_lt_of_lt_ciSup (show S - η < S by linarith)
    have hw := hf x y
    have h₁ : bestMeanPayoff ν - meanPayoff ν x ≤ c * r + η := by
      simp only at hxS
      linarith
    have h₂ : max (bestMeanPayoff ν - meanPayoff ν x) (ℓ x y) ≤ max (c * r) r + η :=
      max_le (h₁.trans (by gcongr; exact le_max_left _ _))
        ((hdiam x hx).trans ((le_max_right _ _).trans (le_add_of_nonneg_right hη.le)))
    linarith
  have hmax : max (2 * c) (c + 1) * r = c * r + max (c * r) r := by
    rw [max_mul_of_nonneg _ _ hr, ← max_add_add_left]
    congr 1 <;> ring
  rw [hmax]
  have hle : bestMeanPayoff ν - meanPayoff ν y ≤ c * r + max (c * r) r :=
    le_of_forall_pos_le_add fun ε hε ↦ by
      have := key (ε / 2) (by positivity)
      linarith
  linarith

end TreeOfCoverings

end Cslib.MachineLearning.OptimisticOptimization

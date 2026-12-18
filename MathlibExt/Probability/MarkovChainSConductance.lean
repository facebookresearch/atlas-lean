/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Invariance
public import MathlibExt.Probability.MarkovChainConductance

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Ergodic flow, s-conductance and warm initial laws

Let `P` be a kernel on a measurable space `X` and `π` a measure on `X`.

* `ProbabilityTheory.Kernel.ergodicFlow P π A B` is the ergodic flow `∫⁻ x in A, P x B ∂π` from
  `A` to `B`.
* `ProbabilityTheory.Kernel.sConductance P π s` is the `s`-conductance: the infimum, over
  measurable sets `A` with `s < π A < 1 - s`, of the flow out of `A` divided by
  `min (π A) (π Aᶜ) - s`.
* `MeasureTheory.Measure.IsWarm μ₀ π M` says that `μ₀ A ≤ M * π A` for every measurable set `A`.

## Main results

* `ProbabilityTheory.Kernel.ergodicFlow_compl_eq_measure_sub_and_measure_sub_eq`: for a Markov
  kernel with an invariant measure `π` and a measurable set `A` with `π A < ∞`, the flow out of
  `A` is `π A` minus the flow from `A` to itself, which is also the flow into `A`. No
  reversibility is assumed.
* `ProbabilityTheory.Kernel.sConductance_eq_iInf_le_half`: for a Markov kernel with an invariant
  probability measure, the infimum defining the `s`-conductance may be restricted to the sets
  with `s < π A ≤ 1/2`, with denominator `π A - s`.
* `ProbabilityTheory.Kernel.sConductance_zero`: in the same setting, the `0`-conductance is the
  infimum of the flow out of `A` divided by `π A` over the measurable sets with
  `0 < π A ≤ 1/2`.
* `ProbabilityTheory.Kernel.sConductance_zero_eq_iInf_conductance`: for a Markov kernel with an
  invariant probability measure on a finite state space whose singletons are measurable, the
  `0`-conductance is the infimum of the set conductances
  `MathlibExt.Probability.MarkovChainConductance.conductance`, with weights the masses of
  singletons, over the sets of mass in `(0, 1/2]`.
* `MeasureTheory.Measure.isWarm_iff_absolutelyContinuous_and_eLpNorm_le`: when `μ₀` has a
  Lebesgue decomposition with respect to a σ-finite measure `π`, `μ₀` is `M`-warm with respect
  to `π` exactly when `μ₀ ≪ π` and the essential supremum of the Radon–Nikodym derivative of
  `μ₀` with respect to `π` is at most `M`.
* `MeasureTheory.Measure.IsWarm.one_le`: between probability measures, `M`-warmness forces
  `1 ≤ M`.

## Implementation notes

All quantities take values in `ℝ≥0∞`: the infimum of the empty family is `∞`, differences are
truncated at `0`, `a / 0 = ∞` for `a ≠ 0` and `0 / 0 = 0`. When `π` is a probability measure,
every denominator `min (π A) (π Aᶜ) - s` on the index set of `sConductance` is positive and
finite, so these conventions change none of its terms. The definitions take an arbitrary kernel,
arbitrary measures, and a cutoff `s` and a constant `M` in `[0, ∞]`; the usual setting (a Markov
kernel with an invariant probability measure, `s ∈ [0, 1/2)` and a real `M ≥ 1`) enters only as
hypotheses of the theorems that use it.

For measurable sets the ergodic flow is the mass of `A ×ˢ B` under `π ⊗ₘ P`
(`ProbabilityTheory.Kernel.ergodicFlow_eq_compProd`), and `ProbabilityTheory.Kernel.IsReversible`
is its symmetry (`ProbabilityTheory.Kernel.isReversible_iff_ergodicFlow_comm`); `IsWarm μ₀ π M`
is `μ₀ ≤ M • π` (`MeasureTheory.Measure.isWarm_iff_le_smul`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X : Type*} {mX : MeasurableSpace X}

/-- **Ergodic flow of a kernel.** Let $P$ be a kernel on a measurable space
$(\mathcal X, \mathcal B)$ and let $\pi$ be a measure on $\mathcal X$. For sets
$A, B \subseteq \mathcal X$, the ergodic flow from $A$ to $B$ is

$$
Q(A, B) = \int_A P(x, B) \, \pi(dx) \in [0, \infty],
$$

the integral of the $[0, \infty]$-valued function $x \mapsto P(x, B)$ with respect to the
restriction of $\pi$ to $A$ (a lower Lebesgue integral when that function is not measurable). The
flow out of $A$ is $Q(A, A^c)$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which defines the flow
$Q(A, A^c)$ out of a measurable set $A$ for a Markov transition kernel $P$ with invariant
probability measure $\pi$. -/
noncomputable def ergodicFlow (P : Kernel X X) (π : Measure X) (A B : Set X) : ℝ≥0∞ :=
  ∫⁻ x in A, P x B ∂π

/-- **s-conductance of a kernel.** Let $P$ be a kernel on a measurable space
$(\mathcal X, \mathcal B)$, let $\pi$ be a measure on $\mathcal X$, let $s \in [0, \infty]$ and
let $Q(A, A^c) = \int_A P(x, A^c) \, \pi(dx)$ be the ergodic flow out of a set $A$. The
$s$-conductance of $(P, \pi)$ is

$$
\Phi_s = \inf \left\{ \frac{Q(A, A^c)}{\min(\pi(A), \pi(A^c)) - s} : A \in \mathcal B, \;
s < \pi(A) < 1 - s \right\},
$$

computed in $[0, \infty]$: a difference $a - b$ with $b \ge a$ is read as $0$, $a / 0 = \infty$
for $a > 0$, $0 / 0 = 0$, and the infimum of the empty family is $\infty$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states it for a
Markov transition kernel $P$ with invariant probability measure $\pi$ and $s \in [0, 1/2)$. -/
noncomputable def sConductance (P : Kernel X X) (π : Measure X) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (A : Set X) (_ : MeasurableSet A ∧ s < π A ∧ π A < 1 - s),
    P.ergodicFlow π A Aᶜ / (min (π A) (π Aᶜ) - s)

variable {P : Kernel X X} {π : Measure X} {A : Set X}

-- For measurable sets, the ergodic flow from `A` to `B` is the mass of `A ×ˢ B` under the joint
-- law `π ⊗ₘ P` of a state and the next one.
theorem ergodicFlow_eq_compProd [SFinite π] [IsSFiniteKernel P] {B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : P.ergodicFlow π A B = (π ⊗ₘ P) (A ×ˢ B) :=
  (Measure.compProd_apply_prod hA hB).symm

-- Reversibility is the symmetry of the ergodic flow between measurable sets.
theorem isReversible_iff_ergodicFlow_comm :
    P.IsReversible π ↔ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      P.ergodicFlow π A B = P.ergodicFlow π B A :=
  Iff.rfl

-- For a Markov kernel, the flows from a measurable set `A` to `A` and to `Aᶜ` add up to `π A`.
theorem ergodicFlow_add_ergodicFlow_compl (P : Kernel X X) [IsMarkovKernel P] (π : Measure X)
    (hA : MeasurableSet A) :
    P.ergodicFlow π A A + P.ergodicFlow π A Aᶜ = π A := by
  rw [ergodicFlow, ergodicFlow, ← lintegral_add_left (P.measurable_coe hA)]
  simp_rw [measure_add_measure_compl hA, measure_univ]
  simp

-- For an invariant measure, the flows from `A` and from `Aᶜ` into a measurable set `A` add up
-- to `π A`.
theorem ergodicFlow_add_ergodicFlow_compl_left (hπ : P.Invariant π) (hA : MeasurableSet A) :
    P.ergodicFlow π A A + P.ergodicFlow π Aᶜ A = π A := by
  rw [ergodicFlow, ergodicFlow, lintegral_add_compl _ hA]
  conv_rhs => rw [← hπ.def]
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]

/-- **Flow out of a set equals flow into it.** Let $P$ be a Markov kernel on a measurable space
$(\mathcal X, \mathcal B)$ with an invariant measure $\pi$, that is,
$\int P(x, B) \, \pi(dx) = \pi(B)$ for every $B \in \mathcal B$; let
$Q(A, B) = \int_A P(x, B) \, \pi(dx)$, and let $A \in \mathcal B$ have $\pi(A) < \infty$. Then

$$
Q(A, A^c) = \pi(A) - Q(A, A) = Q(A^c, A).
$$

No reversibility is assumed.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states it for an
invariant probability measure $\pi$. -/
theorem ergodicFlow_compl_eq_measure_sub_and_measure_sub_eq [IsMarkovKernel P]
    (hπ : P.Invariant π) (hA : MeasurableSet A) (hπA : π A ≠ ∞) :
    P.ergodicFlow π A Aᶜ = π A - P.ergodicFlow π A A ∧
      π A - P.ergodicFlow π A A = P.ergodicFlow π Aᶜ A := by
  have hflow : P.ergodicFlow π A A ≠ ∞ := by
    refine ne_top_of_le_ne_top hπA ?_
    rw [← ergodicFlow_add_ergodicFlow_compl P π hA]
    exact le_self_add
  refine ⟨ENNReal.eq_sub_of_add_eq hflow ?_, (ENNReal.eq_sub_of_add_eq hflow ?_).symm⟩
  · rw [add_comm, ergodicFlow_add_ergodicFlow_compl P π hA]
  · rw [add_comm, ergodicFlow_add_ergodicFlow_compl_left hπ hA]

-- For a Markov kernel with an invariant measure, the flow out of a measurable set of finite mass
-- equals the flow into it.
theorem ergodicFlow_compl_comm [IsMarkovKernel P] (hπ : P.Invariant π) (hA : MeasurableSet A)
    (hπA : π A ≠ ∞) : P.ergodicFlow π A Aᶜ = P.ergodicFlow π Aᶜ A :=
  (ergodicFlow_compl_eq_measure_sub_and_measure_sub_eq hπ hA hπA).1.trans
    (ergodicFlow_compl_eq_measure_sub_and_measure_sub_eq hπ hA hπA).2

/-- **s-conductance over sets of mass at most one half.** Let $P$ be a Markov kernel on a
measurable space $(\mathcal X, \mathcal B)$ with an invariant probability measure $\pi$, let
$Q(A, A^c) = \int_A P(x, A^c) \, \pi(dx)$ and let $s \in [0, \infty]$. The $s$-conductance
$\Phi_s$, the infimum of $Q(A, A^c) / (\min(\pi(A), \pi(A^c)) - s)$ over the sets
$A \in \mathcal B$ with $s < \pi(A) < 1 - s$, equals

$$
\inf \left\{ \frac{Q(A, A^c)}{\pi(A) - s} : A \in \mathcal B, \; s < \pi(A) \le 1/2 \right\},
$$

both computed in $[0, \infty]$, where the infimum of the empty family is $\infty$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states it for
$s \in [0, 1/2)$. -/
theorem sConductance_eq_iInf_le_half [IsMarkovKernel P] [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (s : ℝ≥0∞) :
    P.sConductance π s =
      ⨅ (A : Set X) (_ : MeasurableSet A ∧ s < π A ∧ π A ≤ 2⁻¹),
        P.ergodicFlow π A Aᶜ / (π A - s) := by
  -- On sets of mass at most `1/2` the two families have the same terms.
  have hmin {A : Set X} (hA : MeasurableSet A) (h : π A ≤ 2⁻¹) : min (π A) (π Aᶜ) = π A := by
    refine min_eq_left (h.trans ?_)
    rw [prob_compl_eq_one_sub hA, ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left h 1
  apply le_antisymm
  · refine le_iInf₂ fun A ⟨hA, hsA, hA2⟩ => ?_
    have hlt : π A < 1 - s := by
      refine lt_tsub_iff_right.mpr ?_
      calc π A + s < π A + π A := ENNReal.add_lt_add_left (measure_ne_top π A) hsA
        _ ≤ 2⁻¹ + 2⁻¹ := add_le_add hA2 hA2
        _ = 1 := ENNReal.inv_two_add_inv_two
    exact (iInf₂_le A ⟨hA, hsA, hlt⟩).trans_eq (by rw [hmin hA hA2])
  · refine le_iInf₂ fun A ⟨hA, hsA, hA1⟩ => ?_
    by_cases hA2 : π A ≤ 2⁻¹
    · exact (iInf₂_le A ⟨hA, hsA, hA2⟩).trans_eq (by rw [hmin hA hA2])
    -- A set of mass above `1/2` has the same term as its complement.
    have hc2 : π Aᶜ < 2⁻¹ := by
      rw [prob_compl_eq_one_sub hA, ENNReal.sub_lt_iff_lt_right (measure_ne_top π A) prob_le_one,
        ← ENNReal.inv_two_add_inv_two]
      exact ENNReal.add_lt_add_left (by simp) (not_le.mp hA2)
    have hsc : s < π Aᶜ := by
      rw [prob_compl_eq_one_sub hA]
      exact lt_tsub_iff_right.mpr (add_comm (π A) s ▸ lt_tsub_iff_right.mp hA1)
    have hminc : min (π A) (π Aᶜ) = π Aᶜ := min_eq_right (hc2.trans (not_le.mp hA2)).le
    calc ⨅ (B : Set X) (_ : MeasurableSet B ∧ s < π B ∧ π B ≤ 2⁻¹),
          P.ergodicFlow π B Bᶜ / (π B - s)
        ≤ P.ergodicFlow π Aᶜ Aᶜᶜ / (π Aᶜ - s) := iInf₂_le Aᶜ ⟨hA.compl, hsc, hc2.le⟩
      _ = P.ergodicFlow π A Aᶜ / (min (π A) (π Aᶜ) - s) := by
        rw [compl_compl, hminc, ergodicFlow_compl_comm hπ hA (measure_ne_top π A)]

/-- **The s-conductance at s = 0.** Let $P$ be a Markov kernel on a measurable space
$(\mathcal X, \mathcal B)$ with an invariant probability measure $\pi$ and let
$Q(A, A^c) = \int_A P(x, A^c) \, \pi(dx)$. The $s$-conductance at $s = 0$ is

$$
\Phi_0 = \inf \left\{ \frac{Q(A, A^c)}{\pi(A)} : A \in \mathcal B, \; 0 < \pi(A) \le 1/2
\right\},
$$

the infimum, over the measurable sets $A$ of mass in $(0, 1/2]$, of the flow out of $A$ divided by
the mass of $A$, computed in $[0, \infty]$, where the infimum of the empty family is $\infty$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states that
$\Phi_0$ recovers the ordinary conductance. -/
theorem sConductance_zero [IsMarkovKernel P] [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    P.sConductance π 0 =
      ⨅ (A : Set X) (_ : MeasurableSet A ∧ 0 < π A ∧ π A ≤ 2⁻¹),
        P.ergodicFlow π A Aᶜ / π A := by
  simp only [sConductance_eq_iInf_le_half hπ, tsub_zero]

section Finite

open MathlibExt.Probability.MarkovChainConductance

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

-- With the masses of singletons as weights, the set conductance of a finset of positive mass is
-- the flow out of it divided by its mass.
private lemma ofReal_conductance_eq (P : Kernel α α) [IsMarkovKernel P] (π : Measure α)
    [IsFiniteMeasure π] (S : Finset α) (hS : π S ≠ 0) :
    ENNReal.ofReal (conductance (fun x y => (P x {y}).toReal) (fun x => (π {x}).toReal) S) =
      P.ergodicFlow π S (S : Set α)ᶜ / π S := by
  have hflow : P.ergodicFlow π S (S : Set α)ᶜ ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top π S) ?_
    rw [← ergodicFlow_add_ergodicFlow_compl P π S.measurableSet]
    exact le_add_self
  have hnum : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (π {x}).toReal * (P x {y}).toReal =
      (P.ergodicFlow π S (S : Set α)ᶜ).toReal := by
    rw [ergodicFlow, lintegral_finset, ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun y _ => measure_ne_top _ _,
      sum_measure_singleton, Finset.coe_sdiff, Finset.coe_univ, ← compl_eq_univ_sdiff,
      ENNReal.toReal_mul, mul_comm]
  have hden : ∑ x ∈ S, (π {x}).toReal = (π S).toReal := by
    rw [← ENNReal.toReal_sum fun x _ => measure_ne_top π {x}, sum_measure_singleton]
  rw [conductance, hnum, hden, ← ENNReal.toReal_div,
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hflow hS)]

/-- **The 0-conductance of a finite chain through set conductances.** Let $\alpha$ be a finite set
with a σ-algebra containing every singleton, let $P$ be a Markov kernel on $\alpha$ with an
invariant probability measure $\pi$, and write $K(x, y) = P(x, \{y\})$ and
$\pi(x) = \pi(\{x\})$. For $S \subseteq \alpha$ with $\pi(S) > 0$ let

$$
\Phi(S) = \frac{\sum_{x \in S} \sum_{y \notin S} \pi(x) K(x, y)}{\sum_{x \in S} \pi(x)}
$$

be the conductance of $S$. Then the $s$-conductance of $(P, \pi)$ at $s = 0$ is

$$
\Phi_0 = \inf \{ \Phi(S) : S \subseteq \alpha, \; 0 < \pi(S) \le 1/2 \},
$$

computed in $[0, \infty]$, where the infimum of the empty family is $\infty$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states that
$\Phi_0$ recovers the ordinary conductance; the form for a finite state space is derived here. -/
theorem sConductance_zero_eq_iInf_conductance (P : Kernel α α) [IsMarkovKernel P]
    (π : Measure α) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    P.sConductance π 0 =
      ⨅ (S : Finset α) (_ : 0 < π S ∧ π S ≤ 2⁻¹),
        ENNReal.ofReal
          (conductance (fun x y => (P x {y}).toReal) (fun x => (π {x}).toReal) S) := by
  rw [sConductance_zero hπ]
  apply le_antisymm
  · refine le_iInf₂ fun S ⟨hS0, hS2⟩ => ?_
    rw [ofReal_conductance_eq P π S hS0.ne']
    exact iInf₂_le (S : Set α) ⟨S.measurableSet, hS0, hS2⟩
  · refine le_iInf₂ fun A ⟨_, hA0, hA2⟩ => ?_
    have hS : ((Set.toFinite A).toFinset : Set α) = A := (Set.toFinite A).coe_toFinset
    calc ⨅ (S : Finset α) (_ : 0 < π S ∧ π S ≤ 2⁻¹),
          ENNReal.ofReal
            (conductance (fun x y => (P x {y}).toReal) (fun x => (π {x}).toReal) S)
        ≤ ENNReal.ofReal (conductance (fun x y => (P x {y}).toReal) (fun x => (π {x}).toReal)
            (Set.toFinite A).toFinset) := iInf₂_le _ ⟨by rwa [hS], by rwa [hS]⟩
      _ = P.ergodicFlow π A Aᶜ / π A := by
        rw [ofReal_conductance_eq P π _ (by rw [hS]; exact hA0.ne'), hS]

end Finite

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {X : Type*} {mX : MeasurableSpace X}

/-- **M-warm measure.** Let $\mu_0$ and $\pi$ be measures on a measurable space
$(\mathcal X, \mathcal B)$ and let $M \in [0, \infty]$. The measure $\mu_0$ is $M$-warm with
respect to $\pi$ when $\mu_0(A) \le M \, \pi(A)$ for every $A \in \mathcal B$, where
$\infty \cdot 0 = 0$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states it for
probability measures $\mu_0$ and $\pi$ and a real constant $M \ge 1$. -/
def IsWarm (μ₀ π : Measure X) (M : ℝ≥0∞) : Prop :=
  ∀ A, MeasurableSet A → μ₀ A ≤ M * π A

variable {μ₀ π : Measure X} {M : ℝ≥0∞}

-- `M`-warmness is the order relation `μ₀ ≤ M • π` between measures.
theorem isWarm_iff_le_smul : μ₀.IsWarm π M ↔ μ₀ ≤ M • π := by
  simp [IsWarm, Measure.le_iff]

/-- **A warm law between probability measures has constant at least one.** Let $\mu_0$ and $\pi$
be probability measures on a measurable space $(\mathcal X, \mathcal B)$ and let
$M \in [0, \infty]$. If $\mu_0(A) \le M \, \pi(A)$ for every $A \in \mathcal B$, then $M \ge 1$.

Source: derived here. -/
theorem IsWarm.one_le [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] (h : μ₀.IsWarm π M) :
    1 ≤ M := by
  simpa using h univ MeasurableSet.univ

/-- **Warmness through the Radon–Nikodym derivative.** Let $\mu_0$ and $\pi$ be measures on a
measurable space $(\mathcal X, \mathcal B)$, with $\pi$ σ-finite and $\mu_0$ having a Lebesgue
decomposition with respect to $\pi$, and let $M \in [0, \infty]$. Then
$\mu_0(A) \le M \, \pi(A)$ for every $A \in \mathcal B$, where $\infty \cdot 0 = 0$, if and only
if $\mu_0 \ll \pi$ and

$$
\left\| \frac{d\mu_0}{d\pi} \right\|_{L^\infty(\pi)} \le M,
$$

where $d\mu_0 / d\pi$ is the Radon–Nikodym derivative of $\mu_0$ with respect to $\pi$ and
$\| \cdot \|_{L^\infty(\pi)}$ is the essential supremum with respect to $\pi$, a value in
$[0, \infty]$.

Source: ATLAS roadmap, *s-Conductance and M-warm initial distributions*, which states it for
probability measures $\mu_0$ and $\pi$ and a real constant $M \ge 1$. -/
theorem isWarm_iff_absolutelyContinuous_and_eLpNorm_le [μ₀.HaveLebesgueDecomposition π]
    [SigmaFinite π] :
    μ₀.IsWarm π M ↔ μ₀ ≪ π ∧ eLpNorm (μ₀.rnDeriv π) ∞ π ≤ M := by
  rw [eLpNorm_exponent_top (μ₀.measurable_rnDeriv π).aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]
  constructor
  · intro h
    refine ⟨AbsolutelyContinuous.mk fun A hA h0 => ?_, essSup_le_of_ae_le M ?_⟩
    · simpa [h0] using h A hA
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ₀.measurable_rnDeriv π)
      fun A hA _ => ?_
    rw [setLIntegral_const]
    exact (setLIntegral_rnDeriv_le A).trans (h A hA)
  · rintro ⟨hac, hM⟩ A hA
    rw [← setLIntegral_rnDeriv' hac hA, ← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [ENNReal.ae_le_essSup (μ₀.rnDeriv π)] with x hx using hx.trans hM

end MeasureTheory.Measure

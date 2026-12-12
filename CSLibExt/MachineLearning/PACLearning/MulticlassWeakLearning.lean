/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PACLearning.Occam
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Multiclass weak learnability relative to random guessing on lists

Brukhim, Daniely, Mansour and Moran's *better-than-random-guess* (BRG) condition, in CSLib's PAC
vocabulary. A *list function* `μ : X → Y^k` (`μ : X → Fin k → Y`) proposes `k` labels at every
point, and `y ∈ μ(x)` means that `y` is one of them (`μ x j = y` for some `j`).

* `IsBRG γ μ D h`: the hypothesis `h` satisfies the `γ`-BRG condition with respect to `μ` and the
  distribution `D` on `X × Y`: `Pr_D[h(x) = y] ≥ (1/k + γ) Pr_D[y ∈ μ(x)]`.
* `SatisfiesBRG γ H W`: the learning rule `W`, which receives labelled examples and a list
  function, satisfies the `γ`-BRG condition for the class `H`: for some sample size `m₀(δ)`, for
  every confidence `δ`, every `H`-realizable `D`, every `k ≥ 2` and every `μ : X → Y^k`, it outputs
  from `m₀(δ)` independent examples of `D` and `μ`, with probability at least `1 - δ`, a
  hypothesis satisfying the inequality above.
* `SatisfiesEmpiricalBRG γ δ S W`: the empirical version for a sample `S = ((x_i, y_i))_{i < m}`
  and a confidence `δ ∈ [0, 1)`: for some `m₀`, for every distribution `p` on the indices, every
  `k ≥ 2` and every list function `μ` on the points of `S`, the rule outputs from `m₀` examples
  drawn from `S` according to `p`, with probability at least `1 - δ`, a hypothesis `h` with
  `∑ᵢ pᵢ 1[h(xᵢ) = yᵢ] ≥ (1/k + γ) ∑ᵢ pᵢ 1[yᵢ ∈ μ(xᵢ)]`.
* `isBRG_bool_iff`: with labels in `Bool` and the list of both labels at every point, the
  `γ`-BRG condition for a probability measure is the classical weak learning condition
  `Pr[h(x) = y] ≥ 1/2 + γ`.
* `satisfiesEmpiricalBRG_zero_iff`: when singletons are measurable, the empirical condition with
  `δ = 0` asks for the inequality on every sample of `m₀` examples that can be drawn from `S`
  according to `p`.

## Implementation notes

The probability of failure is the product measure of the failure set, as in CSLib's
`IsPACLearnerFor`. The confidence `δ` ranges over `(0, 1)` in `SatisfiesBRG`, and over `[0, 1)` in
`SatisfiesEmpiricalBRG`. Realizability is `realizableFamily H`: some hypothesis of `H` has error
`0`. In the empirical version the rule
receives a list function on the points `{x_i}` of `S` (a function on the subtype
`Set.range fun i => (S i).1`), and `m` examples drawn according to `p` have the law of `m`
independent copies of the image of `p` under `i ↦ (x_i, y_i)`.

## References

* N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive weak
  learning criteria*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023),
  Definitions 1 and 2 (numbering of arXiv:2307.00642v1, the version read).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **The γ-BRG condition for a hypothesis.** For a real number $\gamma$, a natural number $k$, a
list function $\mu : X \to Y^k$, which gives a list $\mu(x)$ of $k$ labels at each point $x$, a
measure $D$ on $X \times Y$ and a hypothesis $h : X \to Y$, the hypothesis $h$ satisfies the
$\gamma$-BRG condition with respect to $\mu$ on $D$ if

$$D(\{(x, y) : h(x) = y\}) \ge \Big(\frac1k + \gamma\Big)\, D(\{(x, y) : y \in \mu(x)\}),$$

where $y \in \mu(x)$ means that $y$ is one of the $k$ labels of the list $\mu(x)$, and the measure
of each set is read as a real number, $0$ for a set of infinite measure.

Source: introduced here, for the $\gamma$-BRG condition of N. Brukhim, A. Daniely, Y. Mansour and S.
Moran, *Multiclass boosting: simple and intuitive weak learning criteria*, Advances in Neural
Information Processing Systems 36 (NeurIPS 2023), Definition 1, Equation (1), p. 3 (numbering of
arXiv:2307.00642v1, the version read), which is stated there for a distribution $D$ over
examples. -/
def IsBRG (γ : ℝ) {k : ℕ} (μ : X → Fin k → Y) (D : Measure (X × Y)) (h : X → Y) : Prop :=
  (1 / k + γ) * D.real {p : X × Y | ∃ j, μ p.1 j = p.2} ≤ D.real {p : X × Y | h p.1 = p.2}

/-- **The γ-BRG condition for a learning rule.** For a real number $\gamma$ and a class $H$ of
functions $X \to Y$, a learning rule $W$, which maps a natural number $k$, a list function
$\mu : X \to Y^k$ and a sample $S \in (X \times Y)^m$ of any size $m$ to a hypothesis
$W(\mu, S) : X \to Y$, satisfies the $\gamma$-BRG condition for $H$ if there is a sample size
$m_0(\delta)$ for each $\delta \in (0, 1)$ such that, for every $\delta \in (0, 1)$, every
probability measure $D$ on $X \times Y$ that is realizable by $H$ (some $h \in H$ has
$D(\{(x, y) : h(x) \ne y\}) = 0$), every $k \ge 2$ and every list function $\mu : X \to Y^k$, the
samples $S$ of $m_0(\delta)$ examples on which $W(\mu, S)$ does not satisfy the $\gamma$-BRG
condition with respect to $\mu$ on $D$ have probability at most $\delta$ under the product measure
$D^{m_0(\delta)}$.

Source: N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive
weak learning criteria*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023),
Definition 1, p. 3 (numbering of arXiv:2307.00642v1, the version read), which asks for the
inequality "with probability 1 − δ, when given m₀(δ) i.i.d. examples". -/
def SatisfiesBRG (γ : ℝ) (H : ConceptClass X Y)
    (W : ∀ {k m : ℕ}, (X → Fin k → Y) → LabeledSample X Y m → X → Y) : Prop :=
  ∃ m₀ : Set.Ioo (0 : ℝ≥0) 1 → ℕ, ∀ δ : Set.Ioo (0 : ℝ≥0) 1,
    ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D], D ∈ realizableFamily H →
      ∀ k, 2 ≤ k → ∀ μ : X → Fin k → Y,
        Measure.pi (fun _ : Fin (m₀ δ) => D) {S : LabeledSample X Y (m₀ δ) | ¬ IsBRG γ μ D (W μ S)}
          ≤ δ.val

/-- **The empirical γ-BRG condition.** For a real number $\gamma$, a confidence $\delta \in [0, 1)$
and a labelled sample $S = ((x_i, y_i))_{i < m}$, with $X|_S$ the set of its points $x_i$, a
learning rule $W$, which maps a natural number $k$, a list function $\mu : X|_S \to Y^k$ and a
sample $T \in (X \times Y)^{m_0}$ of any size $m_0$ to a hypothesis $W(\mu, T) : X \to Y$, satisfies
the empirical $\gamma$-BRG condition for $S$ with confidence $\delta$ if there is an integer $m_0$
such that for every probability distribution $p$ on the indices $\{0, \dots, m - 1\}$, every
$k \ge 2$ and every list function $\mu : X|_S \to Y^k$, the samples $T$ of $m_0$ examples drawn
independently from $S$ according to $p$ (under the product of $m_0$ copies of the image of $p$ under
$i \mapsto (x_i, y_i)$) for which $h = W(\mu, T)$ does not satisfy

$$\sum_i p_i \mathbf 1[h(x_i) = y_i] \ge (1/k + \gamma) \sum_i p_i \mathbf 1[y_i \in \mu(x_i)]$$

have probability at most $\delta$, where the sums run over the indices $i < m$ and
$y_i \in \mu(x_i)$ means that $y_i$ is one of the $k$ labels of the list $\mu(x_i)$.

Source: introduced here, for the empirical $\gamma$-BRG condition of N. Brukhim, A. Daniely, Y.
Mansour and S. Moran, *Multiclass boosting: simple and intuitive weak learning criteria*, Advances
in Neural Information Processing Systems 36 (NeurIPS 2023), Definition 2, Equation (2) and footnote
1, p. 3 (numbering of arXiv:2307.00642v1, the version read), which asks for the inequality when the
rule is given $m_0$ examples drawn from $S$ according to $p$, with no confidence level; the
confidence $\delta$ is added here. -/
def SatisfiesEmpiricalBRG (γ : ℝ) (δ : Set.Ico (0 : ℝ≥0) 1) {m : ℕ} (S : LabeledSample X Y m)
    (W : ∀ {k m₀ : ℕ}, (Set.range (fun i => (S i).1) → Fin k → Y) → LabeledSample X Y m₀ →
      X → Y) : Prop :=
  ∃ m₀ : ℕ, ∀ p : PMF (Fin m), ∀ k, 2 ≤ k → ∀ μ : Set.range (fun i => (S i).1) → Fin k → Y,
    Measure.pi (fun _ : Fin m₀ => p.toMeasure.map S)
      {T : LabeledSample X Y m₀ |
        ¬ ((1 / k + γ) * ∑ i, (p i).toReal *
              {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator 1 i ≤
            ∑ i, (p i).toReal * {i : Fin m | W μ T (S i).1 = (S i).2}.indicator 1 i)} ≤ δ.val

/-- **The binary case of the BRG condition.** For binary labels, a hypothesis satisfies the
$\gamma$-BRG condition with respect to the list of both labels exactly when it is correct with
probability at least $1/2 + \gamma$. Precisely, let $\mathbb B = \{\mathrm{false}, \mathrm{true}\}$
be the set of binary labels, $\gamma$ a real number, $D$ a probability measure on
$X \times \mathbb B$ and $h : X \to \mathbb B$ a hypothesis. Then $h$ satisfies the $\gamma$-BRG
condition on $D$ with respect to the list function that gives the list
$(\mathrm{false}, \mathrm{true})$ at every point if and only if
$D(\{(x, y) : h(x) = y\}) \ge 1/2 + \gamma$.

Source: derived here: every label lies in the list, so $D(\{(x, y) : y \in \mu(x)\}) = 1$, and
$k = 2$. N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive
weak learning criteria*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), remark
in Section 1 that their assumption "encompasses both the binary case when k = 2, as well as the
naive extension mentioned above, when k = |Y|" (p. 2 in the numbering of arXiv:2307.00642v1, the
version read). -/
theorem isBRG_bool_iff (γ : ℝ) (D : Measure (X × Bool)) [IsProbabilityMeasure D] (h : X → Bool) :
    IsBRG γ (fun _ => ![false, true]) D h ↔ 1 / 2 + γ ≤ D.real {p : X × Bool | h p.1 = p.2} := by
  have hall : {p : X × Bool | ∃ j, ![false, true] j = p.2} = Set.univ := by
    ext p
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    cases hp : p.2
    · exact ⟨0, by simp [hp]⟩
    · exact ⟨1, by simp [hp]⟩
  rw [IsBRG, hall, probReal_univ, mul_one]
  norm_num

/-- **The empirical condition with confidence 0.** Let $X$ and $Y$ be measurable spaces in which
every single point is a measurable set, let $S = ((x_i, y_i))_{i < m}$ be a labelled sample, with
$X|_S$ the set of its points $x_i$, let $\gamma$ be a real number and let $W$ be a learning rule
that maps a natural number $k$, a list function $\mu : X|_S \to Y^k$ and a sample of any size to a
hypothesis. Then $W$ satisfies the empirical $\gamma$-BRG condition for $S$ with confidence $0$ if
and only if there is an integer $m_0$ such that for every probability distribution $p$ on the
indices $\{0, \dots, m - 1\}$, every $k \ge 2$, every list function $\mu : X|_S \to Y^k$ and every
sequence $(j_l)_{l < m_0}$ of indices with $p_{j_l} > 0$ for every $l$, the hypothesis
$h = W(\mu, T)$ that $W$ outputs from $\mu$ and the examples $T = ((x_{j_l}, y_{j_l}))_{l < m_0}$
satisfies

$$\sum_i p_i \mathbf 1[h(x_i) = y_i] \ge (1/k + \gamma) \sum_i p_i \mathbf 1[y_i \in \mu(x_i)],$$

where the sums run over the indices $i < m$ and $y_i \in \mu(x_i)$ means that $y_i$ is one of the
$k$ labels of the list $\mu(x_i)$.

Source: derived here: $m_0$ examples drawn from $S$ according to $p$ have a law that puts positive
mass on each such sequence $T$ and is carried by these finitely many sequences. The right side is
the empirical $\gamma$-BRG condition of N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass
boosting: simple and intuitive weak learning criteria*, Advances in Neural Information Processing
Systems 36 (NeurIPS 2023), Definition 2, Equation (2) and footnote 1, p. 3 (numbering of
arXiv:2307.00642v1, the version read), which asks that the rule, "when given m0 examples from S
drawn i.i.d. according to p, and given µ", output a hypothesis satisfying Equation (2). -/
theorem satisfiesEmpiricalBRG_zero_iff [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (γ : ℝ) {m : ℕ} (S : LabeledSample X Y m)
    (W : ∀ {k m₀ : ℕ}, (Set.range (fun i => (S i).1) → Fin k → Y) → LabeledSample X Y m₀ →
      X → Y) :
    SatisfiesEmpiricalBRG γ ⟨0, le_rfl, zero_lt_one⟩ S W ↔
      ∃ m₀ : ℕ, ∀ p : PMF (Fin m), ∀ k, 2 ≤ k → ∀ μ : Set.range (fun i => (S i).1) → Fin k → Y,
        ∀ J : Fin m₀ → Fin m, (∀ l, p (J l) ≠ 0) →
          (1 / k + γ) * ∑ i, (p i).toReal *
              {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator 1 i ≤
            ∑ i, (p i).toReal *
              {i : Fin m | W μ (fun l => S (J l)) (S i).1 = (S i).2}.indicator 1 i := by
  have hS : Measurable S := measurable_of_countable S
  constructor
  · rintro ⟨m₀, hm₀⟩
    refine ⟨m₀, fun p k hk μ J hJ => ?_⟩
    by_contra hfail
    -- each drawable sequence of examples has positive probability
    have hpos : ∀ l, p.toMeasure.map S {S (J l)} ≠ 0 := by
      intro l
      have h1 : p.toMeasure {J l} ≤ p.toMeasure.map S {S (J l)} :=
        (measure_mono fun j (hj : j ∈ ({J l} : Set (Fin m))) => by
          rw [Set.mem_singleton_iff.1 hj]; rfl).trans (Measure.le_map_apply hS.aemeasurable _)
      rw [PMF.toMeasure_apply_singleton p (J l) (measurableSet_singleton _)] at h1
      exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (hJ l)) h1).ne'
    have hsing : Measure.pi (fun _ : Fin m₀ => p.toMeasure.map S)
        (Set.pi Set.univ fun l => {S (J l)}) ≠ 0 := by
      rw [Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.2 fun l _ => hpos l
    refine hsing (nonpos_iff_eq_zero.1 ((measure_mono ?_).trans
      ((hm₀ p k hk μ).trans_eq (by simp))))
    intro T hT
    obtain rfl : T = fun l => S (J l) :=
      funext fun l => Set.mem_singleton_iff.1 (hT l (Set.mem_univ l))
    exact hfail
  · rintro ⟨m₀, hm₀⟩
    refine ⟨m₀, fun p k hk μ => ?_⟩
    -- the examples that can be drawn
    set A : Set (X × Y) := S '' {j | p j ≠ 0} with hAdef
    have hA : MeasurableSet Aᶜ :=
      ((Set.finite_range S).subset (Set.image_subset_range _ _)).measurableSet.compl
    have hnull : p.toMeasure.map S Aᶜ = 0 := by
      rw [Measure.map_apply hS hA, p.toMeasure_apply_fintype]
      refine Finset.sum_eq_zero fun j _ => Set.indicator_apply_eq_zero.2 fun hmem => ?_
      by_contra hj
      exact hmem ⟨j, hj, rfl⟩
    have hU : Measure.pi (fun _ : Fin m₀ => p.toMeasure.map S)
        (⋃ l, Function.eval l ⁻¹' Aᶜ) = 0 :=
      measure_iUnion_null fun l => Measure.pi_eval_preimage_null _ hnull
    refine (measure_mono ?_).trans (hU.le.trans zero_le)
    intro T hT
    by_contra hcon
    have hall : ∀ l, T l ∈ A := fun l => by
      by_contra hl
      exact hcon (Set.mem_iUnion.2 ⟨l, hl⟩)
    choose J hJ hJT using hall
    obtain rfl : T = fun l => S (J l) := funext fun l => (hJT l).symm
    exact hT (hm₀ p k hk μ J hJ)

end Cslib.MachineLearning.PACLearning

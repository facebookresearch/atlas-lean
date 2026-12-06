/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.HOOPlays

/-!
# HOO with random tie-breaking

The source's HOO (Bubeck, Munos, Stoltz and Szepesvári, Algorithm 1) breaks a tie between the two
children of a node with a fair coin: it draws "Z ∼ Ber(0.5)" ("e.g., choose a child at random",
line 10) and moves to the child `(h + 1, 2i − Z)` (line 11). For its parameters `ν₁ > 0` and
`0 < ρ < 1`, its run over `n` rounds is the run of HOO with tie-breaking rules given by coins drawn
in advance, one fair coin for each round and each node of depth less than `n`: in a round, HOO meets
each node at most once, as each move increases the depth, so its ties at distinct nodes use distinct
coins, and the coins of a round are independent of the coins, the points and the rewards of the
earlier rounds. This module defines that run, `HOO.coinRun`, as the joint law of the coins and of
the history, and proves the bound on the plays below a suboptimal node (the source's Lemma 17) for
it, by averaging over the coins the bound for given tie-breaking rules (`HOO.integral_count_le`),
which holds uniformly in these rules.

## Main definitions

* `HOO.Coins n`, `HOO.coinRule`, `HOO.coinLaw n`: the coins of the first `n` rounds, the
  tie-breaking rules they give, and their uniform law.
* `HOO.coinRun T ν₁ ρ κ ν n`: the run of HOO with random tie-breaking over `n` rounds.

## Main statements

* `HOO.integral_count_coinRun_le`: the bound on the expected number of plays below a suboptimal
  node, for the run with random tie-breaking.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 3, Algorithm 1 (p. 1662), and Appendix A.1,
  Lemma 17 (p. 1681).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

open scoped ENNReal

namespace Cslib.MachineLearning.OptimisticOptimization

namespace HOO

/- The coins of the first `n` rounds: a coin `c t h i ∈ {0, 1}` for each round `t + 1 ≤ n` and each
node `(h, i)` of depth `h < n`, with rounds and indices counted from `0`. -/
def Coins (n : ℕ) : Type := Fin n → (h : Fin n) → Fin (2 ^ (h : ℕ)) → Fin 2

instance (n : ℕ) : Fintype (Coins n) :=
  inferInstanceAs (Fintype (Fin n → (h : Fin n) → Fin (2 ^ (h : ℕ)) → Fin 2))

instance (n : ℕ) : Nonempty (Coins n) := ⟨fun _ _ _ ↦ 0⟩

instance (n : ℕ) : MeasurableSpace (Coins n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (Coins n) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/- The tie-breaking rules given by coins `c`: in round `t + 1 ≤ n`, at a node `(h, i)` of depth
`h < n`, the child `(c t h i).rev`, which is the source's child `(h + 1, 2i − Z)` for the coin
`Z = c t h i`, the children being counted from `0`; `0` otherwise, a value no round `t + 1 ≤ n`
uses. -/
def coinRule {n : ℕ} (c : Coins n) (t : ℕ) (a : Node 2) : Fin 2 :=
  if ht : t < n then (if ha : a.1 < n then (c ⟨t, ht⟩ ⟨a.1, ha⟩ a.2).rev else 0) else 0

theorem coinRule_of_lt {n : ℕ} (c : Coins n) {t : ℕ} (ht : t < n) {a : Node 2} (ha : a.1 < n) :
    coinRule c t a = (c ⟨t, ht⟩ ⟨a.1, ha⟩ a.2).rev := by
  simp [coinRule, ht, ha]

/- The uniform law of the coins of the first `n` rounds: every family of values of the coins has
the same probability, which makes the coins independent fair coins. -/
noncomputable def coinLaw (n : ℕ) : Measure (Coins n) :=
  (Fintype.card (Coins n) : ℝ≥0∞)⁻¹ • Measure.count

instance (n : ℕ) : IsProbabilityMeasure (coinLaw n) := by
  constructor
  have hcard : (Fintype.card (Coins n) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coinLaw, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)

/- The integral against the uniform law of the coins is the average over the coins. -/
theorem integral_coinLaw {n : ℕ} (g : Coins n → ℝ) :
    ∫ c, g c ∂coinLaw n = (Fintype.card (Coins n) : ℝ)⁻¹ * ∑ c, g c := by
  rw [coinLaw, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

variable {X : Type*} [MeasurableSpace X]

/- Given the coins `c`, the law of the history of the first `n` rounds of HOO with the
tie-breaking rules `coinRule c`. -/
noncomputable def coinKernel (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (κ : PointKernels T)
    (ν : NoisyEvaluations X) (n : ℕ) : Kernel (Coins n) (History X n) where
  toFun c := interaction ν (hooStrategy T ν₁ ρ (coinRule c) κ) n
  measurable' := Measurable.of_discrete

instance (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (κ : PointKernels T) (ν : NoisyEvaluations X)
    (n : ℕ) : IsMarkovKernel (coinKernel T ν₁ ρ κ ν n) :=
  ⟨fun _ ↦ isProbabilityMeasure_interaction _ _ _⟩

/-- **Run of HOO with random tie-breaking.** Let $(P_{h,i})$ be a tree of coverings of a
measurable space $\mathcal X$, let $\nu_1$ and $\rho$ be real numbers, let $\kappa_t$ be point
kernels for HOO, and let $\nu$ be a Markov kernel from $\mathcal X$ to $[0, 1]$, giving noisy
evaluations. For $n \ge 0$, let $Z_{t,(h,i)}$ be independent fair coins with values in
$\{0, 1\}$, one for each round $1 \le t \le n$ and each node $(h, i)$ of depth $h < n$. The run of
HOO with random tie-breaking over $n$ rounds is the joint law of the coins and of the history
$(X_1, Y_1, \dots, X_n, Y_n)$ such that, given the coins, the history follows the interaction of
the noisy evaluations with HOO with parameters $\nu_1$ and $\rho$, the point kernels $\kappa_t$,
and, in each round $t$, the tie-breaking rule that chooses, at a tie at a node $(h, i)$, the child
$(h + 1, 2i - Z_{t,(h,i)})$.

The definition takes any real $\nu_1$ and $\rho$. For $\nu_1 > 0$ and $0 < \rho < 1$, the parameters
of the source's Algorithm 1 ("Parameters: Two real numbers $\nu_1 > 0$ and $\rho \in (0, 1)$",
p. 1662), it is the run of Algorithm 1, which draws "$Z \sim \mathrm{Ber}(0.5)$" at each tie ("e.g.,
choose a child at random") and moves to $(h + 1, 2i - Z)$ (lines 10–11, p. 1662), with its coins
drawn in advance. In round $t$, HOO goes down from the root and each move increases the depth by
one, so it meets each node at most once, and its ties at distinct nodes use distinct coins. The
coins of round $t$ are independent of the coins, the points and the rewards of the earlier rounds.
Round $t$ meets ties only at nodes of $\mathcal T_{t-1}$, of depth at most $t - 1$, as each round
plays a node of depth at most its number (`fst_hooNode_le`), so the coins cover every tie of the
first $n$ rounds; the coins at the other nodes are not used. So, given the earlier rounds, the node
of each round has the law it has in Algorithm 1, and the history, with the coins used at its ties,
has the law of the run of Algorithm 1.

In Lean, the coins are `c : Coins n = Fin n → (h : Fin n) → Fin (2 ^ h) → Fin 2`, the coin of
round `t + 1` at the node `(h, i)` being `c t h i`, with rounds and indices counted from `0` (the
source's node `(h, i)` is the node `(h, i - 1)` of `Node 2`). Their law is `coinLaw n`, the uniform
probability measure on `Coins n`; the tie-breaking rules are `coinRule c : ℕ → Node 2 → Fin 2`,
with `coinRule c t a = (c t a.1 a.2).rev` for `t < n` and `a.1 < n`, so that the coin `1` chooses
the child `Node.child _ 0`, the source's $(h + 1, 2i - 1)$, and the coin `0` the child
`Node.child _ 1`, the source's $(h + 1, 2i)$; and `coinRun T ν₁ ρ κ ν n` is the
probability measure `coinLaw n ⊗ₘ coinKernel T ν₁ ρ κ ν n` on `Coins n × History X n`, where the
kernel maps `c` to `interaction ν (hooStrategy T ν₁ ρ (coinRule c) κ) n`. -/
noncomputable def coinRun (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (κ : PointKernels T)
    (ν : NoisyEvaluations X) (n : ℕ) : Measure (Coins n × History X n) :=
  coinLaw n ⊗ₘ coinKernel T ν₁ ρ κ ν n

instance (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (κ : PointKernels T) (ν : NoisyEvaluations X)
    (n : ℕ) : IsProbabilityMeasure (coinRun T ν₁ ρ κ ν n) := by
  unfold coinRun
  infer_instance

/- The number of plays below a node is a measurable function of the history. -/
theorem measurable_count_nodes (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (a : Node 2) (n : ℕ) :
    Measurable fun η : History X n ↦ (count (nodes ν₁ ρ τ (rewards η)) a : ℝ) := by
  have hnodes : Measurable fun y : Fin n → ℝ ↦ nodes ν₁ ρ τ y :=
    measurable_pi_iff.2 fun r ↦ (measurable_hooNode ν₁ ρ τ r).comp
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  exact (measurable_of_countable (fun ns : Fin n → Node 2 ↦ (count ns a : ℝ))).comp
    (hnodes.comp (measurable_rewards n))

/- In the run with random tie-breaking, the integral of a bounded measurable function of the coins
and the history is the average over the coins of its integrals against the runs with the
tie-breaking rules they give. -/
theorem integral_coinRun {T : TreeOfCoverings X} {ν₁ ρ : ℝ} {κ : PointKernels T}
    {ν : NoisyEvaluations X} {n : ℕ} {g : Coins n × History X n → ℝ} (hg : Measurable g)
    {C : ℝ} (hgC : ∀ p, |g p| ≤ C) :
    ∫ p, g p ∂coinRun T ν₁ ρ κ ν n =
      ∫ c, ∫ η, g (c, η) ∂interaction ν (hooStrategy T ν₁ ρ (coinRule c) κ) n ∂coinLaw n := by
  have hint : Integrable g (coinRun T ν₁ ρ κ ν n) :=
    (integrable_const C).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hgC p)
  rw [coinRun, Measure.integral_compProd hint]
  rfl

/-- **Plays below a suboptimal node by HOO.** Let $\nu_1 > 0$ and $\rho \in (0, 1)$ be real
numbers, let $(P_{h,i})$ be a tree of coverings of a measurable space $\mathcal X$ and $\ell$ a
dissimilarity such that, for some $\nu_2 > 0$, the regions shrink geometrically with constants
$\nu_1$, $\rho$, $\nu_2$, and let the mean-payoff function $f$ of a Markov kernel from
$\mathcal X$ to $[0, 1]$ be weakly Lipschitz with respect to $\ell$, with
$f^* = \sup_{\mathcal X} f$. Consider a run of HOO with parameters $\nu_1$ and $\rho$, and let
$\Delta_{h,i} = f^* - \sup_{P_{h,i}} f$. For every node $(h, i)$ with
$\Delta_{h,i} > \nu_1 \rho^h$ and every $n \ge 1$, the expected number of rounds $t \le n$ in
which HOO plays a descendant of $(h, i)$ satisfies

$$
\mathbb E[T_{h,i}(n)] \le \frac{8 \log n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4.
$$

The run is the source's, with random tie-breaking: the run of HOO with random tie-breaking
(`coinRun`) with these parameters, any point kernels and the noisy evaluations given by the Markov
kernel. $T_{h,i}(n)$ is the number of plays below $(h, i)$ (`count`) among the nodes
`nodes ν₁ ρ (coinRule c) (rewards η)` that HOO plays in the first `n` rounds with the coins `c` and
the history `η`. As in `ShrinksGeometrically`, $\rho^h$ is the real power `ρ ^ (h : ℝ)`, and
`log` is the natural logarithm. The space is nonempty, as its regions are. Rounds and indices are
counted from `0`, as for `hoo`: the source's node $(h, i)$ is the node `(h, i - 1)` of `Node 2`.

The source states: "Under Assumptions A1 and A2, for all suboptimal nodes $(h, i)$ with
$\Delta_{h,i} > \nu_1 \rho^h$, we have, for all $n \ge 1$,
$\mathbb E[T_{h,i}(n)] \le \frac{8 \ln n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4$" (Lemma 17,
p. 1681), where
Assumptions A1 and A2 are given for "the real numbers $\nu_1 > 0$ and $\rho \in (0, 1)$" and A1
asks "There exists $\nu_2 > 0$" (Section 4.1, pp. 1665–1666). The theorem takes these ranges as
hypotheses, as the statement does; the proof does not use them. The bound follows by averaging over
the coins the bound for the tie-breaking rules they give (`integral_count_le`), which holds for all
real constants and all tie-breaking rules; its docstring states how its proof departs from the
source's.

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Section 4.1, Assumptions A1 and A2 (pp. 1665–1666),
Section 3, Algorithm 1 (p. 1662), and Appendix A.1, Lemma 17 and its proof (pp. 1678–1682). -/
theorem integral_count_coinRun_le [Nonempty X] {T : TreeOfCoverings X} {ℓ : Dissimilarity X}
    {ν₁ ρ ν₂ : ℝ} (_hν₁ : 0 < ν₁) (_hρ : ρ ∈ Set.Ioo 0 1) (_hν₂ : 0 < ν₂)
    (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) {ν : NoisyEvaluations X}
    (hf : IsWeaklyLipschitz ν ℓ) (κ : PointKernels T) {a : Node 2}
    (ha : ν₁ * ρ ^ (a.1 : ℝ) < bestMeanPayoff ν - ⨆ x : T.region a.1 a.2, meanPayoff ν x)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, (count (nodes ν₁ ρ (coinRule p.1) (rewards p.2)) a : ℝ) ∂coinRun T ν₁ ρ κ ν n ≤
      8 * Real.log n / (bestMeanPayoff ν - (⨆ x : T.region a.1 a.2, meanPayoff ν x) -
        ν₁ * ρ ^ (a.1 : ℝ)) ^ 2 + 4 := by
  set B := 8 * Real.log n / (bestMeanPayoff ν - (⨆ x : T.region a.1 a.2, meanPayoff ν x) -
    ν₁ * ρ ^ (a.1 : ℝ)) ^ 2 + 4
  have hg : Measurable fun p : Coins n × History X n ↦
      (count (nodes ν₁ ρ (coinRule p.1) (rewards p.2)) a : ℝ) :=
    measurable_from_prod_countable_right fun c ↦ measurable_count_nodes ν₁ ρ (coinRule c) a n
  have hgC : ∀ p : Coins n × History X n,
      |(count (nodes ν₁ ρ (coinRule p.1) (rewards p.2)) a : ℝ)| ≤ n := fun p ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  rw [integral_coinRun hg hgC]
  calc ∫ c, ∫ η, (count (nodes ν₁ ρ (coinRule c) (rewards η)) a : ℝ)
        ∂interaction ν (hooStrategy T ν₁ ρ (coinRule c) κ) n ∂coinLaw n
      ≤ ∫ _c, B ∂coinLaw n :=
        integral_mono Integrable.of_finite (integrable_const _) fun c ↦
          integral_count_le hT hf (coinRule c) κ
            (hooStrategy_kernel_apply T ν₁ ρ (coinRule c) κ) ha hn
    _ = B := by simp

end HOO

end Cslib.MachineLearning.OptimisticOptimization

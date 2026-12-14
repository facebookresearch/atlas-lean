/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RegretBlumMansour
public import MathlibExt.GameTheory.RegretModificationRules

set_option autoImplicit false

/-!
# The Stoltz–Lugosi conversion from external to internal regret

Let `K` be a finite type of actions. For actions `a ≠ b`, the pair expert `a → b` modifies
weights `x` on `K` by moving the mass of `a` to `b`. Stoltz and Lugosi run one external-regret
algorithm over the pair experts and, at every round, play a fixed point of the mixture of the
modified weights under the algorithm's weights. The internal regret of this play is then the
algorithm's external regret against the losses of the modified weights, or `0` if that regret is
negative.

## Main definitions

* `IsStoltzLugosiPlay`: weights on the pair experts and a play on the actions, all of them
  probability distributions, the play being a fixed point of the mixture of the modified weights.

## Main results

* `exists_isStoltzLugosiPlay`: a fixed point exists whenever the weights of every round form a
  probability distribution on the pair experts.
* `internalRegret_eq_max_zero_externalRegret`: the internal regret of a Stoltz–Lugosi play is the
  larger of `0` and the external regret of its weights against the losses of the modified
  weights.

## Implementation notes

The pair experts are the elements of `{e : K × K // e.1 ≠ e.2}`, and the expert `e` modifies
weights by the rule `Function.update id e.1.1 e.1.2` of `internalRegret`. A fixed point of the
mixture is a stationary distribution of the Markov chain that moves from `j` to the image of `j`
under a rule drawn from the weights, so its existence follows from `exists_isStationaryPlay`, the
existence result of the Blum–Mansour reduction. That reduction plays instead a stationary
distribution of the copies' recommendations (`IsStationaryPlay`), and
`swapRegret_le_sum_externalRegret_scaled` bounds its swap regret.

As in `MathlibExt.GameTheory.Regret`, weights, plays and losses are real arrays. The regret
identity holds for arbitrary real losses; Stoltz and Lugosi take losses in `[0, B]`.

## References

* A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning
  Research* 8 (2007), 1307–1324.
* G. Stoltz and G. Lugosi, "Internal regret in on-line portfolio selection", *Machine Learning*
  59 (2005), 125–159.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open scoped BigOperators

variable {K : Type*} [Fintype K] [DecidableEq K] {T : ℕ}

/-- **Stoltz–Lugosi play.** Let $K$ be a finite type of actions and $T$ a number of rounds. For
actions $a \ne b$, the pair expert $a \to b$ modifies weights $x$ on $K$ by the rule $f_{a \to b}$
that sends $a$ to $b$ and fixes every other action: its modified weights are
$x^{a \to b}(i) = \sum_{j \in K,\ f_{a \to b}(j) = i} x(j)$, so $x^{a \to b}$ is $x$ with the mass
of $a$ moved to $b$. Real weights $w_t(a, b)$ on the pairs of actions $a \ne b$ and real weights
$p_t(i)$ on the actions $i \in K$, for rounds $t < T$, form a Stoltz–Lugosi play when every $w_t$
and every $p_t$ is a probability distribution and every $p_t$ is a fixed point of the mixture of
the modified weights under $w_t$:

$$p_t(i) = \sum_{a \ne b} w_t(a, b)\, p_t^{a \to b}(i) \quad \text{for every } i \in K.$$

Source: G. Stoltz and G. Lugosi, "Internal regret in on-line portfolio selection", *Machine
Learning* 59 (2005), §3.2, equation (3), where a probability distribution on the pairs of
different experts induces the distribution played through this fixed point equality, the former
being given by an external-regret algorithm run on the $N(N-1)$ fictitious experts $i \to j$,
$i \ne j$, of $N$ experts. -/
def IsStoltzLugosiPlay (w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ) (p : Fin T → K → ℝ) : Prop :=
  (∀ t, IsSimplex (w t)) ∧ (∀ t, IsSimplex (p t)) ∧
    ∀ t i, p t i = ∑ e, w t e * ∑ j with Function.update id e.1.1 e.1.2 j = i, p t j

-- With at least two actions, there is a pair of distinct actions.
instance nonempty_pairs_ne_of_nontrivial [Nontrivial K] : Nonempty {e : K × K // e.1 ≠ e.2} :=
  let ⟨a, b, h⟩ := exists_pair_ne K
  ⟨⟨(a, b), h⟩⟩

-- The Markov chain of a Stoltz–Lugosi play: at round `t`, it moves from `j` to the image of `j`
-- under the rule of a pair drawn from the weights `w t`.
private def pairChain (w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ) : Fin T → K → K → ℝ :=
  fun t j i => ∑ e, w t e * if Function.update id e.1.1 e.1.2 j = i then 1 else 0

-- The rows of the chain are probability distributions when the weights are.
private theorem isSimplex_pairChain {w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ}
    (hw : ∀ t, IsSimplex (w t)) (t : Fin T) (j : K) : IsSimplex (pairChain w t j) := by
  obtain ⟨hnn, hsum⟩ := (isSimplex_iff _).1 (hw t)
  refine (isSimplex_iff _).2 ⟨fun i => Finset.sum_nonneg fun e _ =>
    mul_nonneg (hnn e) (by split_ifs <;> norm_num), ?_⟩
  simp only [pairChain]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hsum

-- A stationary distribution of the chain is a fixed point of the mixture of the modified weights.
private theorem sum_mul_pairChain_eq (w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ)
    (p : Fin T → K → ℝ) (t : Fin T) (i : K) :
    ∑ j, p t j * pairChain w t j i =
      ∑ e, w t e * ∑ j with Function.update id e.1.1 e.1.2 j = i, p t j := by
  simp only [pairChain, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **The Stoltz–Lugosi fixed point exists.** Let $K$ be a finite type of actions, $T$ a number of
rounds, and $w_t$, for rounds $t < T$, probability distributions on the pairs $(a, b)$ of actions
with $a \ne b$. For such a pair and weights $x$ on $K$, let $x^{a \to b}$ be $x$ with the mass of
$a$ moved to $b$. Then there are probability distributions $p_t$ on $K$, for rounds $t < T$, with

$$p_t = \sum_{a \ne b} w_t(a, b)\, p_t^{a \to b}$$

for every round $t$, so that $w$ and $p$ form a Stoltz–Lugosi play.

Source: G. Stoltz and G. Lugosi, "Internal regret in on-line portfolio selection", *Machine
Learning* 59 (2005), §3.2, Lemma 1 with $\alpha = 0$, stated there for probability distributions
over the pairs of different experts. -/
theorem exists_isStoltzLugosiPlay (w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ)
    (hw : ∀ t, IsSimplex (w t)) : ∃ p : Fin T → K → ℝ, IsStoltzLugosiPlay w p := by
  rcases isEmpty_or_nonempty (Fin T) with hT | hT
  · exact ⟨fun t => isEmptyElim t, fun t => isEmptyElim t, fun t => isEmptyElim t,
      fun t => isEmptyElim t⟩
  -- The weights of some round sum to one, so there is a pair of actions.
  obtain ⟨t₀⟩ := hT
  have : Nonempty K := by
    obtain ⟨-, hsum⟩ := (isSimplex_iff _).1 (hw t₀)
    by_contra hK
    rw [not_nonempty_iff] at hK
    simp at hsum
  obtain ⟨p, hp⟩ := exists_isStationaryPlay (pairChain w) (isSimplex_pairChain hw)
  exact ⟨p, hw, hp.2.1, fun t i => by rw [hp.2.2 t i, sum_mul_pairChain_eq]⟩

-- At a fixed point, the loss of the play is the weighted loss of the modified weights.
private theorem sum_mul_eq_sum_mul_modified {w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ}
    {p : Fin T → K → ℝ} (h : IsStoltzLugosiPlay w p) (loss : Fin T → K → ℝ) (t : Fin T) :
    ∑ i, p t i * loss t i =
      ∑ e, w t e * ∑ i, p t i * loss t (Function.update id e.1.1 e.1.2 i) := by
  calc ∑ i, p t i * loss t i
      = ∑ i, (∑ e, w t e * ∑ j with Function.update id e.1.1 e.1.2 j = i, p t j) * loss t i :=
        Finset.sum_congr rfl fun i _ => by rw [← h.2.2 t i]
    _ = ∑ e, w t e * ∑ i, (∑ j with Function.update id e.1.1 e.1.2 j = i, p t j) * loss t i := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ e, w t e * ∑ i, p t i * loss t (Function.update id e.1.1 e.1.2 i) := by
        refine Finset.sum_congr rfl fun e _ => congrArg (w t e * ·) ?_
        rw [← Finset.sum_fiberwise Finset.univ (Function.update id e.1.1 e.1.2)
          fun j => p t j * loss t (Function.update id e.1.1 e.1.2 j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.1 hj).2]

/-- **Internal regret of a Stoltz–Lugosi play.** Let $K$ be a finite type with at least two
actions and $T$ a number of rounds. Let $w_t$ be probability distributions on the pairs $(a, b)$
of actions with $a \ne b$, and $p_t$ probability distributions on $K$, for rounds $t < T$, with
$p_t = \sum_{a \ne b} w_t(a, b)\, p_t^{a \to b}$, where $x^{a \to b}$ denotes weights $x$ on $K$
with the mass of $a$ moved to $b$. For real losses $\ell_t(i)$, let the pair $(a, b)$ suffer at
round $t$ the loss $L_t(a, b) = \sum_{i \in K} p_t(i)\, \ell_t(f_{a \to b}(i))$ of the modified
weights $p_t^{a \to b}$, where $f_{a \to b}$ sends $a$ to $b$ and fixes every other action. Then
the internal regret of $p$ is the larger of $0$ and the external regret of $w$ against the losses
$L$:

$$\max_{(a, b) \in K \times K} \sum_{t < T} p_t(a) \bigl(\ell_t(a) - \ell_t(b)\bigr)
  = \max\Bigl(0,\ \sum_{t < T} \sum_{a \ne b} w_t(a, b)\, L_t(a, b)
  - \min_{a \ne b} \sum_{t < T} L_t(a, b)\Bigr).$$

Source: G. Stoltz and G. Lugosi, "Internal regret in on-line portfolio selection", *Machine
Learning* 59 (2005), §3.2, the derivation of Theorem 3 from equation (3) and the remark after
Theorem 3, which bound the cumulative internal regret over the pairs $a \ne b$ by the regret of
the algorithm run on the pair experts, for losses in $[0, B]$. The equality, for arbitrary real
losses, is derived here. -/
theorem internalRegret_eq_max_zero_externalRegret [Nontrivial K]
    {w : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ} {p : Fin T → K → ℝ}
    (h : IsStoltzLugosiPlay w p) (loss : Fin T → K → ℝ) :
    internalRegret p loss = max 0
      (externalRegret w fun t e => ∑ i, p t i * loss t (Function.update id e.1.1 e.1.2 i)) := by
  set L : Fin T → {e : K × K // e.1 ≠ e.2} → ℝ :=
    fun t e => ∑ i, p t i * loss t (Function.update id e.1.1 e.1.2 i) with hL
  -- The play's loss equals the weights' loss on the modified weights.
  have hexp : expectedLoss p loss = expectedLoss w L :=
    Finset.sum_congr rfl fun t _ => sum_mul_eq_sum_mul_modified h loss t
  -- The gain of the switch `a → b` is the play's loss minus the pair expert's cumulative loss.
  have hgain : ∀ e : {e : K × K // e.1 ≠ e.2},
      ∑ t, p t e.1.1 * (loss t e.1.1 - loss t e.1.2) = expectedLoss w L - cumulativeLoss L e := by
    intro e
    rw [← hexp, expectedLoss, cumulativeLoss, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sum_mul_sub_update (p t) (loss t) e.1.1 e.1.2, hL]
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [internalRegret_eq_sup', externalRegret]
  refine le_antisymm (Finset.sup'_le _ _ fun ab _ => ?_) (max_le ?_ ?_)
  · by_cases hab : ab.1 = ab.2
    · simp [hab]
    · refine le_max_of_le_right ?_
      rw [hgain ⟨ab, hab⟩]
      exact sub_le_sub_left (Finset.inf'_le _ (Finset.mem_univ _)) _
  · rw [← internalRegret_eq_sup']
    exact internalRegret_nonneg p loss
  · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cumulativeLoss L)
    rw [he, ← hgain e]
    exact Finset.le_sup' (fun ab : K × K => ∑ t, p t ab.1 * (loss t ab.1 - loss t ab.2))
      (Finset.mem_univ e.1)

end MathlibExt.GameTheory.Regret

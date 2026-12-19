# Exploration bound for discounted R-max

Consider a finite MDP $M$ with $S\ge 1$ states, $A\ge 1$ actions, rewards in $[0,1]$ and discount $0\le\gamma<1$. Let $V^*(s)$ and $Q^*(s,a)$ be its optimal discounted state and action values. Fix $0<\varepsilon<1/(1-\gamma)$ and $0<\delta<1$. For an initial table $Q^*\le U\le V_{\max}\le 1/(1-\gamma)$, write

$$D_\varepsilon=\bigl|\{(s,a):U(s,a)\ge V^*(s)-\varepsilon\}\bigr|,\qquad L_\delta=S+\ln(SA/\delta).$$

The sample complexity here counts times $t$ at which $V_M^{\mathcal A_t}(s_t)<V^*(s_t)-\varepsilon$, where $s_t$ is the current state and $\mathcal A_t$ continues R-max from the history so far, including future learning.

**Target for expansion.** Take $V_{\max}=1/(1-\gamma)$, allowing any admissible $U$ up to that ceiling. Use a fixed order to break ties. The target is to justify a positive integer visit threshold $m$ and a planning accuracy $\varepsilon_1>0$, with sweep tolerance $b=\varepsilon_1(1-\gamma)/2$, satisfying

$$m=O\!\left(\frac{L_\delta}{\varepsilon^2(1-\gamma)^4}\right),\qquad 1/\varepsilon_1=O(1/\varepsilon)$$

such that, when discounted R-max runs on $M$ with inputs $m$, $b$ and $U$ from any initial state, with probability at least $1-\delta$ the count is at most

$$O\!\left(\frac{D_\varepsilon L_\delta}{\varepsilon^3(1-\gamma)^6}\ln\frac{2}{\delta}\ln\frac{4}{\varepsilon(1-\gamma)}\right),$$

with absolute constants. For $U\equiv 1/(1-\gamma)$ the target rate up to logarithms is $\widetilde O(S^2A/(\varepsilon^3(1-\gamma)^6))$. This target differs from the printed theorem in the value ceiling, the logarithms and the planning tolerance.

## Depends on

- [Sample complexity of exploration](../sample-complexity-of-exploration.md)
- [R-max for discounted MDPs](r-max-for-discounted-mdps.md)
- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Optimal value of a discounted Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Q-value of an action](../../../../../heuristic-search-and-planning/value-iteration/q-value.md)

## Proof depends on

- [Known state-action MDP](known-state-action-mdp.md)
- [Value bound for a known state-action MDP](known-state-action-mdp-value-bound.md)
- [Value of a policy](../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)
- [Value of a stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stoch-value.md)
- [Loss of a greedy policy for an approximate value](../../../greedy-policies-of-approximate-values/optimal-value-sub-policy-value-greedy-le.md), specifically the action-value version discussed there.
- [PAC-MDP theorem for optimistic greedy algorithms](../pac-mdp-theorem-for-optimistic-algorithms.md)
- [Hoeffding's inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)
- [Sample size for an L¹ deviation bound](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le-of.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)
- [Bellman's operator is a contraction](../../../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)
- [The optimal value solves the Bellman optimality equation](../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md)
- [A policy's value satisfies its Bellman equation](../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-policy-value.md)

## Expansion

1. For $K_t$ the set of pairs visited at least $m$ times before action $t$, compare $M_{K_t}$ built with $U$ to $\widehat M_{K_t}$, which replaces the reward means and transitions on $K_t$ by their first-$m$ sample means and frequencies and keeps the same absorbing states and payoffs.
2. Justify Event A1 at confidence $1-\delta/2$ (all stationary policy values within $\varepsilon/8$ of their counterparts, simultaneously for all states and times) for an absolute $C>0$, including adaptive visits and $S=1$, under the threshold suggested by Lemmas 12–15:

    $$m\ge C\frac{S+\ln(2SA/\delta)}{(\varepsilon/8)^2(1-\gamma)^4}.$$

3. For $\varepsilon_1=\varepsilon/16$, justify the in-place sweep error $b$ and the resulting greedy policy loss $\varepsilon_1$ separately (Propositions 3 and 4).
4. Verify optimism, accuracy and a bound of $2mD_\varepsilon$ on updates plus escapes, and justify applying Theorem 10 at $\varepsilon/4$ and $\delta/2$.

## Remarks

The source's claims beyond the statement above. Theorem 11 (p. 2429) claims, for the general ceiling of §1.3 and the input $b$ of Algorithm 1, that there are choices

$$m=m(1/\varepsilon,1/\delta)=O\!\left(\frac{L_\delta V_{\max}^2}{\varepsilon^2(1-\gamma)^2}\right),\qquad 1/b=O(1/\varepsilon)$$

for which the count is bounded with probability at least $1-\delta$ by

$$O\!\left(\frac{D_\varepsilon L_\delta V_{\max}^3}{\varepsilon^3(1-\gamma)^3}\ln\frac{1}{\delta}\ln\frac{1}{\varepsilon(1-\gamma)}\right).$$

The printed ranges include zero for both $\varepsilon$ and $\delta$; the expressions here use only positive inputs. This is the paper's claim, not a settled uniform bound.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, [Reinforcement Learning in Finite MDPs: PAC Analysis](https://www.jmlr.org/papers/volume10/strehl09a/strehl09a.pdf), *Journal of Machine Learning Research* 10 (2009), 2413–2444, §§1.1–1.3 (equation (1), p. 2414, and pp. 2416–2417), §1.5 (Definitions 1–2, p. 2418), §2.1 (Propositions 3–4 and Algorithm 1, pp. 2420–2422), §§3.1–3.2 (Definitions 5–7, Theorems 10–11, Event A1 and Lemmas 12–15, pp. 2425–2432). The proof of Lemma 14 (p. 2431) credits the transition estimate to Weissman et al. (2003), Theorem 2.1 (not read; unverified).

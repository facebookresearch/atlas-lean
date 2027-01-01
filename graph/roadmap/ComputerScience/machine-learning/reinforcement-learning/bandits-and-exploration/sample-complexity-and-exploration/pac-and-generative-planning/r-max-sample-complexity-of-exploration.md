# Sample complexity of exploration of R-max

With an optimistic initial value $Q^* \le U \le 1/(1-\gamma)$, R-max with suitable inputs in a discounted MDP is, with probability $1-\delta$, $\varepsilon$-optimal on all but $\tilde O(|\{(s,a) : U(s,a) \ge V^*(s) - \varepsilon\}|\, S/(\varepsilon^3(1-\gamma)^6))$ steps, which is $\tilde O(S^2 A/(\varepsilon^3(1-\gamma)^6))$ when $U \equiv 1/(1-\gamma)$.

**Setting.** Let $M = \langle S, A, T, R, \gamma\rangle$ be a finite MDP with reward distributions in $[0, 1]$ and $0 \le \gamma < 1$, and let $U$ be an admissible heuristic: $Q^*(s, a) \le U(s, a) \le V_{\max}$ for all pairs, where $V_{\max} = 1/(1-\gamma)$. R-max with inputs $m$ (a visit threshold) and $\varepsilon_1$ (the optimality, in its model, of the policies it plans) counts the experiences $n(s, a)$ of each pair, capped at $m$, and keeps the empirical mean reward $\hat R(s, a)$ and empirical next-state distribution $\hat T(\cdot \mid s, a)$ of the first $m$ experiences. It starts from $Q = U$ and always acts greedily with respect to $Q$, breaking ties in a fixed order. Whenever some $n(s, a)$ reaches $m$, it runs $N = \lceil \ln(2/(\varepsilon_1(1-\gamma)^2))/(1-\gamma)\rceil$ sweeps of value iteration for the equations

$$Q(s, a) = \hat R(s, a) + \gamma\sum_{s'}\hat T(s' \mid s, a)\max_{a'}Q(s', a') \ \text{ if } n(s, a) \ge m, \qquad Q(s, a) = U(s, a) \ \text{ otherwise},$$

updating the entries of the pairs with $n(s, a) \ge m$ in place, starting from the current $Q$, and keeping $Q = U$ at the other pairs.

**Theorem.** Suppose $0 < \varepsilon < 1/(1-\gamma)$ and $0 < \delta < 1$, and let $M$ be any such MDP. There are inputs $m = m(1/\varepsilon, 1/\delta)$ and $\varepsilon_1$ with

$$m = O\Big(\frac{(S + \ln(SA/\delta))V_{\max}^2}{\varepsilon^2(1-\gamma)^2}\Big), \qquad \frac{1}{\varepsilon_1} = O\Big(\frac{1}{\varepsilon}\Big),$$

such that, if R-max runs on $M$ with these inputs and $\mathcal A_t$, $s_t$ denote its policy and state at time $t$, then with probability at least $1-\delta$ the inequality $V^{\mathcal A_t}_M(s_t) \ge V^*_M(s_t) - \varepsilon$ holds for all but

$$O\Big(\frac{|\{(s, a) \in S \times A : U(s, a) \ge V^*(s) - \varepsilon\}|}{\varepsilon^3(1-\gamma)^3}\Big(S + \ln\frac{SA}{\delta}\Big)V_{\max}^3\ln\frac{2}{\delta}\ln\frac{4}{\varepsilon(1-\gamma)}\Big)$$

time steps $t$; the constants in the $O(\cdot)$ terms are absolute. The source prints $0 \le \varepsilon$ and $0 \le \delta$, but $m$ is defined only for positive values. Three further departures follow the source's own propositions and proof.

- *Logarithms.* The source prints $\ln(1/\delta)\ln(1/(\varepsilon(1-\gamma)))$ inside $O(\cdot)$. With absolute constants these factors tend to $0$ as $\delta \to 1$ or $\varepsilon(1-\gamma) \to 1$, while R-max can be forced to take a bad first step. Take two states $s_1, z$ and actions $a, b$. At $s_1$, $b$ pays $1-\theta$ and stays, while $a$ pays $0$ and moves to $z$, which pays $0$ and returns to $s_1$ with probability $q$. Let $U \equiv 1/(1-\gamma)$ except $U(s_1, b) = Q^*(s_1, b)$. Then R-max takes $a$ at its first step, and for $\gamma = 1/2$, $\varepsilon(1-\gamma) = 1-\eta$, $\theta = \eta/2$ and $q = \eta/4$ that step's policy has value at most $q/(1+q) < \eta = V^*(s_1) - \varepsilon$. The source's proof applies its Theorem 10, which gives $4\varepsilon$-optimality with probability $1-2\delta$. Applying it at $\varepsilon/4$ and $\delta/2$ gives the logarithms stated here. The counted set at $\varepsilon/4$ is contained in the one at $\varepsilon$, and $S + \ln(2SA/\delta) \le 2(S + \ln(SA/\delta))$ keeps the bound on $m$.
- *Scale.* The source allows any $V_{\max} \in [0, 1/(1-\gamma)]$ above $U$ and states its bounds with that $V_{\max}$. Two steps of its proof fail for smaller $V_{\max}$. First, its Lemma 12 sets the reward accuracy to $C\varepsilon(1-\gamma)/V_{\max}$, and a reward error of that size contributes up to $C\varepsilon/V_{\max}$ to the values, more than $\varepsilon$ when $V_{\max}$ is small. Take one state, $\gamma = 0$, an action $a$ with reward $\eta/8$ and an action $b$ with a Bernoulli($\eta$) reward, $U \equiv V_{\max} = \eta$, $\varepsilon = \eta/4$ and $\delta = 1/10$. The bound on $m$ stays bounded as $\eta \to 0$, with probability $(1-\eta)^m \to 1$ all $m$ rewards of $b$ are $0$, and R-max then plays $a$ at every later step, with value $\eta/8 < V^* - \varepsilon = 3\eta/4$. Second, its Theorem 10 assumes $Q_t \le V_{\max}$ at all times, but Algorithm 1 does not clip its values. Take two states $x \to y \to x$ with one action, $\gamma = 1/2$, rewards $3/4$ at $x$ and $0$ at $y$, and $U \equiv V_{\max} = 1$. Once $x$ is known and $y$ is not, every sweep gives $Q(x) = 3/4 + U(y)/2 = 5/4$. The theorem is therefore stated for $V_{\max} = 1/(1-\gamma)$, the source's choice without prior information; $U$ may still be any admissible heuristic below it. Then $Q_t \le V_{\max}$ at all times, since empirical rewards lie in $[0, 1]$, Lemma 12 holds since $V_{\max} \ge 1$, and the bound on $m$ is at least $1$, so it admits a positive integer $m$.
- *Planning.* Algorithm 1 (line 18) runs $\lceil \ln(1/(\varepsilon_1(1-\gamma)))/(1-\gamma)\rceil$ sweeps, which by the source's Proposition 4 brings $Q$ within $\varepsilon_1$ of the model's optimal action values. The source takes $\varepsilon_1$ to be the closeness to optimality of the planned policies. From sup error $\varepsilon_1$, its Proposition 3 bounds a greedy policy's loss in the model only by $2\varepsilon_1/(1-\gamma)$, so that count alone does not establish the accuracy condition the proof uses. The count here applies Proposition 4 at $\varepsilon_1(1-\gamma)/2$, so that by Proposition 3 the greedy policy is $\varepsilon_1$-optimal in the model. This changes the planning computation; the bounds on $m$ and on the number of non-$\varepsilon$-optimal steps are unchanged.

With $U(s, a) = V_{\max} = 1/(1-\gamma)$ the counted set has at most $SA$ pairs and the bound is $\tilde O(S^2 A/(\varepsilon^3(1-\gamma)^6))$, where $\tilde O$ hides logarithmic factors.

## Depends on

- [R-max for discounted MDPs](discounted-r-max/r-max-for-discounted-mdps.md)
- [Known state-action MDP](discounted-r-max/known-state-action-mdp.md)
- [Sample complexity of exploration](sample-complexity-of-exploration.md)

## Proof depends on

- [Value bound for a known state-action MDP](discounted-r-max/known-state-action-mdp-value-bound.md)
- [PAC-MDP theorem for optimistic greedy algorithms](pac-mdp-theorem-for-optimistic-algorithms.md)
- [Error of in-place value iteration and of its greedy policy](in-place-value-iteration-and-its-greedy-policy.md)
- [Known state-action MDPs are optimistic](known-state-action-mdps-are-optimistic.md)
- [Values in an empirical known state-action MDP](values-in-an-empirical-known-state-action-mdp.md)

## Expansion

Write $D_\varepsilon=|\{(s,a):U(s,a)\ge V^*(s)-\varepsilon\}|$. With the sweep tolerance $b=\varepsilon_1(1-\gamma)/2$ in the discounted algorithm, the number of sweeps agrees with the one above. The following checks concern the stated bound, not the unmodified printed version of Theorem 11.

1. For $K_t$ the set of pairs visited at least $m$ times before action $t$, compare $M_{K_t}$ built with $U$ to $\widehat M_{K_t}$, which replaces the reward means and transitions on $K_t$ by their first-$m$ sample means and frequencies and keeps the same absorbing states and payoffs.
2. Justify Event A1 at confidence $1-\delta/2$ (all stationary policy values within $\varepsilon/8$ of their counterparts, simultaneously for all states and times) for an absolute $C>0$, including adaptive visits and $S=1$, under the threshold suggested by Lemmas 12–15:

    $$m\ge C\frac{S+\ln(2SA/\delta)}{(\varepsilon/8)^2(1-\gamma)^4}.$$

3. For $\varepsilon_1=\varepsilon/16$, justify the in-place sweep error $b$ and the resulting greedy policy loss $\varepsilon_1$ separately (Propositions 3 and 4).
4. Verify optimism, accuracy and a bound of $2mD_\varepsilon$ on updates plus escapes, and justify applying Theorem 10 at $\varepsilon/4$ and $\delta/2$.

## Remarks

The source's claims beyond the statement above.

- The source pairs this with a lower bound of order $(SA/\varepsilon^2)\ln(S/\delta)$ for algorithms with deterministic policies that change only at the current state (its Theorem 26).

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Sections 1.2–1.3 (pp. 2416–2417), Section 2.1, Propositions 3–4 and Algorithm 1 (pp. 2419–2422), Theorem 11, Lemmas 12–15 and the proof of Theorem 11 (Section 3.2, pp. 2428–2432); Theorem 26 (Section 4, p. 2437).

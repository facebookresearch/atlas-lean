# Suboptimality bound for pessimistic value iteration

On the event where its penalties bound the errors of the estimated Bellman backups, pessimistic value iteration has suboptimality at most twice the expected total penalty along the optimal policy's trajectory, so only uncertainty about the optimal policy's own state-action pairs enters.

**Setting.** An episodic MDP $(S,A,H,\mathcal P,r)$ has horizon $H$, step-dependent transition kernels $\mathcal P_h(\cdot\mid x,a)$ and reward functions $r_h\in[0,1]$, $h\in[H]=\{1,\ldots,H\}$. For a policy $\pi=(\pi_h)_{h\in[H]}$, $V^\pi_h(x)=\mathbb E_\pi[\sum_{i=h}^{H}r_i(s_i,a_i)\mid s_h=x]$, and $\pi^*$, $V^*_h$ are optimal, with $V^*_{H+1}=0$. For $f:S\to\mathbb R$ the Bellman operator is $(\mathbb B_hf)(x,a)=\mathbb E[r_h(s_h,a_h)+f(s_{h+1})\mid s_h=x,a_h=a]$. The suboptimality of $\pi$ from $x$ is $\mathrm{SubOpt}(\pi;x)=V^{\pi^*}_1(x)-V^{\pi}_1(x)$. The dataset $\mathcal D=\{(x^\tau_h,a^\tau_h,r^\tau_h)\}_{\tau\in[K],h\in[H]}$ has $K\ge1$ trajectories, collected with law $\mathbb P_{\mathcal D}$.

**Uncertainty quantifier (Jin, Yang and Wang, Definition 4.1).** Let an algorithm build, from $\mathcal D$, estimates $\widehat V_{h+1}:S\to\mathbb R$ and estimated backups $(\widehat{\mathbb B}_h\widehat V_{h+1})(x,a)$. For $\xi\in(0,1)$, functions $\Gamma_h:S\times A\to\mathbb R$, $h\in[H]$, form a $\xi$-uncertainty quantifier with respect to $\mathbb P_{\mathcal D}$ if the event

$$
\mathcal E=\Big\{\big|(\widehat{\mathbb B}_h\widehat V_{h+1})(x,a)-(\mathbb B_h\widehat V_{h+1})(x,a)\big|\le\Gamma_h(x,a)\ \text{for all }(x,a)\in S\times A,\ h\in[H]\Big\}
$$

satisfies $\mathbb P_{\mathcal D}(\mathcal E)\ge1-\xi$.

**Algorithm (Jin, Yang and Wang, Algorithm 1).** Set $\widehat V_{H+1}\equiv0$. For $h=H,H-1,\ldots,1$: construct $\widehat{\mathbb B}_h\widehat V_{h+1}$ and $\Gamma_h$ from $\mathcal D$; set $\overline Q_h=\widehat{\mathbb B}_h\widehat V_{h+1}-\Gamma_h$ and $\widehat Q_h=\min\{\overline Q_h,H-h+1\}^{+}$, where $y^+=\max(y,0)$; let $\hat\pi_h(\cdot\mid x)$ be a distribution on $A$ that maximizes $\langle\widehat Q_h(x,\cdot),\pi_h(\cdot\mid x)\rangle_A$; and set $\widehat V_h(x)=\langle\widehat Q_h(x,\cdot),\hat\pi_h(\cdot\mid x)\rangle_A$. The output is $\mathrm{Pess}(\mathcal D)=(\hat\pi_h)_{h\in[H]}$. For a finite action set, these are the [runs of pessimistic value iteration](pessimistic-value-iteration.md). The construction of $\widehat{\mathbb B}_h$ and $\Gamma_h$ is left open; for linear MDPs, ridge regression and an elliptical penalty give [pessimistic value iteration in linear MDPs](pessimistic-value-iteration-in-linear-mdps.md).

Assume that the estimated quantities and chosen maximizers are jointly measurable in the state and the data, and that the maximization in the algorithm has a solution for every $h$, every $x$ and every dataset, so that the output policy is a measurable kernel and $\widehat V_{h+1}$ and $\mathrm{Pess}(\mathcal D)$ are defined; also assume that the event $\mathcal E$ is measurable. The source discusses neither existence nor measurability; a solution exists when $A$ is finite and nonempty, and a fixed tie-breaking order among actions then makes the choice jointly measurable whenever the estimated values are.

**Theorem (Jin, Yang and Wang, Theorem 4.2).** Suppose $\{\Gamma_h\}_{h=1}^{H}$ in the algorithm is a $\xi$-uncertainty quantifier, so that $\mathbb P_{\mathcal D}(\mathcal E)\ge1-\xi$. On $\mathcal E$, for every $x\in S$,

$$
\mathrm{SubOpt}\big(\mathrm{Pess}(\mathcal D);x\big)\le2\sum_{h=1}^{H}\mathbb E_{\pi^*}\big[\Gamma_h(s_h,a_h)\,\big|\,s_1=x\big],
$$

where $\mathbb E_{\pi^*}$ is over the trajectory of $\pi^*$ in the true MDP, with the data-dependent functions $\Gamma_h$ held fixed. Off $\mathcal E$, an event of probability at most $\xi$, the theorem asserts nothing about the suboptimality.

The bound involves neither a concentrability coefficient nor the learned policy's trajectories: if the data cover the pairs that $\pi^*$ visits, $\Gamma_h$ is small there regardless of coverage elsewhere. A concrete instance must still construct a valid quantifier, as the [linear-MDP version](pessimistic-value-iteration-in-linear-mdps.md) does; the event $\mathcal E$ concerns the data-dependent $\widehat V_{h+1}$, which is why a uniform concentration argument is needed there.

## Depends on

- [Run of pessimistic value iteration](pessimistic-value-iteration.md)
- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic policy](../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

## Proof depends on

None. The proof needs an external prerequisite: the extended value-difference lemma for episodic MDPs with step-dependent kernels and stochastic policies (Q. Cai, Z. Yang, C. Jin and Z. Wang, *Provably Efficient Exploration in Policy Optimization*, ICML 2020), stated as Lemma A.1 of arXiv:2012.15085v3; the discounted performance difference lemma does not cover this setting.

## Expansion

Let $\iota_h=\mathbb B_h\widehat V_{h+1}-\widehat Q_h$. The suboptimality decomposition (their Lemma 3.1) writes $\mathrm{SubOpt}(\hat\pi;x)$ as $-\sum_h\mathbb E_{\hat\pi}[\iota_h]+\sum_h\mathbb E_{\pi^*}[\iota_h]$ plus an optimization term that is nonpositive because $\hat\pi$ is greedy for $\widehat Q_h$. On $\mathcal E$, pessimism and truncation give $0\le\iota_h\le2\Gamma_h$ pointwise (their Lemma 5.1). Since $\widehat V_{h+1}$ takes values in $[0,H-h]$ and $r_h\in[0,1]$, $\mathbb B_h\widehat V_{h+1}$ lies in $[0,H-h+1]$, and on $\mathcal E$ the penalized backup satisfies $\mathbb B_h\widehat V_{h+1}-2\Gamma_h\le\overline Q_h\le\mathbb B_h\widehat V_{h+1}$. In particular $\overline Q_h\le H-h+1$, so the truncation is $\widehat Q_h=\max\{\overline Q_h,0\}$. If $\overline Q_h<0$, then $\widehat Q_h=0$ and $\iota_h=\mathbb B_h\widehat V_{h+1}\ge0$; otherwise $\widehat Q_h=\overline Q_h$ and $\iota_h=\mathbb B_h\widehat V_{h+1}-\overline Q_h\ge0$. In both cases $\widehat Q_h\ge\overline Q_h$, so $\iota_h\le\mathbb B_h\widehat V_{h+1}-\overline Q_h\le2\Gamma_h$. The first sum is then nonpositive and the second at most $2\sum_h\mathbb E_{\pi^*}[\Gamma_h]$.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, Proceedings of the 38th International Conference on Machine Learning, PMLR 139:5084–5096 (2021). [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §2.1 (episodic MDP); §3.1, Lemma 3.1; §4.1, Definition 4.1, Algorithm 1 and Theorem 4.2; §5.1, Lemma 5.1; Appendix A (Lemma A.1) and Appendix B.1 (proof of Lemma 5.1). Lemma 3.1 and Theorem 4.2 carry the same numbers in the conference version, where the proof of Theorem 4.2 is sketched in Section C.1 and Lemma 3.1 is proved in Appendix D; the §5 and Appendix A–B locators are those of arXiv v3 only.

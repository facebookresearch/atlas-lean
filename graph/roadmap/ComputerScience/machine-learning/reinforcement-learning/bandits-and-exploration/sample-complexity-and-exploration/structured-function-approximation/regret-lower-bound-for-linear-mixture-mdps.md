# Regret lower bound for linear mixture MDPs

For every algorithm there is an inhomogeneous episodic $B$-bounded linear mixture MDP on which its expected regret over $K$ episodes is $\Omega(dH\sqrt T)$, $T = KH$, provided $B > 1$, $d \ge 4$, $H \ge 3$ and $K \ge \max\{(d-1)^2H/2,\ (d-1)^2/(32H(B-1)^2)\}$.

**Statement.** Let $B > 1$, $d \ge 4$, $H \ge 3$ and

$$
K \ge \max\Big\{\frac{(d-1)^2 H}{2},\ \frac{(d-1)^2}{32H(B-1)^2}\Big\}.
$$

Then for any algorithm there is an inhomogeneous, episodic, $B$-bounded [linear mixture MDP](linear-mixture-mdp.md) $M_\Theta$, $\Theta = (\theta_1,\dots,\theta_H)$, with feature dimension $d$ and horizon $H$, such that

$$
\mathbb{E}_\Theta\big[\mathrm{Regret}(M_\Theta, K)\big] = \Omega\big(dH\sqrt{T}\big), \qquad T = KH,
$$

where $\mathbb{E}_\Theta$ is the expectation under the interconnection of the algorithm and $M_\Theta$ and the regret is $\sum_k [V^\ast_1(s^k_1) - V^{\pi^k}_1(s^k_1)]$.

**Instance.** States $x_1, \dots, x_{H+2}$ with $x_{H+1}, x_{H+2}$ absorbing, actions $\mathcal{A} = \{-1,1\}^{d-1}$, start state $x_1$, reward only on transitions out of $x_{H+2}$. Under action $a$ at stage $h$ from $x_i$, $i \le H$, the next state is $x_{H+2}$ with probability $\delta + \langle\mu_h, a\rangle$ and $x_{i+1}$ otherwise, where $\delta = 1/H$ and $\mu_h \in \{-\Delta, \Delta\}^{d-1}$ with $\Delta = \sqrt{\delta/K}/(4\sqrt2)$. This is a linear mixture MDP with explicit $\phi$ and $\theta_h = (1/\alpha, \mu_h^{\mathsf T}/\beta)^{\mathsf T}$, $\alpha = \sqrt{1/(1+\Delta(d-1))}$, $\beta = \sqrt{\Delta/(1+\Delta(d-1))}$. The admissibility condition $\lVert\phi_V\rVert_2 \le 1$ holds for $V$ with values in $[0,1]$ (the source's Eq. (5.12)). The source computes $\lVert\theta_h\rVert_2 = 1 + \Delta(d-1) = 1 + (d-1)/\sqrt{32HK}$, so $\lVert\theta_h\rVert_2 \le B$ exactly when $K \ge (d-1)^2/(32H(B-1)^2)$.

The source's Theorem 5.6 prints the weaker threshold $K \ge (d-1)/(32H(B-1))$, under which this instance need not be $B$-bounded: $d = 4$, $H = 3$, $B = 1.01$, $K = 14$ meet both printed thresholds but give $\lVert\theta_h\rVert_2 \approx 1.082$. The statement here therefore uses the threshold that the source's own norm computation requires; the bandit threshold $(d-1)^2H/2$ is as printed. Whether the printed range can be reached by another construction is not addressed.

Together with the [regret of UCRL-VTR+](regret-of-ucrl-vtr-plus.md), this shows that the rate $dH\sqrt T$ is attained up to logarithmic factors in the regime $d \ge H$, $T \ge d^4H^2 + d^3H^3$.

## Depends on

- [Linear mixture MDP](linear-mixture-mdp.md)

## Proof depends on


- [Pinsker's inequality for probability measures](../../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)
- [Divergence decomposition for stochastic bandits](../../multi-armed-bandits/divergence-decomposition-for-stochastic-bandits.md)
- [Comparison hierarchy of total variation, Hellinger, KL and chi-square divergences](../../../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/divergence-comparison-hierarchy.md)
- [Stagewise value gap in the linear mixture MDP lower-bound instance](linear-mixture-mdp-stagewise-value-gap.md)

## Expansion

The [stagewise value-gap inequality](linear-mixture-mdp-stagewise-value-gap.md) supplies the single-episode comparison of Lemma C.7. At the first $\lfloor H/2\rfloor$ chain states, an optimal action maximizes $\langle\mu_h,a\rangle$. The inequality accounts for both the constant probability of reaching these stages and the order-$H$ continuation-value advantage of jumping to the rewarding state rather than advancing along the chain. Conditional on reaching $x_h$ and taking action $a$, the indicator of a jump to $x_{H+2}$ is Bernoulli with mean $\delta+\langle\mu_h,a\rangle$.

The hypercube Bernoulli bandit lower bound of Lemma C.8 remains a separate proof step. Its coordinate-flip comparison uses Pinsker's inequality and divergence decomposition for the joint action–reward history. For a fixed action under two parameters that differ in one coordinate, the Bernoulli means $a,b$ differ by $2\Delta$. They lie in $[\delta/2,3\delta/2]\subseteq(0,1/2]$ when $0<\delta\le 1/3$ and the bandit dimension $m$ satisfies $m\Delta\le\delta/2$. The chi-square comparison gives $\mathrm{KL}(\mathrm{B}(a),\mathrm{B}(b))\le (a-b)^2/[b(1-b)]\le16\Delta^2/\delta$, yielding the history bound $16K\Delta^2/\delta$ of Eq. (C.30) over $K$ rounds. The source's broader inequality $\mathrm{KL}(\mathrm{B}(a),\mathrm{B}(b))\le2(a-b)^2/a$ under only $a\le1/2$ and $a+b\le1$ is false: at $a=1/10$ and $b=1/1000$, its two sides are about $0.367$ and $0.196$.

Passing from the single-episode inequality to $K$ bandit rounds still requires a simulation that reproduces the action law conditional on reaching $x_h$ given the episode-start history. The resulting lower bounds must then hold in aggregate for one common parameter tuple; separate worst-case parameters for individual bandit algorithms do not establish this. These steps are needed to obtain the order-$dH\sqrt{K\delta}$ contribution per early stage and sum over order-$H$ stages to reach $\Omega(dH\sqrt{KH})=\Omega(dH\sqrt T)$ when $\delta=1/H$ and $T=KH$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", Conference on Learning Theory (COLT 2021), PMLR 134:4532–4576. Numbers from arXiv:2012.08507v2: Theorem 5.6 with its proof sketch, Figure 1, Eq. (5.12), Remark 5.7, Appendix C.3 (Lemmas C.7–C.8 and the proof of Lemma C.8, Eqs. (C.28)–(C.30)). <https://arxiv.org/abs/2012.08507v2>

# Regret of UCRL-VTR+ in linear mixture MDPs

UCRL-VTR+ combines optimistic value iteration with variance-weighted value-targeted regression. In an inhomogeneous episodic $B$-bounded linear mixture MDP it has regret $\tilde O\big(\sqrt{d^2H^2 + dH^3}\,\sqrt T + d^2H^3 + d^3H^2\big)$ over $T = KH$ steps with probability at least $1-5\delta$, which is $\tilde O(dH\sqrt T)$ when $d \ge H$ and $T \ge d^4H^2 + d^3H^3$.

**Setting.** Let $d,H,K$ be positive integers and $B>0$. The inhomogeneous episodic $B$-bounded [linear mixture MDP](linear-mixture-mdp.md) $M_{\Theta^\star}$ has a nonempty countable state space $\mathcal S$, a nonempty finite action set $\mathcal A$, horizon $H$ and known deterministic rewards $r_h(s,a)\in[0,1]$. The transition law $P_h(\cdot\mid s,a)$ has known admissible features $\phi(s'\mid s,a)\in\mathbb R^d$ and unknown parameter $\theta_h^\star$ of Euclidean norm at most $B$. Write $P_h f$ for the next-state expectation of $f$ and $\phi_f(s,a)=\sum_{s'}\phi(s'\mid s,a)f(s')$.

In episode $k$ the environment chooses the initial state $s_1^k$ and the agent follows the greedy policy $\pi^k$. Write $V_h^\pi(s)$ for the expected reward from stage $h$ through $H$ under $\pi$ starting at $s$, and $V_h^*(s)$ for its optimum over policies. Both terminal values at $H+1$ are zero. Regret compares values in the true model, not the sampled returns:

$$
\mathrm{Regret}(M_{\Theta^\star},K)=\sum_{k=1}^K\big[V_1^*(s_1^k)-V_1^{\pi^k}(s_1^k)\big].
$$

**Algorithm.** Use the fits, radii and variance weights specified in [Joint confidence and variance error for UCRL-VTR+](ucrl-vtr-variance-confidence.md). For each stage $h$, the two ridge fits at episode $k$ use only episodes $j<k$ at that stage. The first regresses the observed continuation value on its value feature with weight $\bar\sigma_{j,h}^{-2}$; the second regresses its square on the feature of the squared function without weighting. The first fit has parameter $\hat\theta_{k,h}$ and Gram matrix $\hat\Sigma_{k,h}$. Starting from $V_{k,H+1}=0$, the greedy policy maximizes the following action values, with a fixed rule for ties:

$$
\begin{aligned}
Q_{k,h}(s,a)&=\min\big\{H,\ r_h(s,a)+\langle\hat\theta_{k,h},\phi_{V_{k,h+1}}(s,a)\rangle
  +\hat\beta_k\lVert\hat\Sigma_{k,h}^{-1/2}\phi_{V_{k,h+1}}(s,a)\rVert_2\big\},\\
V_{k,h}(s)&=\max_{a\in\mathcal A} Q_{k,h}(s,a).
\end{aligned}
$$

The action-value bonus uses $\hat\beta_k$. At the visited pair $(s_h^k,a_h^k)$, the weight denominator is $\bar\sigma_{k,h}^2=\max\{H^2/d,\bar v_{k,h}+E_{k,h}\}$. Here $\bar v_{k,h}$ is the predicted second moment clipped to $[0,H^2]$ minus the square of the predicted first moment clipped to $[0,H]$. The allowance $E_{k,h}$ uses the first-moment radius $\check\beta_k$ and the second-moment radius $\tilde\beta_k$.

Remark 5.1 writes $\check\theta_{k,h}$ for the first-moment estimate; Algorithm 2 and equation (5.6) use the weighted estimate $\hat\theta_{k,h}$. The target follows arXiv:2012.08507v2, which caps $Q_{k,h}$ at $H$; the published version clips it to $[0,H]$ and uses different equation numbers.

**Theorem.** For every $\delta \in (0,1)$, UCRL-VTR+ with confidence parameter $\delta$ and $\lambda = 1/B^2$ has, with probability at least $1 - 5\delta$,

$$
\mathrm{Regret}(M_{\Theta^\star}, K) = \tilde O\Big(\sqrt{d^2H^2 + dH^3}\,\sqrt{T} + d^2H^3 + d^3H^2\Big), \qquad T = KH .
$$

**Reading and scope.** For $d \ge H$ and $T \ge d^4H^2 + d^3H^3$ this is $\tilde O(dH\sqrt T)$, matching the [lower bound for linear mixture MDPs](regret-lower-bound-for-linear-mixture-mdps.md) up to logarithmic factors where its hypotheses also hold. The per-stage reward assumption here gives $0 \le \sum_h r_h \le H$ along trajectories. The horizon dependence is for stage-dependent kernels; the source notes that earlier $\tilde O(dH\sqrt T)$ bounds for UCRL-VTR were for time-homogeneous kernels. Computational cost depends on the feature family. For $\phi(s'\mid s,a) = \psi(s') \odot \mu(s,a)$, with an oracle evaluating $\sum_{s'}\psi(s')V(s')$ through $p(d)$ evaluations of $V$, the total cost is $O(\mathrm{poly}(d)|\mathcal{A}|T)$.

## Depends on

- [Linear mixture MDP](linear-mixture-mdp.md)
- [Ridge estimate](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [One-step moments in a linear mixture MDP](../linear-mixture-moments.md)
- [Bernstein-type self-normalized bound for vector-valued martingales](bernstein-self-normalized-bound.md)
- [Pointwise error of the UCRL-VTR+ clipped variance estimate](ucrl-vtr-clipped-variance-error.md)
- [Joint confidence and variance error for UCRL-VTR+](ucrl-vtr-variance-confidence.md)
- [Elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)
- [Azuma's inequality](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Markov's inequality](../../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

The remaining bounds concern the same run, with $1\le k\le K$ and $1\le h\le H$. Write $g_{k,h}=V_{k,h}-V_h^{\pi^k}$, $g_{k,H+1}=0$, and $S=\sum_{k,h}\bar\sigma_{k,h}^2$. The joint confidence event is the simultaneous event of probability at least $1-3\delta$ in the [confidence bound](ucrl-vtr-variance-confidence.md).

**Optimism (Lemma C.4).** On the joint confidence event, for every state and action,

$$
0\le Q_h^*(s,a)\le Q_{k,h}(s,a)\le H,\qquad
0\le V_h^*(s)\le V_{k,h}(s)\le H,
$$

where $Q_h^*=r_h+P_hV_{h+1}^*$. The range is part of the conclusion on this event, not an almost-sure assumption on the regression targets.

**Policy variance.** The episodic policy-variance bound of Lemma C.3 is a separate prerequisite: with probability at least $1-\delta$, $\sum_{k,h}(\mathbb V_h V^{\pi^k}_{h+1})(s_h^k,a_h^k)\le 3(HT+H^3\log(1/\delta))$. This concerns the executed policies' own continuation values, not the optimistic values. Zhou, Gu, and Szepesvári cite it as Lemma C.5 of Jin et al. (2018) and credit the use of total variance to Lattimore and Hutter (2012) and Azar et al. (2013).

Here $\mathbb V_h f=P_h(f^2)-(P_h f)^2$. The [episodic total-variance identity](../../online-regret-and-exploration/law-of-total-variance-for-episodic-returns.md) is for a single episode in a finite state space; the required bound is on the realized sum over episodes in the countable-state model.

**Regret and continuation gaps (Lemma C.5).** The two quantities to control on the joint confidence event, outside an additional exceptional set of probability at most $\delta$, are

$$
\mathrm{Regret}(M_{\Theta^\star},K)\quad\text{and}\quad
\frac1H\sum_{k,h}(P_h g_{k,h+1})(s_h^k,a_h^k).
$$

The required common upper bound is of order $\hat\beta_K\sqrt{dH\log(1+K/\lambda)\,S}+H\sqrt{T\log(H/\delta)}$.

**Variance sum (Lemma C.6 and equations (C.18)–(C.19)).** The comparison required on the joint confidence event is

$$
S\le \frac{H^2T}{d}+\sum_{k,h}\Big[
(\mathbb V_h V^{\pi^k}_{h+1})(s_h^k,a_h^k)
+2H(P_h g_{k,h+1})(s_h^k,a_h^k)+2E_{k,h}\Big].
$$

The remaining estimates are the bounds on the two accumulated confidence widths in $\sum_{k,h} E_{k,h}$ and, on the intersection of the preceding events,

$$
S=\tilde O\big(d^2H^5+d^4H^3+HT+H^2T/d\big).
$$

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", Conference on Learning Theory (COLT 2021), PMLR 134:4532–4576. Numbers from arXiv:2012.08507v2: Section 3 (regret), Section 5.1 (Algorithm 2, Eqs. (5.4)–(5.8), Remark 5.1, Lemma 5.2, computational efficiency), Appendix C.1 (the sets $\check{\mathcal C}_{k,h}$ and $\tilde{\mathcal C}_{k,h}$), Theorem 5.3 with its proof sketch, Remarks 5.4–5.5, Appendix C.2 (Lemmas C.2–C.6). <https://arxiv.org/abs/2012.08507v2>

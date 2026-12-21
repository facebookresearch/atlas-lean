# Regret of UCRL-VTR+ in linear mixture MDPs

UCRL-VTR+ combines optimistic value iteration with variance-weighted value-targeted regression. In an inhomogeneous episodic $B$-bounded linear mixture MDP it has regret $\tilde O\big(\sqrt{d^2H^2 + dH^3}\,\sqrt T + d^2H^3 + d^3H^2\big)$ over $T = KH$ steps with probability $1-5\delta$, which is $\tilde O(dH\sqrt T)$ when $d \ge H$ and $T \ge d^4H^2 + d^3H^3$.

**Setting.** $M_{\Theta^\star}$ is an inhomogeneous, episodic, $B$-bounded [linear mixture MDP](linear-mixture-mdp.md) with known admissible features $\phi(s' \mid s,a) \in \mathbb{R}^d$, unknown $\theta^\star_h$ with $\lVert\theta^\star_h\rVert_2 \le B$, known deterministic rewards $r_h \in [0,1]$, countable states and finitely many actions. In episode $k$ the environment picks $s^k_1$ and the agent follows $\pi^k$; the regret after $K$ episodes is $\mathrm{Regret}(M_{\Theta^\star}, K) = \sum_{k=1}^K [V^\ast_1(s^k_1) - V^{\pi^k}_1(s^k_1)]$.

**Algorithm (UCRL-VTR+), in outline.** For each $h$ it keeps two ridge estimates: a weighted first-moment estimate $\hat\theta_{k,h}$, from regressing $V_{j,h+1}(s^j_{h+1})$ on $\phi_{V_{j,h+1}}(s^j_h,a^j_h)$ with weights $\bar\sigma_{j,h}^{-2}$, and an unweighted second-moment estimate $\tilde\theta_{k,h}$, from regressing $V^2_{j,h+1}(s^j_{h+1})$ on $\phi_{V^2_{j,h+1}}(s^j_h,a^j_h)$. The variance estimate (the source's Eq. (5.6)) is

$$
(\bar{\mathbb{V}}_{k,h}V_{k,h+1})(s^k_h,a^k_h) = \big[\langle \phi_{V^2_{k,h+1}}(s^k_h,a^k_h), \tilde\theta_{k,h}\rangle\big]_{[0,H^2]} - \big[\langle \phi_{V_{k,h+1}}(s^k_h,a^k_h), \hat\theta_{k,h}\rangle\big]_{[0,H]}^2,
$$

where $[x]_{[a,b]}$ clips $x$ to $[a,b]$. With an error allowance $E_{k,h}$ (the source's Eq. (5.8)), the algorithm sets $\bar\sigma_{k,h}^2 = \max\{H^2/d,\ (\bar{\mathbb{V}}_{k,h}V_{k,h+1})(s^k_h,a^k_h) + E_{k,h}\}$. The optimistic values are $Q_{k,h} = \min\{H,\ r_h + \langle\hat\theta_{k,h}, \phi_{V_{k,h+1}}\rangle + \hat\beta_k \lVert \hat\Sigma_{k,h}^{-1/2}\phi_{V_{k,h+1}} \rVert_2\}$, where $\hat\Sigma_{k,h}$ is the weighted Gram matrix and $\hat\beta_k$ the confidence radius of the source's Eq. (5.7). The policy is greedy.

**Theorem.** For every $\delta \in (0,1)$, UCRL-VTR+ with confidence parameter $\delta$ and $\lambda = 1/B^2$ has, with probability at least $1 - 5\delta$,

$$
\mathrm{Regret}(M_{\Theta^\star}, K) = \tilde O\Big(\sqrt{d^2H^2 + dH^3}\,\sqrt{T} + d^2H^3 + d^3H^2\Big), \qquad T = KH .
$$

**Reading and scope.** For $d \ge H$ and $T \ge d^4H^2 + d^3H^3$ this is $\tilde O(dH\sqrt T)$, matching the [lower bound for linear mixture MDPs](regret-lower-bound-for-linear-mixture-mdps.md) up to logarithmic factors. The guarantee needs only $0 \le \sum_h r_h \le H$ along trajectories. The horizon dependence is for stage-dependent kernels; the source notes that earlier $\tilde O(dH\sqrt T)$ bounds for UCRL-VTR were for time-homogeneous kernels. Computational cost depends on the feature family. For $\phi(s'\mid s,a) = \psi(s') \odot \mu(s,a)$, with an oracle evaluating $\sum_{s'}\psi(s')V(s')$ through $p(d)$ evaluations of $V$, the total cost is $O(\mathrm{poly}(d)|\mathcal{A}|T)$.

## Depends on

- [Linear mixture MDP](linear-mixture-mdp.md)

## Proof depends on


- [Bernstein-type self-normalized bound for vector-valued martingales](bernstein-self-normalized-bound.md)
- [Elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)
- [Azuma's inequality](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Joint confidence and variance error for UCRL-VTR+](ucrl-vtr-variance-confidence.md)

## Expansion

The pointwise clipping inequality (Lemma C.1) and the joint confidence bound (Lemma 5.2) give the variance-error allowance. The two coarse ellipsoids use $\check\beta_k$ around $\hat\theta_{k,h}$ in the $\hat\Sigma_{k,h}$-norm and $\tilde\beta_k$ around $\tilde\theta_{k,h}$ in the $\tilde\Sigma_{k,h}$-norm. The leading term of $\check\beta_k$ is $\sqrt d$ times that of $\hat\beta_k$.

For the upper-cap-only recursion, the $[0,H]$ range is established on the confidence event, not assumed almost surely. In the Bernstein argument, multiply the regression features and centered responses in episode $i$ by the indicator that every $V_{j,h+1}$ with $j\le i$ and $1\le h\le H$ takes values in $[0,H]$ on the whole state space. This indicator is determined before sampling the next state. In the tight first-moment regression, also multiply the centered response divided by $\bar\sigma_{i,h}$ by the predictable indicator of membership in both coarse ellipsoids. The pointwise clipping inequality and the definition of $\bar\sigma_{i,h}$ give conditional variance at most one when both indicators are one; otherwise the masked noise is zero.

On the intersection of the three Bernstein events for all stages, induct on the episode. At the first episode the fits are zero and the Gram matrices are $\lambda I_d$; thereafter the masked regressions through episode $k-1$ agree with the actual regressions if all earlier indicators are one. Thus the tight and coarse confidence bounds at episode $k$ hold before any range claim for that episode is needed. The tight ellipsoid makes the uncapped backup at least $r_h+(\mathbb P_h V_{k,h+1})$. Starting from $V_{k,H+1}=0$, backward induction makes this backup nonnegative, and the upper cap gives $V_{k,h}\in[0,H]$ pointwise. The indicators in episode $k$ are therefore one as well. On this joint event the variance-error inequality implies that $\bar\sigma_{k,h}^2$ dominates the true conditional variance. The backward induction establishing $Q_{k,h}\ge Q_h^*$ and $V_{k,h}\ge V_h^*$ is the separate step of Lemma C.4.

The Bellman telescoping argument of Lemma C.5 controls regret and the cumulative expected gap by bonuses and martingale differences. The bonus term uses clipped weighted feature norms: Cauchy–Schwarz and the elliptical potential lemma bound it up to constants by $\hat\beta_K\sqrt{dH\log(1+K/\lambda)\sum_{k,h}\bar\sigma_{k,h}^2}$. For the simultaneous stage-suffix bound of equation (C.8), multiply each martingale difference in episode $k$ by the indicator that $V_{k,h'}$ takes values in $[0,H]$ on the whole state space for every $1\le h'\le H+1$. This indicator is determined before episode $k$, so the masked differences remain conditionally centered and are bounded in absolute value by $4H$ almost surely. Apply Azuma–Hoeffding to the masked differences and take a union bound over the starting stages. On the joint confidence event every indicator is one, so the masked and actual sums agree.

The episodic policy-variance bound of Lemma C.3 is a separate prerequisite: with probability at least $1-\delta$, $\sum_{k,h}(\mathbb V_h V^{\pi^k}_{h+1})(s_h^k,a_h^k)\le 3(HT+H^3\log(1/\delta))$. This concerns the executed policies' own continuation values, not the optimistic values. Zhou, Gu, and Szepesvári cite it as Lemma C.5 of Jin et al. (2018) and credit the use of total variance to Lattimore and Hutter (2012) and Azar et al. (2013).

Lemma C.6 compares $\sum_{k,h}\bar\sigma_{k,h}^2$ with that policy-variance bound, the floor contribution $H^2T/d$, the gap $2H\sum_{k,h}(\mathbb P_h(V_{k,h+1}-V^{\pi^k}_{h+1}))(s_h^k,a_h^k)$, and the two accumulated confidence-width terms. The proof sketch summarizes the variance sum as $\tilde O(HT+H^2T/d+dH^3\sqrt T)$. The full proof instead combines the comparison and gap bounds, solves the resulting square-root inequality in equations (C.18)–(C.19), and substitutes $\tilde O(d^2H^5+d^4H^3+HT+H^2T/d)$ into the regret bound.

Remark 5.1 writes $\check\theta_{k,h}$ for the first-moment estimate; Algorithm 2 and equation (5.6) use the weighted estimate $\hat\theta_{k,h}$. The target follows arXiv:2012.08507v2, which caps $Q_{k,h}$ at $H$; the published version clips it to $[0,H]$ and uses different equation numbers.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", Conference on Learning Theory (COLT 2021), PMLR 134:4532–4576. Numbers from arXiv:2012.08507v2: Section 3 (regret), Section 5.1 (Algorithm 2, Eqs. (5.4)–(5.8), Remark 5.1, Lemma 5.2, computational efficiency), Appendix C.1 (the sets $\check{\mathcal C}_{k,h}$ and $\tilde{\mathcal C}_{k,h}$), Theorem 5.3 with its proof sketch, Remarks 5.4–5.5, Appendix C.2 (Lemmas C.2–C.6). <https://arxiv.org/abs/2012.08507v2>

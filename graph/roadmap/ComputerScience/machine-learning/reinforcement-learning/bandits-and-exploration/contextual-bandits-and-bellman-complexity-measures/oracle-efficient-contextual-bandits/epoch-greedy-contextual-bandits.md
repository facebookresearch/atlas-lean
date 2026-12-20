# Epoch-greedy contextual bandits

One uniform exploration round per epoch suffices to learn a policy from bandit feedback. For a finite policy class, deterministic exploitation lengths yield a regret bound without requiring the horizon as input.

**Theorem (finite-class Epoch-Greedy).** Let $K$ be a positive integer, let $\mathcal X$ be a nonempty measurable context space, and let the round outcomes $(X_t,\mathbf r_t)$, $t=1,2,\ldots$, be i.i.d. in $\mathcal X\times[0,1]^K$. Let $\mathcal H$ be a class of $m\ge2$ distinct measurable policies from $\mathcal X$ to the discrete arm set $\{1,\ldots,K\}$. Write $R(h)=\mathbb E[r_{t,h(X_t)}]$, and put $R_\star=\max_{h\in\mathcal H}R(h)$. Run Epoch-Greedy: in epoch $\ell$, collect one new uniformly randomized exploration observation, choose an empirical reward maximizer $\widehat h_\ell$ from all $\ell$ exploration observations using a fixed tie order, and follow it for $s_\ell$ rounds. Exploitation observations are not used to fit subsequent policies.

There are universal constants $c,c'>0$ such that the deterministic choice

$$
s_\ell=\left\lfloor c\sqrt{\frac{\ell}{K\ln m}}\right\rfloor
$$

satisfies $s_\ell\mathbb E[R_\star-R(\widehat h_\ell)]\le1$ for every $\ell\ge1$. For each integer horizon $T\ge1$, let $L_T$ be the least positive integer with $\sum_{\ell=1}^{L_T}(1+s_\ell)\ge T$. If $A_t$ is the arm played at round $t$, the expected regret, including the exploration randomization, satisfies

$$
T R_\star-\mathbb E\left[\sum_{t=1}^{T}r_{t,A_t}\right]\le2L_T,
\qquad L_T\le1+c'T^{2/3}(K\ln m)^{1/3}.
$$

**Proof outline.** The finite-class empirical reward bound gives $\mathbb E[R_\star-R(\widehat h_\ell)]\le C\sqrt{K\ln m/\ell}$ for a universal $C>0$. Taking $c=1/C$ gives the unit exploitation budget. In the epoch decomposition take the length thresholds equal to the deterministic lengths, so the probability term vanishes. The epoch count gives the second inequality with $c'=(3/(2c))^{2/3}$.

## Remarks

The empirical maximization can use a supervised-learning oracle for reward-weighted classification: using the logged arm as the label and its reward as the weight, minimizing weighted misclassification is equivalent to maximizing the empirical reward. The schedule permits zero exploitation rounds in early epochs. The restriction $m\ge2$ avoids a zero logarithm: even for a singleton class, the mandatory first uniform play can incur positive regret when $K>1$, for example if the sole policy always selects the only arm with reward one and all other arms have reward zero.

## Depends on

- [Epoch-greedy regret decomposition](epoch-greedy-regret-decomposition.md) — algorithm, empirical maximizer, and expected regret.

## Proof depends on

- [Finite-class empirical reward maximization](epoch-greedy-finite-class-erm.md) — per-round exploitation regret.
- [Epoch-greedy regret decomposition](epoch-greedy-regret-decomposition.md) — converts unit exploitation budgets into a horizon bound.
- [Epoch count for square-root exploitation lengths](epoch-greedy-epoch-count.md) — bounds the number of epochs meeting the horizon.

## Sources

- J. Langford and T. Zhang, *The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*, NeurIPS 2007, Figure 1, Theorem 3.1 and Corollary 3.1 (PDF p. 5), and Section 4.1 (PDF p. 6). [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf)

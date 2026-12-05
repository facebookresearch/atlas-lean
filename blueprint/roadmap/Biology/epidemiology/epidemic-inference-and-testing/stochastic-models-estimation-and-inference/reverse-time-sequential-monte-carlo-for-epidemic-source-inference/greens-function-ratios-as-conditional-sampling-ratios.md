# Green's function ratios as conditional sampling ratios

Let $(X_n)$ be a Markov chain with initial law $\mu$ and transition kernel $P$, stopped at the hitting time $\tau_T = \inf\{n > 0 : X_n \in T\}$ of a target set $T$, and let

$$ G(\mu, A) = \mathbb{E}_\mu\Big[\sum_{i=0}^{\tau_T} \mathbf{1}_A(X_i)\Big] $$

be its Green's function. Nagasawa's formula expresses the time reversal of the stopped chain as

$$ \widetilde P(x_i, x_{i-1}) = \frac{G(\mu, x_{i-1})}{G(\mu, x_i)}\, P(x_{i-1}, x_i) . $$

**Proposition.** Suppose a transition changes only some coordinates, $x_{n-1} = (z, y)$ and $x_n = (z, \bar y)$, and the conditional sampling distribution of the chain killed at $\tau_T$,

$$ \pi(y \mid z) = \mathbb{P}_\mu\big(Y_n = y \mid Z_n = z,\ n \le \tau_T\big), $$

does not depend on $n$ (among the $n$ with $\mathbb{P}_\mu(Z_n = z,\ n \le \tau_T) > 0$) for almost every $z$. Then

$$ \frac{G(\mu, (z, y))}{G(\mu, (z, \bar y))} = \frac{\pi(y \mid z)}{\pi(\bar y \mid z)} . $$

## Remarks

**The source's version.** Koskela, Spanò and Jenkins state their Proposition 1 as: "Consider a transition of the Markov chain (1) from $x_{n-1}$ to $x_{n}$, and suppose the state space can be partitioned so that $x_{n-1}=(z,y)$ and $x_{n}=(z,\bar{y})$. Assume that the conditional sampling distribution (CSD) $\pi(y|z):=\mathbb{P}_{\mu}(Y_{n}=y|Z_{n}=z)$ is independent of $n\in\mathbb{N}$ for $\mathbb{P}_{\mu}$-almost every $z$. Then the ratio of Green's functions in (5) cancels to the ratio of CSDs: $\frac{G(\mu,(z,y))}{G(\mu,(z,\bar{y}))}=\frac{\pi(y|z)}{\pi(\bar{y}|z)}$" (Section 3). With its hypothesis on the unstopped chain, as printed, this fails; see the Expansion. Its proof conditions instead on the killed chain $X^\partial_n$, equal to $X_n$ for $n \le \tau_T$ and to a cemetery state $\partial$ afterwards: "Now $\pi(y|z)=\mathbb{E}_{\mu}\left[\mathbf{1}_{\{y\}}(Y_{n}^{\partial})|Z_{n}^{\partial}=z\right]$ is independent of $n$ by assumption" (Section 3, proof of Proposition 1), which is the hypothesis stated above.

The source's hitting time: "for a set $A\in\mathcal{B}(\mathbb{N})\times\mathcal{B}(\Omega)$, $\tau_{A}:=\inf\{n>0:(n,X_{n})\in A\}$ denotes the hitting time of $A$" (Section 2). The statement takes $T$ a set of states; the visit at time $0$ counts in $G$ whatever $X_0$ is.

## Expansion

Write $G(\mu,(z,y)) = \sum_n \mathbb{E}_\mu[\mathbf{1}_{\{y\}}(Y_n)\mathbf{1}_{\{z\}}(Z_n)\mathbf{1}_{\{n \le \tau_T\}}]$ after killing the chain at $\tau_T$, condition on $Z_n = z$, and pull out $\pi(y\mid z)$, which is the same for every $n$. The remaining factor depends only on $z$ and cancels in the ratio. The design problem therefore drops from approximating a high-dimensional Green's function to specifying low-dimensional conditional distributions of a few coordinates given the rest; reverse-time proposals of this kind were used earlier for population-genetic models.

Replacing $\pi$ by a tractable approximation $\hat\pi$ gives a reverse-time proposal $\hat P((z,\bar y),(z,y)) \propto \hat\pi(y\mid z)\,P((z,y),(z,\bar y))/\hat\pi(\bar y\mid z)$ for sequential Monte Carlo started at the target, with incremental importance weights equal to the normalizing constant times $\hat\pi(\bar y\mid z)/\hat\pi(y\mid z)$; combined with stopping-time (multilevel) resampling this estimates functionals of trajectories conditioned on ending in a rare set.

Derived here, not stated in the source: with the source's printed hypothesis the conclusion fails. Let $Z_n$ be i.i.d. uniform on $\{0,1,2\}$, $Y_n$ an independent constant chain on $\{0,1\}$ with uniform initial law, and $T = \{z = 2\} \cup \{(1,1)\}$. Then $\mathbb{P}_\mu(Y_n = y \mid Z_n = z) = 1/2$ for all $n$, but the chain survives a step with probability $2/3$ when $Y = 0$ and $1/3$ when $Y = 1$; since the visit at time $0$ counts whatever $X_0$ is, $G(\mu,(0,0)) = \tfrac16 + \tfrac12 \sum_{n \ge 1} (2/3)^{n-1}\, \tfrac13 = \tfrac23$ and $G(\mu,(0,1)) = \tfrac16 + \tfrac12 \sum_{n \ge 1} (1/3)^{n-1}\, \tfrac13 = \tfrac5{12}$, so $G(\mu,(0,1))/G(\mu,(0,0)) = 5/8$, while $\pi(1\mid 0)/\pi(0\mid 0) = 1$. The conditional sampling distribution of the killed chain depends on $n$ here: $\mathbb{P}_\mu(Y_n = 0 \mid Z_n = 0,\ n \le \tau_T)$ is $1/2$ for $n = 0$ and $n = 1$, and $2/3$ for $n = 2$, so the hypothesis of the proposition excludes this chain.

## Sources

- Jere Koskela, Dario Spanò, Paul A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", Statistics and Computing 28 (2018), 131–144, <https://doi.org/10.1007/s11222-017-9722-1>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1603.02834v3.
- J. Koskela, D. Spanò, P. A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", preprint arXiv:1603.02834v3, Section 2 (stopped-chain formulation and SMC), Section 3 (Nagasawa's formula, Proposition 1, Remark 1 and the reverse-time multilevel SMC algorithm). <https://doi.org/10.48550/arXiv.1603.02834>

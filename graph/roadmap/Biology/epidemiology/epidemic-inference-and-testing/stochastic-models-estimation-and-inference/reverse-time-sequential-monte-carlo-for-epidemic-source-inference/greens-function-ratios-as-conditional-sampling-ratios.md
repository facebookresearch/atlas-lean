# Green's function ratios as conditional sampling ratios

Let $Z$ and $Y$ be measurable spaces in which points are measurable, and let $(X_n) = (Z_n, Y_n)$ be a Markov chain on $Z \times Y$ with initial law $\mu$ and transition kernel $P$, stopped at the hitting time $\tau_T = \inf\{n > 0 : X_n \in T\}$ of a measurable target set $T$, with $\tau_T = \infty$ if the chain never enters $T$ at a positive time, and let

$$ G(\mu, A) = \mathbb{E}_\mu\Big[\sum_{i=0}^{\tau_T} \mathbf{1}_A(X_i)\Big] $$

be its Green's function. Let $\nu(B) = \sum_{n \ge 0} \mathbb{P}_\mu(Z_n \in B,\ n \le \tau_T)$ be the occupation measure of the coordinate $Z$ up to $\tau_T$.

**Proposition.** Let $\pi(\cdot \mid z)$ be a probability law on $Y$ depending measurably on $z \in Z$, and suppose that for $\nu$-almost every $z$ the conditional sampling distribution of the chain killed at $\tau_T$ is $\pi(\cdot \mid z)$ at every time: for every $n$ with $\mathbb{P}_\mu(Z_n = z,\ n \le \tau_T) > 0$, the conditional law of $Y_n$ given $Z_n = z$ and $n \le \tau_T$ is $\pi(\cdot \mid z)$, so that

$$ \pi(\{y\} \mid z) = \mathbb{P}_\mu\big(Y_n = y \mid Z_n = z,\ n \le \tau_T\big) . $$

Then for $\nu$-almost every $z$, all $y, \bar y \in Y$ such that the chain has a transition from $(z, y)$ to $(z, \bar y)$, $P((z, y), \{(z, \bar y)\}) > 0$, and such that $0 < \nu(\{z\}) < \infty$ and $\pi(\{\bar y\} \mid z) > 0$ satisfy

$$ \frac{G(\mu, \{(z, y)\})}{G(\mu, \{(z, \bar y)\})} = \frac{\pi(\{y\} \mid z)}{\pi(\{\bar y\} \mid z)} . $$

## Remarks

**The source's version.** Koskela, Spanò and Jenkins state their Proposition 1 as: "Consider a transition of the Markov chain (1) from $x_{n-1}$ to $x_{n}$, and suppose the state space can be partitioned so that $x_{n-1}=(z,y)$ and $x_{n}=(z,\bar{y})$. Assume that the conditional sampling distribution (CSD) $\pi(y|z):=\mathbb{P}_{\mu}(Y_{n}=y|Z_{n}=z)$ is independent of $n\in\mathbb{N}$ for $\mathbb{P}_{\mu}$-almost every $z$. Then the ratio of Green's functions in (5) cancels to the ratio of CSDs: $\frac{G(\mu,(z,y))}{G(\mu,(z,\bar{y}))}=\frac{\pi(y|z)}{\pi(\bar{y}|z)}$" (Section 3). Its proof conditions instead on the killed chain $X^\partial_n$, equal to $X_n$ for $n \le \tau_T$ and to a cemetery state $\partial$ afterwards: "Now $\pi(y|z)=\mathbb{E}_{\mu}\left[\mathbf{1}_{\{y\}}(Y_{n}^{\partial})|Z_{n}^{\partial}=z\right]$ is independent of $n$ by assumption" (Section 3, proof of Proposition 1), which is the hypothesis stated above.

The source's hitting time: "for a set $A\in\mathcal{B}(\mathbb{N})\times\mathcal{B}(\Omega)$, $\tau_{A}:=\inf\{n>0:(n,X_{n})\in A\}$ denotes the hitting time of $A$" (Section 2). The statement takes $T$ a set of states; the visit at time $0$ counts in $G$ whatever $X_0$ is.

The source leaves implicit the conditions that make the two ratios defined and the measure behind "$\mathbb{P}_{\mu}$-almost every $z$"; the statement takes $0 < \nu(\{z\}) < \infty$ and $\pi(\{\bar y\} \mid z) > 0$, and the occupation measure $\nu$ of the retained coordinate.

**The source's claims beyond the statement above.**

The source states Nagasawa's formula as its (5): "The reverse transition kernel is related to its forward counterparts via Nagasawa's formula (Rogers and Williams, 1994, Section VI.46): $\widetilde{P}(x_{i},x_{i-1})=\frac{G(\mu,x_{i-1})}{G(\mu,x_{i})}P(x_{i-1},x_{i})$" (Section 3), with this setting: "When $A=\{z\}$ is a null set and the state space is continuous, we interpret the Green's function $G(\mu,z)$ as a density, which is assumed to exist. For simplicity we assume that all the transition kernels (resp. Green's functions) are absolutely continuous with respect to the same reference measure (e.g. Lebesgue or counting measure), and we will use the same notation for both transition kernels (resp. Green's functions) and their densities." (Section 3). In these quotations $G(\mu,\cdot)$ and $P$ stand for densities with respect to that reference measure.

The source notes: "Reverse time proposal distributions akin to (5) have been studied previously by Birkner et al. (2011) for certain population genetic models." (Section 3).

On proposals built from approximate conditional sampling distributions it writes: "Choosing a family of approximate CSDs $\{\hat{\pi}(\cdot|\cdot)\}$ and applying Proposition 1 to (5) yields proposal transition probabilities of the form $\hat{P}((z,\bar{y}),(z,y))=\frac{\hat{\pi}(y|z)}{C((z,\bar{y}))\hat{\pi}(\bar{y}|z)}P((z,y),(z,\bar{y}))$, where $C((z,\bar{y}))$ is a normalising constant, and the notation for the state variables is as in Proposition 1. The corresponding incremental importance weight at step $n$ is $\frac{C((z,\bar{y}))\hat{\pi}(\bar{y}|z)}{\hat{\pi}(y|z)}$." (Section 3).

## Sources

- Jere Koskela, Dario Spanò, Paul A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", Statistics and Computing 28 (2018), 131–144, <https://doi.org/10.1007/s11222-017-9722-1>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1603.02834v3.
- J. Koskela, D. Spanò, P. A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", preprint arXiv:1603.02834v3, Section 2 (stopped-chain formulation and SMC), Section 3 (Nagasawa's formula, Proposition 1, Remark 1 and the reverse-time multilevel SMC algorithm). <https://doi.org/10.48550/arXiv.1603.02834>

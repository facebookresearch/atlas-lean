# Green's function ratios as conditional sampling ratios

Let $Z$ and $Y$ be measurable spaces in which points are measurable, and let $(X_n) = (Z_n, Y_n)$ be a Markov chain on $Z \times Y$ with initial law $\mu$ and transition kernel $P$, stopped at the hitting time $\tau_T = \inf\{n > 0 : X_n \in T\}$ of a measurable target set $T$, with $\tau_T = \infty$ if the chain never enters $T$ at a positive time, and let

$$ G(\mu, A) = \mathbb{E}_\mu\Big[\sum_{i=0}^{\tau_T} \mathbf{1}_A(X_i)\Big] $$

be its Green's function. Let $\nu(B) = \sum_{n \ge 0} \mathbb{P}_\mu(Z_n \in B,\ n \le \tau_T)$ be the occupation measure of the coordinate $Z$ up to $\tau_T$.

**Proposition.** Let $\pi(\cdot \mid z)$ be a probability law on $Y$ depending measurably on $z \in Z$, and suppose that for $\nu$-almost every $z$ the conditional sampling distribution of the chain killed at $\tau_T$ is $\pi(\cdot \mid z)$ at every time: for every $n$ with $\mathbb{P}_\mu(Z_n = z,\ n \le \tau_T) > 0$, the conditional law of $Y_n$ given $Z_n = z$ and $n \le \tau_T$ is $\pi(\cdot \mid z)$, so that

$$ \pi(y \mid z) = \mathbb{P}_\mu\big(Y_n = y \mid Z_n = z,\ n \le \tau_T\big) . $$

Then for $\nu$-almost every $z$, all $y, \bar y \in Y$ such that the chain has a transition from $(z, y)$ to $(z, \bar y)$, $P((z, y), \{(z, \bar y)\}) > 0$, and such that $0 < \nu(\{z\}) < \infty$ and $\pi(\bar y \mid z) > 0$ satisfy

$$ \frac{G(\mu, (z, y))}{G(\mu, (z, \bar y))} = \frac{\pi(y \mid z)}{\pi(\bar y \mid z)} . $$

## Remarks

**The source's version.** Koskela, Spanò and Jenkins state their Proposition 1 as: "Consider a transition of the Markov chain (1) from $x_{n-1}$ to $x_{n}$, and suppose the state space can be partitioned so that $x_{n-1}=(z,y)$ and $x_{n}=(z,\bar{y})$. Assume that the conditional sampling distribution (CSD) $\pi(y|z):=\mathbb{P}_{\mu}(Y_{n}=y|Z_{n}=z)$ is independent of $n\in\mathbb{N}$ for $\mathbb{P}_{\mu}$-almost every $z$. Then the ratio of Green's functions in (5) cancels to the ratio of CSDs: $\frac{G(\mu,(z,y))}{G(\mu,(z,\bar{y}))}=\frac{\pi(y|z)}{\pi(\bar{y}|z)}$" (Section 3). With its hypothesis on the unstopped chain, as printed, this fails; see the Expansion. Its proof conditions instead on the killed chain $X^\partial_n$, equal to $X_n$ for $n \le \tau_T$ and to a cemetery state $\partial$ afterwards: "Now $\pi(y|z)=\mathbb{E}_{\mu}\left[\mathbf{1}_{\{y\}}(Y_{n}^{\partial})|Z_{n}^{\partial}=z\right]$ is independent of $n$ by assumption" (Section 3, proof of Proposition 1), which is the hypothesis stated above.

The source's hitting time: "for a set $A\in\mathcal{B}(\mathbb{N})\times\mathcal{B}(\Omega)$, $\tau_{A}:=\inf\{n>0:(n,X_{n})\in A\}$ denotes the hitting time of $A$" (Section 2). The statement takes $T$ a set of states; the visit at time $0$ counts in $G$ whatever $X_0$ is.

The source leaves implicit the conditions that make the two ratios defined and the measure behind "$\mathbb{P}_{\mu}$-almost every $z$"; the statement takes $0 < \nu(\{z\}) < \infty$ and $\pi(\bar y \mid z) > 0$, and the occupation measure $\nu$ of the retained coordinate.

The source states Nagasawa's formula as its (5): "The reverse transition kernel is related to its forward counterparts via Nagasawa's formula (Rogers and Williams, 1994, Section VI.46): $\widetilde{P}(x_{i},x_{i-1})=\frac{G(\mu,x_{i-1})}{G(\mu,x_{i})}P(x_{i-1},x_{i})$" (Section 3), with this setting: "When $A=\{z\}$ is a null set and the state space is continuous, we interpret the Green's function $G(\mu,z)$ as a density, which is assumed to exist. For simplicity we assume that all the transition kernels (resp. Green's functions) are absolutely continuous with respect to the same reference measure (e.g. Lebesgue or counting measure), and we will use the same notation for both transition kernels (resp. Green's functions) and their densities." (Section 3).

The source's claim, which the linked declaration does not state, written in the source's setting with densities kept apart from the Green's function of the statement: when the state space is countable, or when the transition kernel and the Green's functions have densities with respect to a common reference measure (as the source assumes, with Lebesgue or counting measure as examples), write $p(x, \cdot)$ and $g(\mu, \cdot)$ for the densities of $P(x, \cdot)$ and $G(\mu, \cdot)$ with respect to that measure, counting measure in the countable case, where $g(\mu, x) = G(\mu, \{x\})$ is the mass of a point, and $\widetilde p(x, \cdot)$ for the density of the kernel $\widetilde P(x, \cdot)$ of the time reversal of the stopped chain. Nagasawa's formula expresses that reversal as

$$ \widetilde p(x_i, x_{i-1}) = \frac{g(\mu, x_{i-1})}{g(\mu, x_i)}\, p(x_{i-1}, x_i) \quad \text{for } x_i \text{ with } 0 < g(\mu, x_i) < \infty . $$

## Expansion

Write $G(\mu,(z,y)) = \sum_n \mathbb{E}_\mu[\mathbf{1}_{\{y\}}(Y_n)\mathbf{1}_{\{z\}}(Z_n)\mathbf{1}_{\{n \le \tau_T\}}]$ after killing the chain at $\tau_T$, condition on $Z_n = z$, and pull out $\pi(y\mid z)$, which is the same for every $n$. The remaining factor depends only on $z$ and cancels in the ratio. The design problem therefore drops from approximating a high-dimensional Green's function to specifying low-dimensional conditional distributions of a few coordinates given the rest; as the source notes, "Reverse time proposal distributions akin to (5) have been studied previously by Birkner et al. (2011) for certain population genetic models" (Section 3).

Replacing $\pi$ by a tractable approximation $\hat\pi$ gives a reverse-time proposal $\hat P((z,\bar y),(z,y)) \propto \hat\pi(y\mid z)\,P((z,y),(z,\bar y))/\hat\pi(\bar y\mid z)$ for sequential Monte Carlo started at the target, with incremental importance weights equal to the normalizing constant times $\hat\pi(\bar y\mid z)/\hat\pi(y\mid z)$; combined with stopping-time (multilevel) resampling this estimates functionals of trajectories conditioned on ending in a rare set.

Derived here, not stated in the source: with the source's printed hypothesis the conclusion fails. Let $Z_n$ be i.i.d. uniform on $\{0,1,2\}$, let $Y_n$ be a Markov chain on $\{0,1\}$, independent of $(Z_n)$, with uniform initial law, that changes state with probability $1/4$ at each step, and let $T = \{z = 2\} \cup \{(1,1)\}$. Then $Y_n$ stays uniform and independent of $Z_n$, so $\mathbb{P}_\mu(Y_n = y \mid Z_n = z) = 1/2$ for all $n$, $y$ and $z$, and the transition from $(0,0)$ to $(0,1)$ has probability $1/12$. Write $w_n(y) = \mathbb{P}_\mu(Y_n = y,\ n \le \tau_T)$. Since the visit at time $0$ counts whatever $X_0$ is, and $Z_n$ is independent of $Y_n$ and of $X_1, \dots, X_{n-1}$, $G(\mu,(0,y)) = \tfrac16 + \tfrac13 \sum_{n \ge 1} w_n(y)$, with $w_1 = (\tfrac12, \tfrac12)$ and $w_{n+1} = w_n D M$, where $D = \mathrm{diag}(2/3, 1/3)$ holds the probabilities that $X_n \notin T$ given $Y_n = 0, 1$ and $M$ is the switching matrix, with $3/4$ on the diagonal and $1/4$ off it. So $\sum_{n \ge 1} w_n = w_1 (I - DM)^{-1} = (\tfrac{15}{13}, \tfrac{12}{13})$, $G(\mu,(0,0)) = \tfrac{43}{78}$ and $G(\mu,(0,1)) = \tfrac{37}{78}$, and $G(\mu,(0,1))/G(\mu,(0,0)) = 37/43$, while $\pi(1\mid 0)/\pi(0\mid 0) = 1$. The conditional sampling distribution of the killed chain depends on $n$ here: $\mathbb{P}_\mu(Y_n = 0 \mid Z_n = 0,\ n \le \tau_T)$ is $1/2$ for $n = 0$ and $n = 1$, and $7/12$ for $n = 2$, so the hypothesis of the proposition excludes this chain. If $Y$ switched with probability $1/2$, the chain would be i.i.d. and both values of $G$ would be $1/2$.

## Sources

- Jere Koskela, Dario Spanò, Paul A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", Statistics and Computing 28 (2018), 131–144, <https://doi.org/10.1007/s11222-017-9722-1>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1603.02834v3.
- J. Koskela, D. Spanò, P. A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", preprint arXiv:1603.02834v3, Section 2 (stopped-chain formulation and SMC), Section 3 (Nagasawa's formula, Proposition 1, Remark 1 and the reverse-time multilevel SMC algorithm). <https://doi.org/10.48550/arXiv.1603.02834>

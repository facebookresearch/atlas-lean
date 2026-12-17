# Uniform self-normalized bound over a value-function class

When the regression target $V(x_\tau)$ is itself chosen from data, the self-normalized bound must hold uniformly over a class $\mathcal{V}$ of bounded value functions; a cover of $\mathcal{V}$ in sup norm adds $\log \mathcal{N}_\varepsilon$ and a discretization term $8k^2\varepsilon^2/\lambda$.

**Statement.** Let $(x_\tau)_{\tau \ge 1}$ be a stochastic process on a state space $\mathcal{S}$ with filtration $(\mathcal{F}_\tau)_{\tau \ge 0}$, $x_\tau$ being $\mathcal{F}_\tau$-measurable. Let $(\phi_\tau)_{\tau \ge 1}$ be $\mathbb{R}^d$-valued with $\phi_\tau$ $\mathcal{F}_{\tau-1}$-measurable and $\lVert \phi_\tau \rVert_2 \le 1$, let $\lambda > 0$ and $\Lambda_k = \lambda I + \sum_{\tau=1}^{k} \phi_\tau \phi_\tau^{\mathsf T}$. Let $\mathcal{V}$ be a class of functions $\mathcal{S} \to \mathbb{R}$ with $\sup_x |V(x)| \le H$ for $V \in \mathcal{V}$, and for $\varepsilon > 0$ let $\mathcal{N}_\varepsilon$ be the $\varepsilon$-covering number of $\mathcal{V}$ for $\mathrm{dist}(V,V') = \sup_x |V(x) - V'(x)|$. Then for every $\delta > 0$, with probability at least $1-\delta$, for all $k \ge 0$ and all $V \in \mathcal{V}$,

$$
\Big\lVert \sum_{\tau=1}^{k} \phi_\tau \big\{ V(x_\tau) - \mathbb{E}[V(x_\tau) \mid \mathcal{F}_{\tau-1}] \big\} \Big\rVert^2_{\Lambda_k^{-1}} \le 4H^2 \Big[ \frac{d}{2} \log\Big(\frac{k+\lambda}{\lambda}\Big) + \log \frac{\mathcal{N}_\varepsilon}{\delta} \Big] + \frac{8 k^2 \varepsilon^2}{\lambda}.
$$

For each fixed $V$ the centred terms use the conditional expectation of that fixed $V$. Because the bound holds for all $V \in \mathcal{V}$ at once, the family of these sums may then be evaluated at a data-dependent choice such as $V = V^k_{h+1}$, computed from all episodes up to $k$; the choice is not moved inside the conditional expectation. That is why a bound for one fixed $V$ does not suffice.

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on


- [Self-normalized bound for vector-valued martingales](self-normalized-bound-for-vector-martingales.md)
- [Determinant bound for a regularized Gram matrix](regularized-gram-determinant-bound.md)
- [Discretization remainder for self-normalized value sums](self-normalized-value-cover-remainder.md)

## Expansion

For a nonempty class with finite covering number, take a deterministic sup-norm $\varepsilon$-cover of size $\mathcal N_\varepsilon$ with centers in $\mathcal V$. For each $V$, choose a center $U$ and put $\Delta V=V-U$, so $\sup_x|\Delta V(x)|\le\varepsilon$. With a common linear choice of conditional-expectation versions, the sum for $V$ is the sum for $U$ plus the sum for $\Delta V$. The squared weighted norm of their sum is at most twice the sum of their squared weighted norms.

For a fixed center $U$, write $m_\tau=\mathbb E[U(x_\tau)\mid\mathcal F_{\tau-1}]$. The centered conditional Hoeffding step requires that if $X$ lies almost surely in a fixed interval $[a,b]$, then $X-\mathbb E[X\mid\mathcal G]$ is conditionally sub-Gaussian given the sub-$\sigma$-field $\mathcal G$ with variance proxy $(b-a)^2/4$. For $X=U(x_\tau)$, the shifted interval $[-H-m_\tau,H-m_\tau]$ has length $2H$, so the required proxy is $H^2$. The fixed-interval lemma for a variable that already has conditional mean zero gives only $4H^2$ when applied on $[-2H,2H]$, changing the leading coefficient from $4H^2$ to $16H^2$. With proxy $H^2$, apply the self-normalized inequality with initial matrix $\lambda I$ and failure probability $\delta/\mathcal N_\varepsilon$ per center. Use the Gram determinant bound $\det\Lambda_k\le(\lambda+k)^d$ and take a finite union bound over the centers; each center event already holds for every $k$.

For simultaneous control of the remainder, the conditional-expectation versions must be compatible across all functions, not just almost surely for each fixed pair. For example, when $\mathcal S$ is standard Borel, fix a regular conditional distribution $\kappa_\tau(\omega,\cdot)$ of $x_\tau$ given $\mathcal F_{\tau-1}$ and use integration against it for every bounded measurable function. Linearity then gives the split pointwise. The centered remainder has magnitude at most $2\varepsilon$ at each time, so its Euclidean sum has norm at most $2k\varepsilon$. The largest eigenvalue of $\Lambda_k^{-1}$ is at most $1/\lambda$, and the discretization remainder bound gives $8k^2\varepsilon^2/\lambda$ including the factor of two. These arguments hold together on the single event where all features have norm at most one. For the target on a general measurable state space, a common-version argument or a hypothesis ensuring such versions is still needed; separate null sets for each $V$ do not suffice.

The application to the [LSVI-UCB](lsvi-ucb.md) value class also requires the covering argument in Lemma D.6. The class consists of functions $V(x)=\min\{H,\max_a[w^{\mathsf T}\phi(x,a)+\beta\sqrt{\phi(x,a)^{\mathsf T}\Lambda^{-1}\phi(x,a)}]\}$, with a finite nonempty action set, $\lVert\phi(x,a)\rVert_2\le1$, $\lVert w\rVert_2\le L$, $0\le\beta\le B$, and symmetric $\Lambda$ with $\lambda_{\min}(\Lambda)\ge\lambda>0$. Reparametrize by $M=\beta^2\Lambda^{-1}$, for which $\lVert M\rVert_F\le\sqrt d\,B^2/\lambda$, where $\lVert\cdot\rVert_F$ is the Frobenius norm. The stability estimate in equation (28) bounds the sup-norm change by the Euclidean change in $w$ plus the square root of the Frobenius change in $M$. Thus the parameter net radii are $\varepsilon/2$ and $\varepsilon^2/4$, respectively. The covering argument still needs the Euclidean ball bound $(1+2R/r)^n$ for radius-$r$ covers of a radius-$R$ ball in $\mathbb R^n$ (Lemma D.5), and valid net centers in the admissible parameter sets. Lemma D.6 gives $\log\mathcal N_\varepsilon\le d\log(1+4L/\varepsilon)+d^2\log(1+8\sqrt d\,B^2/(\lambda\varepsilon^2))$. To apply uniform concentration, the value functions being used must also satisfy $V(x)\ge-H$ at every state; the cap guarantees only $V(x)\le H$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125; journal version Mathematics of Operations Research 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. Numbers from arXiv:1907.05388v2: Lemma D.4 (statement and proof), Lemmas D.5 and D.6, Theorem D.3. <https://arxiv.org/abs/1907.05388v2>

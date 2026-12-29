# Uniform self-normalized bound over a value-function class

When the regression target $V(x_\tau)$ is itself chosen from data, the self-normalized bound must hold uniformly over a class $\mathcal{V}$ of bounded value functions; a cover of $\mathcal{V}$ in sup norm adds $\log \mathcal{N}_\varepsilon$ and a discretization term $8k^2\varepsilon^2/\lambda$.

**Statement.** Let $(x_\tau)_{\tau \ge 1}$ be a stochastic process on a state space $\mathcal{S}$ with filtration $(\mathcal{F}_\tau)_{\tau \ge 0}$, $x_\tau$ being $\mathcal{F}_\tau$-measurable. Let $(\phi_\tau)_{\tau \ge 1}$ be $\mathbb{R}^d$-valued with $\phi_\tau$ $\mathcal{F}_{\tau-1}$-measurable and $\lVert \phi_\tau \rVert_2 \le 1$, let $\lambda > 0$ and $\Lambda_k = \lambda I + \sum_{\tau=1}^{k} \phi_\tau \phi_\tau^{\mathsf T}$. Let $\mathcal{V}$ be a class of measurable functions $\mathcal{S} \to \mathbb{R}$ with $\sup_x |V(x)| \le H$ for $V \in \mathcal{V}$, and for $\varepsilon > 0$ let $\mathcal{N}_\varepsilon$ be the $\varepsilon$-covering number of $\mathcal{V}$ for $\mathrm{dist}(V,V') = \sup_x |V(x) - V'(x)|$: the least number of members of $\mathcal{V}$ such that every member of $\mathcal{V}$ is within $\varepsilon$ of one of them, assumed finite. Then for every $\delta > 0$, with probability at least $1-\delta$, for all $k \ge 0$ and all $V \in \mathcal{V}$,

$$
\Big\lVert \sum_{\tau=1}^{k} \phi_\tau \big\{ V(x_\tau) - \mathbb{E}[V(x_\tau) \mid \mathcal{F}_{\tau-1}] \big\} \Big\rVert^2_{\Lambda_k^{-1}} \le 4H^2 \Big[ \frac{d}{2} \log\Big(\frac{k+\lambda}{\lambda}\Big) + \log \frac{\mathcal{N}_\varepsilon}{\delta} \Big] + \frac{8 k^2 \varepsilon^2}{\lambda}.
$$

For each fixed $V$ the centred terms use the conditional expectation of that fixed $V$. Because the bound holds for all $V \in \mathcal{V}$ at once, the family of these sums may then be evaluated at a data-dependent choice such as $V = V^k_{h+1}$, computed from all episodes up to $k$; the choice is not moved inside the conditional expectation. That is why a bound for one fixed $V$ does not suffice.

## Depends on

- [Filtrations and stopping times](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Self-normalized bound for vector-valued martingales](self-normalized-bound-for-vector-martingales.md)
- [Centred conditional Hoeffding lemma](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/centred-conditional-hoeffding-lemma.md)
- [AM–GM inequality for real positive semidefinite matrices over an arbitrary finite index type](../../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/det-le-pow-trace-div-card.md), for $\det \Lambda_k \le (\lambda + k)^d$

## Remarks

The source's claims beyond the statement above.

- The source applies this to the class of LSVI-UCB value functions $V(\cdot) = \min\{\max_a [w^{\mathsf T}\phi(\cdot,a) + \beta \sqrt{\phi(\cdot,a)^{\mathsf T}\Lambda^{-1}\phi(\cdot,a)}], H\}$ with $\lVert w \rVert \le L$, $\beta \in [0,B]$, $\lambda_{\min}(\Lambda) \ge \lambda$, assuming $\lVert\phi(x,a)\rVert_2 \le 1$ at every state-action pair, whose log-covering number it bounds by $d \log(1 + 4L/\varepsilon) + d^2 \log(1 + 8 d^{1/2} B^2/(\lambda \varepsilon^2))$ (Lemma D.6, via the upper bound $(1 + 2R/\varepsilon)^d$ on the covering number of a Euclidean ball of radius $R$, Lemma D.5).

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125; journal version Mathematics of Operations Research 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. Numbers from arXiv:1907.05388v2: Lemma D.4 (statement and proof), Lemmas D.5 and D.6, Theorem D.3. <https://arxiv.org/abs/1907.05388v2>

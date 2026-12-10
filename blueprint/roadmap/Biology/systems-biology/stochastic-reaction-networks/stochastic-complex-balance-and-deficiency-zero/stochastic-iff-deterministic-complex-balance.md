# Stochastic iff deterministic complex balance

This page compares the stochastic and the deterministic notions of complex balance for a whole reaction system. It asks what stochastic complex balance says about the network, how it relates under mass action to complex balance of the deterministic system, and what the stationary distributions then are.

Let $\mathcal G = (\mathcal S, \mathcal C, \mathcal R)$ be a reaction network on species $S_1,\dots,S_n$, with complexes $y \in \mathcal C \subseteq \mathbb N^n$ and reactions $y \to y'$. It is modelled stochastically as a continuous-time Markov chain on $\mathbb N^n$ that jumps from $x$ to $x + y' - y$ at rate $\lambda_{y\to y'}(x)$ for each reaction $y \to y'$, where $\lambda_{y\to y'}(x) > 0$ if and only if $x \ge y$ (componentwise). Under mass action $\lambda_{y\to y'}(x) = \kappa_{y\to y'}\, x!/(x-y)!\,\mathbf 1_{\{x \ge y\}}$, with positive rate constants $\kappa = (\kappa_{y\to y'})$ and $x! = \prod_i x_i!$. A reaction is **active** on $x$ if $x \ge y$. A state $u$ is accessible from $x$ if a finite sequence of reactions, each active on the state where it occurs, carries $x$ to $u$. An **irreducible component** is a non-empty set $\Gamma \subseteq \mathbb N^n$ such that, for every $x \in \Gamma$, a state is accessible from $x$ if and only if it lies in $\Gamma$. For an irreducible component $\Gamma$, the **$\Gamma$-network** $\mathcal G_\Gamma = (\mathcal S_\Gamma, \mathcal C_\Gamma, \mathcal R_\Gamma)$ consists of the reactions active somewhere on $\Gamma$, with $\mathcal C_\Gamma$ their complexes; $\Gamma$ is **positive** if $\mathcal G_\Gamma = \mathcal G$. A stationary distribution $\pi_\Gamma$ on $\Gamma$ is **complex balanced** if, for every complex $y' \in \mathcal C_\Gamma$ and every $x \in \Gamma$,

$$\sum_{y \in \mathcal C_\Gamma} \pi_\Gamma(x - y' + y)\,\lambda_{y\to y'}(x - y' + y) = \sum_{y \in \mathcal C_\Gamma} \pi_\Gamma(x)\,\lambda_{y'\to y}(x),$$

i.e. the probability flux into states "at complex $y'$" balances the flux out, complex by complex. The system is **stochastically complex balanced** if some positive irreducible component carries a complex balanced stationary distribution.

A network is **weakly reversible** if every reaction lies on a closed directed path of its reaction graph, whose vertices are the complexes and whose edges are the reactions. The deterministic mass-action system $(\mathcal G,\kappa)$ is **complex balanced** if it has a positive complex balanced equilibrium, that is, a vector $c \in \mathbb R^n$ with positive entries such that, for every complex $y' \in \mathcal C$,

$$\sum_{y \in \mathcal C} \kappa_{y\to y'}\, c^{y} = \sum_{y \in \mathcal C} \kappa_{y'\to y}\, c^{y'},$$

where $c^y = \prod_i c_i^{y_i}$ and $\kappa_{y\to y'} = 0$ when $y \to y' \notin \mathcal R$. A distribution on $\Gamma$ is of the **product-Poisson form** with $c$ if

$$\pi_\Gamma(x) = M_\Gamma \prod_{i=1}^{n} \frac{c_i^{x_i}}{x_i!}, \qquad x \in \Gamma,$$

where the normalizing constant $M_\Gamma$ is the positive number that makes $\pi_\Gamma$ sum to one on $\Gamma$.

**Theorem.** A stochastically complex balanced system has a weakly reversible network. A mass-action system $(\mathcal G,\kappa)$ is stochastically complex balanced if and only if its deterministic mass-action system is complex balanced; then every irreducible component carries a unique stationary distribution, which is complex balanced and of the product-Poisson form with a positive complex balanced equilibrium $c$ of $(\mathcal G,\kappa)$.

## Expansion

For mass action, substituting the product-Poisson ansatz turns the stochastic equations into the deterministic complex-balance equations $\sum_{y\to y'} \kappa_{y\to y'} c^{y} = \sum_{y'\to y}\kappa_{y'\to y} c^{y'}$, giving the "if" direction (the Anderson–Craciun–Kurtz theorem).

## Sources

- Daniele Cappelletti, Carsten Wiuf, "Product-form Poisson-like distributions and complex balanced reaction systems", arXiv (2015). Corollary 4.4. <https://doi.org/10.48550/arXiv.1507.02195>. Published version: SIAM Journal on Applied Mathematics 76(1) (2016), 411–432, <https://doi.org/10.1137/15m1029916>; the locator above refers to the arXiv version.

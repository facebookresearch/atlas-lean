# Complex balanced distribution on a component

This page concerns one irreducible component of the state space of a stochastic reaction network. It asks what a complex balanced stationary distribution on that component says about the reactions active there, when such a distribution exists under mass-action kinetics, and what form it then takes.

Let $\mathcal G = (\mathcal S, \mathcal C, \mathcal R)$ be a reaction network on species $S_1,\dots,S_n$, with complexes $y \in \mathcal C \subseteq \mathbb N^n$ and reactions $y \to y'$. It is modelled stochastically as a continuous-time Markov chain on $\mathbb N^n$ that jumps from $x$ to $x + y' - y$ at rate $\lambda_{y\to y'}(x)$ for each reaction $y \to y'$, where $\lambda_{y\to y'}(x) > 0$ if and only if $x \ge y$ (componentwise). Under mass action $\lambda_{y\to y'}(x) = \kappa_{y\to y'}\, x!/(x-y)!\,\mathbf 1_{\{x \ge y\}}$, with positive rate constants $\kappa_{y\to y'}$ and $x! = \prod_i x_i!$. A reaction is **active** on $x$ if $x \ge y$. A state $u$ is accessible from $x$ if a finite sequence of reactions, each active on the state where it occurs, carries $x$ to $u$. An **irreducible component** is a non-empty set $\Gamma \subseteq \mathbb N^n$ such that, for every $x \in \Gamma$, a state is accessible from $x$ if and only if it lies in $\Gamma$. For an irreducible component $\Gamma$, the **$\Gamma$-network** $\mathcal G_\Gamma = (\mathcal S_\Gamma, \mathcal C_\Gamma, \mathcal R_\Gamma)$ consists of the reactions active somewhere on $\Gamma$, with $\mathcal C_\Gamma$ their complexes and $\mathcal S_\Gamma$ the species that appear in those complexes. A stationary distribution $\pi_\Gamma$ on $\Gamma$ is **complex balanced** if, for every complex $y' \in \mathcal C_\Gamma$ and every $x \in \Gamma$,

$$\sum_{y \in \mathcal C_\Gamma} \pi_\Gamma(x - y' + y)\,\lambda_{y\to y'}(x - y' + y) = \sum_{y \in \mathcal C_\Gamma} \pi_\Gamma(x)\,\lambda_{y'\to y}(x),$$

i.e. the probability flux into states "at complex $y'$" balances the flux out, complex by complex.

A network is **weakly reversible** if every reaction lies on a closed directed path of its reaction graph, whose vertices are the complexes and whose edges are the reactions. Under mass action, the **deterministic $\Gamma$-system** $(\mathcal G_\Gamma, \kappa_\Gamma)$ is the deterministic mass-action system with the reactions $\mathcal R_\Gamma$ and their rate constants $\kappa_\Gamma = (\kappa_{y\to y'})_{y\to y' \in \mathcal R_\Gamma}$. It is **complex balanced** if it has a positive complex balanced equilibrium, that is, a vector $c$ with positive entries $c_i$ for $S_i \in \mathcal S_\Gamma$ such that, for every complex $y' \in \mathcal C_\Gamma$,

$$\sum_{y \in \mathcal C_\Gamma} \kappa_{y\to y'}\, c^{y} = \sum_{y \in \mathcal C_\Gamma} \kappa_{y'\to y}\, c^{y'},$$

where $c^y = \prod_i c_i^{y_i}$ and $\kappa_{y\to y'} = 0$ when $y \to y' \notin \mathcal R_\Gamma$. A normalizing constant is the positive number that makes a distribution on $\Gamma$ sum to one.

**Theorem.** If an irreducible component $\Gamma$ carries a complex balanced stationary distribution, then $\mathcal G_\Gamma$ is weakly reversible. Under mass action, $\Gamma$ carries a complex balanced stationary distribution if and only if the deterministic $\Gamma$-system $(\mathcal G_\Gamma, \kappa_\Gamma)$ is complex balanced, and then

$$\pi_\Gamma(x) = M_\Gamma \prod_{i : S_i \in \mathcal S_\Gamma} \frac{c_i^{x_i}}{x_i!}, \qquad x \in \Gamma,$$

with $c$ a positive complex balanced equilibrium of the $\Gamma$-system and $M_\Gamma$ a normalizing constant.

## Expansion

Summing the stochastic complex-balance equations over $y'$ recovers the global balance equations, so a complex balanced distribution is automatically stationary. For mass action, substituting the product-Poisson ansatz turns the stochastic equations into the deterministic complex-balance equations $\sum_{y\to y'} \kappa_{y\to y'} c^{y} = \sum_{y'\to y}\kappa_{y'\to y} c^{y'}$, giving the "if" direction (the Anderson–Craciun–Kurtz theorem). For "only if", the stochastic equations evaluated at states $x$ just above each complex $y'$ force ratios $\pi_\Gamma(x + e_i)/\pi_\Gamma(x)$ to factor as $c_i/(x_i+1)$, from which $c$ is read off and shown to be complex balanced. Weak reversibility follows because complex-wise flux balance forbids complexes that receive flux but cannot return it.

## Sources

- Daniele Cappelletti, Carsten Wiuf, "Product-form Poisson-like distributions and complex balanced reaction systems", arXiv (2015). Theorem 4.3. <https://doi.org/10.48550/arXiv.1507.02195>. Published version: SIAM Journal on Applied Mathematics 76(1) (2016), 411–432, <https://doi.org/10.1137/15m1029916>; the locator above refers to the arXiv version.

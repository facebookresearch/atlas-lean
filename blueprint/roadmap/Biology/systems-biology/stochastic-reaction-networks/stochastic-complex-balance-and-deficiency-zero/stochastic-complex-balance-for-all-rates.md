# Stochastic complex balance for all rates

This page asks which reaction networks are stochastically complex balanced under mass-action kinetics whatever positive rate constants are chosen. It characterises them by structural properties of the network alone.

Let $\mathcal G = (\mathcal S, \mathcal C, \mathcal R)$ be a reaction network on species $S_1,\dots,S_n$, with complexes $y \in \mathcal C \subseteq \mathbb N^n$ and reactions $y \to y'$. It is modelled stochastically as a continuous-time Markov chain on $\mathbb N^n$ that jumps from $x$ to $x + y' - y$ for each reaction $y \to y'$ at the mass-action rate $\lambda_{y\to y'}(x) = \kappa_{y\to y'}\, x!/(x-y)!\,\mathbf 1_{\{x \ge y\}}$, with $x! = \prod_i x_i!$ and $x \ge y$ componentwise. Here $\kappa = (\kappa_{y\to y'})_{y\to y' \in \mathcal R}$ is the vector of positive rate constants, and "every choice of $\kappa$" means every such vector. A reaction is **active** on $x$ if $x \ge y$. A state $u$ is accessible from $x$ if a finite sequence of reactions, each active on the state where it occurs, carries $x$ to $u$. An **irreducible component** is a non-empty set $\Gamma \subseteq \mathbb N^n$ such that, for every $x \in \Gamma$, a state is accessible from $x$ if and only if it lies in $\Gamma$. For an irreducible component $\Gamma$, the **$\Gamma$-network** $\mathcal G_\Gamma = (\mathcal S_\Gamma, \mathcal C_\Gamma, \mathcal R_\Gamma)$ consists of the reactions active somewhere on $\Gamma$, with $\mathcal C_\Gamma$ their complexes; $\Gamma$ is **positive** if $\mathcal G_\Gamma = \mathcal G$. A stationary distribution $\pi_\Gamma$ on $\Gamma$ is **complex balanced** if, for every complex $y' \in \mathcal C_\Gamma$ and every $x \in \Gamma$,

$$\sum_{y \in \mathcal C_\Gamma} \pi_\Gamma(x - y' + y)\,\lambda_{y\to y'}(x - y' + y) = \sum_{y \in \mathcal C_\Gamma} \pi_\Gamma(x)\,\lambda_{y'\to y}(x),$$

i.e. the probability flux into states "at complex $y'$" balances the flux out, complex by complex. The system is **stochastically complex balanced** if some positive irreducible component carries a complex balanced stationary distribution.

A network is **weakly reversible** if every reaction lies on a closed directed path of its reaction graph, whose vertices are the complexes and whose edges are the reactions. The **deficiency** of $\mathcal G$ is $|\mathcal C| - \ell - s$, where $|\mathcal C|$ is the number of complexes, $\ell$ is the number of linkage classes (connected components of the reaction graph), and $s$ is the dimension of the stoichiometric subspace spanned by the reaction vectors $y' - y$ for $y \to y' \in \mathcal R$.

**Theorem.** Let $(\mathcal G,\kappa)$ be a stochastic mass-action system. Then $(\mathcal G,\kappa)$ is stochastically complex balanced for every choice of $\kappa$ if and only if $\mathcal G$ is weakly reversible with deficiency zero.

## Sources

- Daniele Cappelletti, Carsten Wiuf, "Product-form Poisson-like distributions and complex balanced reaction systems", arXiv (2015). Corollary 4.5. <https://doi.org/10.48550/arXiv.1507.02195>. Published version: SIAM Journal on Applied Mathematics 76(1) (2016), 411–432, <https://doi.org/10.1137/15m1029916>; the locator above refers to the arXiv version.

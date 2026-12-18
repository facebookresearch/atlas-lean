# Cappelletti–Wiuf Product-Form Characterization Theorem

A stochastic mass-action system is stochastically complex balanced, with a Poisson product-form stationary measure, exactly when the deterministic system is complex balanced; every deficiency-zero network, weakly reversible or not, has product-form Poisson-like stationary distributions on its irreducible components.

Fix species $X_1,\dots,X_n$. A reaction network is a finite set $\mathcal{R}$ of reactions $y\to y'$ between complexes $y\neq y'$ in $\mathbb{Z}_{\ge 0}^n$. For rate constants $\kappa\in\mathbb{R}_{>0}^{\mathcal{R}}$ the mass-action system is

$$
\dot x=f_\kappa(x)=\sum_{y\to y'\in\mathcal{R}}\kappa_{y\to y'}\,x^{y}\,(y'-y),\qquad x^{y}=\prod_{i=1}^{n}x_i^{y_i},
$$

with the convention $0^0=1$. The stoichiometric subspace is $S=\mathrm{span}\{y'-y:y\to y'\in\mathcal{R}\}$, and the stoichiometric compatibility class of $x_0\in\mathbb{R}^n_{\ge 0}$ is $P_{x_0}=(x_0+S)\cap\mathbb{R}^n_{\ge 0}$.

A point $c\in\mathbb{R}^n_{>0}$ is a complex-balanced equilibrium if for every complex $\eta$

$$
\sum_{y\to\eta\in\mathcal{R}}\kappa_{y\to\eta}\,c^{y}=\sum_{\eta\to y'\in\mathcal{R}}\kappa_{\eta\to y'}\,c^{\eta},
$$

and the system is complex balanced if such a $c$ exists. By the Horn–Jackson theorem every positive equilibrium of a complex-balanced system is then complex balanced, and each set $(x_0+S)\cap\mathbb{R}^n_{>0}$ contains exactly one of them.

The stochastic mass-action model of the network is the continuous-time Markov chain on $\mathbb{Z}^n_{\ge 0}$ that jumps from $x$ to $x+y'-y$ with rate $\lambda_{y\to y'}(x)=\kappa_{y\to y'}\prod_{i=1}^{n}\frac{x_i!}{(x_i-y_i)!}$ when $x\ge y$ coordinatewise, and with rate $0$ otherwise. An irreducible component is a closed communicating class of this chain. For $c\in\mathbb{R}^n_{>0}$ the Poisson product-form measure is $\pi_c(x)=\prod_{i=1}^{n}c_i^{x_i}/x_i!$, and a distribution on a component $\Gamma$ is product-form Poisson-like if it equals $M_\Gamma\pi_c$ on $\Gamma$ for some $c\in\mathbb{R}^n_{>0}$ and normalizing constant $M_\Gamma>0$. A measure $\pi$ on $\mathbb{Z}^n_{\ge 0}$ satisfies the stochastic complex-balance equations if for every complex $\eta$ and every state $x$

$$
\pi(x)\sum_{\eta\to y'\in\mathcal{R}}\lambda_{\eta\to y'}(x)=\sum_{y\to\eta\in\mathcal{R}}\pi(x+y-\eta)\,\lambda_{y\to\eta}(x+y-\eta),
$$

where terms with $x+y-\eta\notin\mathbb{Z}^n_{\ge 0}$ are omitted; summing over $\eta$ shows that such a $\pi$ is a stationary measure.

**Theorem.** (a) The following are equivalent: the deterministic system $(\mathcal{R},\kappa)$ is complex balanced; and there is a measure $\pi$ on $\mathbb{Z}^n_{\ge 0}$ with $\pi(x)>0$ for all $x$ that satisfies the stochastic complex-balance equations. In that case $\pi_c$ satisfies these equations for every positive complex-balanced equilibrium $c$, and on every irreducible component $\Gamma$ the normalized restriction of $\pi_c$ is a stationary distribution that is product-form Poisson-like.

(b) If the network has deficiency zero, whether or not it is weakly reversible, then for every choice of rate constants the stochastic system has a product-form Poisson-like stationary distribution on every irreducible component.

(c) Conversely, the source gives sufficient structural conditions under which the existence of a product-form Poisson-like stationary distribution on a single irreducible component, or on all of them, forces the deterministic system to be complex balanced.

## Context

The Anderson–Craciun–Kurtz theorem shows that deterministic complex balance yields Poisson product-form stationary distributions; this result supplies the converse characterization and a stochastic deficiency-zero theorem, tightly linking stochastic and deterministic reaction network theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

The forward direction of (a) is the Anderson–Craciun–Kurtz computation: inserting $\pi_c$ into the complex-wise balance equations reduces them, after cancelling the factorial factors, to the deterministic complex-balance identities for $c$. For the converse one evaluates the stochastic complex-balance equations at states with few molecules and along rays, deducing first that ratios $\pi(x+e_i)/\pi(x)$ have Poisson form and then that the resulting $c$ satisfies the deterministic complex-balance equations. For (b) one uses that a deficiency-zero network is, after discarding reactions that cannot fire on a component, a union of complex-balanced pieces whose terminal structure yields product-form solutions of the global balance equations on each component. Needed sub-lemmas: the factorial identity behind the Anderson–Craciun–Kurtz computation, the structure of irreducible components of the jump chain, the deficiency-zero decomposition into terminal strong linkage classes, and normalizability of $\pi_c$ on infinite components.

## Sources

- D. Cappelletti and C. Wiuf, Product-form Poisson-like distributions and complex balanced reaction systems, SIAM J. Appl. Math. 76 (2016) 411–432, [doi:10.1137/15m1029916](https://doi.org/10.1137/15m1029916)

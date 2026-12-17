# Product-form Poisson-like stationary distributions of positive-deficiency stochastic reaction networks

Open problem posed by Cappelletti and Wiuf: if a stochastic mass-action system has a product-form Poisson-like stationary distribution on an irreducible component for every choice of rate constants, decide whether there exists an equivalent weakly reversible deficiency-zero description of the system on that component, as holds in their examples.

A reaction network $G = (\mathcal X, \mathcal C, \mathcal R)$ has species $X_1, \dots, X_n$, complexes $\mathcal C \subset \mathbb Z_{\ge 0}^n$ and reactions $y \to y'$ with $y \ne y'$. Its deficiency is $\delta = m - \ell - s$, where $m = |\mathcal C|$, $\ell$ is the number of linkage classes (connected components of the undirected reaction graph) and $s$ is the dimension of the stoichiometric subspace $\operatorname{span}\{y' - y\}$; $G$ is weakly reversible if every reaction lies on a directed cycle. For rate constants $\kappa \in \mathbb R_{>0}^{\mathcal R}$ the stochastic mass-action system is the continuous-time Markov chain on $\mathbb Z_{\ge 0}^n$ that jumps from $x$ to $x + y' - y$ at rate

$$\lambda_{y \to y'}(x) = \begin{cases} \kappa_{y \to y'} \prod_{i=1}^n \dfrac{x_i!}{(x_i - y_i)!} & \text{if } x \ge y \text{ componentwise}, \\ 0 & \text{otherwise.} \end{cases}$$

A reaction is active on $x$ when $x \ge y$; $u$ is accessible from $x$ if a sequence of reactions, each active when applied, leads from $x$ to $u$. An irreducible component is a nonempty $\Gamma \subseteq \mathbb Z_{\ge 0}^n$ such that for all $x \in \Gamma$ and all $u$, $u$ is accessible from $x$ exactly when $u \in \Gamma$ (source, Definitions 4 and 5); these sets depend on $G$ only. A distribution on $\Gamma$ is product-form Poisson-like if

$$\pi_\Gamma(x) = M_\Gamma \prod_{i=1}^n \frac{c_i^{x_i}}{x_i!}, \qquad x \in \Gamma,$$

for some $c \in \mathbb R_{>0}^n$ and normalizing constant $M_\Gamma > 0$ (source, form (4.3)). The $\Gamma$-system is the subsystem made of the reactions active somewhere on $\Gamma$ (source, Definition 7).

In its Section 7 the source asks the following. Suppose that for some irreducible component $\Gamma$ and for every $\kappa$ the chain has a stationary distribution on $\Gamma$ of the form above, where $c$ may depend on $\kappa$. The $\Gamma$-system itself need not be weakly reversible of deficiency zero (the source's Example 5, a weakly reversible network of positive deficiency), but in that example the chain on each irreducible component has the same jump rates as a weakly reversible deficiency-zero system whose rate constants depend on the component. The source states that whether such an equivalent description always exists remains open; the question is read here for the component $\Gamma$ on which the product-form hypothesis holds.

## What would settle it

A proof that every system with the stated property admits, on the component $\Gamma$ and for every $\kappa$, a weakly reversible deficiency-zero stochastic mass-action system with the same jump rates on $\Gamma$ (in the sense of the source's Example 5); or an explicit network, an irreducible component and a proof that the product-form property holds there for every $\kappa$ while no such equivalent description exists.

## Status

Status (as of 2026-12-12): Open problem as posed by Cappelletti and Wiuf (2016, Section 7). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

In the same work, Cappelletti and Wiuf prove that a mass-action system is stochastically complex balanced if and only if it is complex balanced (Corollary 4.4), that this holds for every choice of rate constants exactly when the network is weakly reversible of deficiency zero (Corollary 4.5), that every deficiency-zero network, complex balanced or not, has product-form Poisson-like stationary distributions on all irreducible components (Abstract, and Theorem 4.6 with form (4.6), a product over the species of the terminal subnetwork with $c$ a positive complex balanced equilibrium of the terminal system), and that for an almost essential network a single vector $c$ gives a stationary distribution of the form above on all irreducible components if and only if $c$ is a complex balanced equilibrium (Theorem 5.1); they give only sufficient conditions for the converse direction on a single component. Anderson, Craciun and Kurtz earlier proved the product-form result for complex balanced systems (source Theorem 4.1).

## Depends on

- [Stochastic deficiency zero theorem](../stochastic-complex-balance-and-deficiency-zero/stochastic-deficiency-zero-theorem.md)
- [Stochastic complex balance is equivalent to deterministic complex balance](../stochastic-complex-balance-and-deficiency-zero/stochastic-complex-balance-is-equivalent-to-deterministic-complex-balance.md)

## Proof depends on

None.

## Expansion

A formal statement defines reaction networks with deficiency and weak reversibility, the stochastic mass-action generator with the indicator convention above, accessibility and irreducible components, product-form Poisson-like distributions, and a predicate `EquivalentWRDefZero G κ Γ` saying that the jump rates of the chain on `Γ` coincide with those of some weakly reversible deficiency-zero mass-action system on `Γ`. The open problem is the proposition `(∀ κ, ∃ c, IsStationaryOn G κ Γ (poissonLike c)) → ∀ κ, EquivalentWRDefZero G κ Γ`, or a counterexample.

## Sources

- D. Cappelletti and C. Wiuf, *Product-form Poisson-like distributions and complex balanced reaction systems*, SIAM Journal on Applied Mathematics 76 (2016), 411–432, <https://doi.org/10.1137/15m1029916>; locators (Definitions 4 to 7, form (4.3), Theorems 4.1, 4.6 (form (4.6)) and 5.1, Corollaries 4.4 and 4.5, Example 5, Section 7) follow arXiv:1507.02195v3 <https://arxiv.org/abs/1507.02195v3>.
- D. F. Anderson, G. Craciun and T. G. Kurtz, *Product-form stationary distributions for deficiency zero chemical reaction networks*, Bulletin of Mathematical Biology 72 (2010), 1947–1970. <https://doi.org/10.1007/s11538-010-9517-4>

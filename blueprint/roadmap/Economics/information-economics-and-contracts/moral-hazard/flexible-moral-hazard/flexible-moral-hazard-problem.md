# Flexible moral hazard problem

Let $X \subset \mathbb{R}_+$ be compact and let $\mathcal{M}$ be the set of Borel probability measures on $X$. An agent can produce any output distribution $\mu \in \mathcal{M}$ at cost $C(\mu)$, where $C : \mathcal{M} \to \mathbb{R}_+$ is weak\*-continuous and convex. His utility from money $u : \mathbb{R}_+ \to \mathbb{R}$ is strictly increasing, continuous and unbounded, with $u(0) = 0$. A *wage contract* is a measurable $w : X \to \mathbb{R}_+$ with $\sup w(X) < \infty$ (limited liability and boundedness); $\mathcal{W}$ is the set of contracts. Given $w$, choosing $\mu$ gives the agent

$$
U(\mu, w) = \int_X u(w(x))\, \mu(dx) - C(\mu) .
$$

A distribution $\mu$ is *$w$-incentive compatible* ($w$-IC) if $\mu$ maximizes $U(\cdot, w)$ over $\mathcal{M}$, and *implementable* if it is $w$-IC for some $w \in \mathcal{W}$.

Two further conditions on the cost recur:

- *monotonicity*: $C(\mu) \ge C(\mu')$ whenever $\mu$ first-order stochastically dominates $\mu'$, that is, $\mu(X \cap (-\infty, x]) \le \mu'(X \cap (-\infty, x])$ for every real $x$;
- *smoothness*: $C$ is Gateaux differentiable, that is, every $\mu$ admits a continuous $c_\mu : X \to \mathbb{R}$ with

$$
\lim_{\epsilon \searrow 0} \frac{1}{\epsilon}\bigl(C(\mu + \epsilon(\mu' - \mu)) - C(\mu)\bigr) = \int_X c_\mu\, d(\mu' - \mu)
$$

for every $\mu' \in \mathcal{M}$. The derivative $c_\mu$ is determined up to an additive constant: if $c$ and $c'$ both qualify, then $\int_X (c - c')\, d(\mu' - \mu) = 0$ for all $\mu'$, and taking $\mu' = \delta_x$ shows that $c - c'$ is constant.

Unlike the classical model, where effort moves output within a fixed parametric family, here the agent chooses the whole distribution, and the cost function encodes how hard each distribution is to produce.

## Expansion

Statement prerequisites:

None: the statement introduces every object it uses.

Proof prerequisites:

None: a definition has no proof.

## Sources

- G. Georgiadis, D. Ravid and B. Szentes, "Flexible moral hazard problems", *Econometrica* 92(2) (2024), 387–409, <https://doi.org/10.3982/ecta21383>: Section 2 (model, Assumptions 1 and 2, $w$-incentive compatibility). Read in the authors' accepted manuscript, identified as such by its repository cover sheet; the published abstract states the same model and main result.

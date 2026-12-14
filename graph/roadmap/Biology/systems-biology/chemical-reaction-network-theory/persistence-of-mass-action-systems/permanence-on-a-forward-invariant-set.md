# Permanence on a forward invariant set

Let $D\subseteq\mathbb R_{\geq0}^d$ be a forward invariant set for a $d$-dimensional dynamical system. Write $x(t)=(x_1(t),\ldots,x_d(t))$ for a forward trajectory. The system is permanent on $D$ if there exists $\epsilon>0$ such that every forward trajectory with $x(0)\in D\cap\mathbb R_{>0}^d$ satisfies, for every $i\in\{1,\ldots,d\}$,

$$
\epsilon<\liminf_{t\to\infty}x_i(t)
\quad\text{and}\quad
\limsup_{t\to\infty}x_i(t)<1/\epsilon.
$$

The same $\epsilon$ applies to all these initial conditions. In the source's compact-set formulation, there is one compact set $K\subset\mathbb R_{>0}^d$ such that each such trajectory eventually stays in $K$; the entry time may depend on the trajectory. If $D\cap\mathbb R_{>0}^d$ is empty, the requirement on trajectories is vacuous.

## Sources

G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355). Locators refer to the [arXiv copy](https://arxiv.org/abs/1010.3050).

Section 2.3, Definition 2.9 and the paragraph following it, PDF p. 5:

> In other words, a dynamical system is permanent on a forward invariant set $D\subseteq \mathbb R^d_{\ge 0}$ if there is a compact set $K\subset \mathbb R_{> 0}^d$ such that any forward trajectory with positive initial condition $c_0\in D$ ends up in $K$.

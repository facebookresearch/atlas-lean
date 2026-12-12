# Sontag Deficiency-Zero Stability for Non-Mass-Action Kinetics

For weakly reversible deficiency-zero networks with rates given by products of increasing functions of the reactant concentrations, each positive stoichiometric class contains exactly one positive equilibrium, which is asymptotically stable relative to its class via an integral-of-log Lyapunov function.

Fix species $X_1,\dots,X_n$. A reaction network is a finite set $\mathcal{R}$ of reactions $y\to y'$ between complexes $y\neq y'$ in $\mathbb{Z}_{\ge 0}^n$. For rate constants $\kappa\in\mathbb{R}_{>0}^{\mathcal{R}}$ the mass-action system is

$$
\dot x=f_\kappa(x)=\sum_{y\to y'\in\mathcal{R}}\kappa_{y\to y'}\,x^{y}\,(y'-y),\qquad x^{y}=\prod_{i=1}^{n}x_i^{y_i},
$$

with the convention $0^0=1$. The stoichiometric subspace is $S=\mathrm{span}\{y'-y:y\to y'\in\mathcal{R}\}$, and the stoichiometric compatibility class of $x_0\in\mathbb{R}^n_{\ge 0}$ is $P_{x_0}=(x_0+S)\cap\mathbb{R}^n_{\ge 0}$.

Assume the network is weakly reversible (each reaction lies on a directed cycle of the reaction graph) and has deficiency $\delta=m-\ell-\dim S=0$, where $m$ is the number of complexes and $\ell$ the number of linkage classes. For each species let $\theta_i:[0,\infty)\to[0,\infty)$ be continuous and strictly increasing, $C^1$ on $(0,\infty)$, with $\theta_i(0)=0$ and $\theta_i(s)\to\infty$ as $s\to\infty$. Writing $\theta(x)^{y}=\prod_i\theta_i(x_i)^{y_i}$, the generalized kinetics is

$$
\dot x=\sum_{y\to y'\in\mathcal{R}}\kappa_{y\to y'}\,\theta(x)^{y}\,(y'-y),
$$

which reduces to mass action when $\theta_i(s)=s$.

**Theorem.** For every $\kappa\in\mathbb{R}^{\mathcal{R}}_{>0}$ and every $x_0\in\mathbb{R}^n_{>0}$, the set $(x_0+S)\cap\mathbb{R}^n_{>0}$ contains exactly one equilibrium $\bar x$. For

$$
V(x)=\sum_{i=1}^{n}\int_{\bar x_i}^{x_i}\ln\frac{\theta_i(u)}{\theta_i(\bar x_i)}\,du ,\qquad x\in\mathbb{R}^n_{>0},
$$

the derivative along solutions satisfies $\dot V(x)\le 0$, with equality only at equilibria, and $\bar x$ is asymptotically stable relative to $(x_0+S)\cap\mathbb{R}^n_{>0}$. As an application, in McKeithan's kinetic proofreading model of T-cell receptor signaling, $T+M\rightleftharpoons C_0\to C_1\to\cdots\to C_N$ with $C_i\to T+M$ for $i=0,\dots,N$, which is weakly reversible with deficiency zero, every positive solution converges to the unique positive equilibrium of its class.

## Context

The deficiency-zero theorem was originally tied to mass action; this result shows that its uniqueness and stability conclusions depend only on monotone structure of the rates, and it supplied the first global convergence proof for the kinetic proofreading model of immune receptor signaling.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the variables $z=\theta(x)$ the equilibrium equations are those of a mass-action system, so by the deficiency-zero theorem the equilibria are exactly the points with $\ln\theta(x)-\ln\theta(\bar x)\in S^{\perp}$; since $\nabla V(x)=\ln(\theta(x)/\theta(\bar x))$ coordinatewise, these are the critical points of $V$ on a class, and strict convexity of $V$ (its gradient is strictly increasing in each coordinate) gives uniqueness, while coercivity from $\theta_i\to\infty$ and the infinite inward slope at faces from $\theta_i(0)=0$ give existence in each positive class. The dissipation $\dot V=\sum\kappa_{y\to y'}\theta(x)^{y}(y'-y)\cdot\ln(\theta(x)/\theta(\bar x))\le 0$ is the Horn–Jackson inequality in the $z$ variables. For the proofreading model, global convergence additionally uses a siphon analysis excluding boundary $\omega$-limit points. Needed sub-lemmas: the mass-action deficiency-zero theorem, the change of variables $z=\theta(x)$, strict convexity and coercivity of $V$ on a class, and the boundary analysis for the proofreading network.

## Sources

- E. D. Sontag, Structure and stability of certain chemical networks and applications to the kinetic proofreading model of T-cell receptor signal transduction, IEEE Trans. Automat. Control 46 (2001) 1028–1047, [doi:10.1109/9.935056](https://doi.org/10.1109/9.935056)

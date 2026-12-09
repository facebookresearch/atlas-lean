# RFM down-regulation optima are extreme points

This page concerns minimising the steady-state production rate of the ribosome flow model over a set of feasible transition rates, in particular under a fixed total reduction budget. It asks which feasible rates can be optimal and how an optimum can be computed.

**Model.** The ribosome flow model (RFM) with $n$ sites has normalised ribosome densities $x_i(t) \in [0,1]$ and positive transition rates $\lambda_0$ (initiation), $\lambda_1, \dots, \lambda_{n-1}$ (elongation) and $\lambda_n$ (exit):

$$\dot x_i = \lambda_{i-1} x_{i-1}(1 - x_i) - \lambda_i x_i (1 - x_{i+1}), \qquad i = 1,\dots,n,$$

with the conventions $x_0 \equiv 1$, $x_{n+1} \equiv 0$. The unit cube is invariant, there is a unique globally asymptotically stable steady state $e(\lambda) \in (0,1)^n$, and the production rate $R(t) = \lambda_n x_n(t)$ converges to $R(\lambda) = \lambda_n e_n(\lambda)$.

**Spectral facts used.** $R(\lambda) = \zeta^{-2}$, where $\zeta$ is the largest eigenvalue of the $(n+2) \times (n+2)$ symmetric tridiagonal matrix with zero diagonal and off-diagonal entries $\lambda_0^{-1/2}, \dots, \lambda_n^{-1/2}$. Consequently $R$ is positively homogeneous of degree one, strictly increasing in every rate, concave, and strictly quasi-concave on $\mathbb R^{n+1}_{>0}$ (the source prints strictly concave, though degree-one homogeneity makes $R$ linear along rays through the origin; strict quasi-concavity follows from strict convexity of $\zeta = R^{-1/2}$). The sensitivities $s_i = \partial R / \partial \lambda_i$ are computable from the Perron eigenvector.

**Problem (budgeted down-regulation).** Given rates $\lambda = (\lambda_0, \dots, \lambda_n)$ and a total reduction budget $b > 0$ small enough that all reduced rates stay positive, minimise $R(\eta)$ over the simplex $\Omega = \{\lambda - v : v \in \mathbb R^{n+1}_{\ge 0},\ \sum_i v_i = b\}$, whose vertices are $\lambda - b\, e_i$, $i = 0, \dots, n$. Here $e_i$ is the vector with entry $1$ in coordinate $i$ and $0$ elsewhere (coordinates indexed $0, \dots, n$). An optimum of the budgeted problem is a minimiser of $R$ over $\Omega$. An extreme point of a convex set is a point of the set that cannot be written as $t a + (1-t) c$ with $a \ne c$ in the set and $0 < t < 1$.

**Theorem.** For any compact convex feasible set of rates in $\mathbb R^{n+1}_{>0}$, every minimiser of $R$ is an extreme point; in particular every optimum of the budgeted problem reduces a single rate by the whole budget $b$. Hence the budgeted problem is solved exactly by evaluating $R$ at the $n+1$ vertices $\lambda - b\, e_i$.

## Expansion

A strictly quasi-concave function attains its minimum over a compact convex set only at extreme points (otherwise write the minimiser as $t a + (1-t) c$ with $a \ne c$ and $0 < t < 1$, giving $R(t a + (1-t) c) > \min(R(a), R(c))$). On the simplex $\Omega$ the candidates are therefore the $n+1$ vertices $\lambda - b\, e_i$. Concavity gives only $R(\lambda - b\, e_i) \le R(\lambda) - b\, s_i(\lambda)$, which does not rank two vertices for general admissible budgets.

## Sources

- Y. Zarai, M. Margaliot, T. Tuller, "Optimal down regulation of mRNA translation", *Scientific Reports* (2017), section "Main Results", Proposition 1 and the discussion of Problem 2 after it, <https://doi.org/10.1038/srep41243> (PMC5264618).

# Schwartz space

- [Schwartz inv Norm integrable](schwartz-inv-norm-integrable.md)
- [Schwartz coulomb Kernel integrable](schwartz-coulomb-kernel-integrable.md)
- [The Gaussian is a Schwartz function](gaussian-mem-schwartz.md)
- [Polynomial decay of Schwartz maps and their derivatives](polynomial-decay-of-schwartz-maps-and-their-derivatives.md)
- [Linear maps on Schwartz space commuting with $x$ and $d/dx$ are scalars](exists-eq-smul-of-comp-mul-eq-of-comp-de.md)
- [Oscillation and delta limits on Schwartz tests](oscillation-and-delta-limits-on-schwartz-tests/README.md)

## Why limits of Schwartz functions still decay rapidly

A uniform limit of rapidly decreasing functions need not decrease rapidly. For a sequence to be Cauchy in Schwartz space it must control every derivative, with every polynomial weight, **uniformly in the point**. This stronger condition makes Schwartz space complete.

For scalar functions on $\mathbb R^d$ use the seminorms

$$
p_{k,\alpha}(u)=\sup_{x\in\mathbb R^d}(1+|x|)^k|\partial^\alpha u(x)|,
\qquad k\in\mathbb N,\quad \alpha\in\mathbb N^d.
$$

Suppose $(u_n)$ is Cauchy for every one of them. Taking $k=0$, each derivative $\partial^\alpha u_n$ converges uniformly to a bounded continuous function $v_\alpha$. The limits are still successive derivatives. Indeed, in the identity

$$
\partial^\alpha u_n(x+t e_j)-\partial^\alpha u_n(x) =
\int_0^t \partial^{\alpha+e_j}u_n(x+s e_j)\,ds,
$$

pass to the limit on the fixed segment. The integrand now is continuous, so differentiation in $t$ at zero gives $\partial_j v_\alpha=v_{\alpha+e_j}$. Thus $u=v_0$ is smooth and has the prescribed derivatives.

For general $k$, the functions $(1+|x|)^k\partial^\alpha u_n(x)$ are also uniformly Cauchy in the complete space of bounded continuous functions. Their uniform limit must equal $(1+|x|)^k v_\alpha(x)$ pointwise. It is bounded, so $u$ is a Schwartz function; uniform convergence gives $p_{k,\alpha}(u_n-u)\to0$. The countable family of seminorms separates points and defines a locally convex metrizable topology, so this proves that Schwartz space is Fréchet. Completeness here concerns all weights and all derivatives, not just the sup norm or a fixed number of derivatives.

Source: Frédéric Paulin, [*Topologie, analyse et calcul différentiel*, §5.1, example (2), pp. 144–145](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=144).

## Nonnormability in positive dimension

### Why no norm gives the Schwartz topology

The sup norm $p_{0,0}$ is a continuous norm on $\mathcal S(\mathbb R^d,\mathbb K)$. But when $d\ge 1$ and $\mathbb K=\mathbb R$ or $\mathbb C$, **no norm induces the Schwartz topology**. The distinction is what its small balls can control. A norm inducing the topology would have a bounded open unit ball: for any neighbourhood $V$ of zero, a sufficiently small positive multiple of that ball would lie in $V$.

Take any Schwartz neighbourhood $U$ of zero. It contains a basic neighbourhood given by finitely many bounds $p_{k_j,\alpha_j}(u)<\varepsilon_j$, all $\varepsilon_j>0$, with the weights $(1+|x|)^{k_j}$ used above. Put $M=\max(\{0\}\cup\{k_j\})$. Choose a real smooth bump $\phi$ supported in the unit ball with $\phi(0)=1$; for complex scalars, regard the same bump as complex-valued. For $R\ge1$ translate it along the first coordinate and reduce its amplitude:

$$
u_R(x)=c(1+R)^{-M}\phi(x-Re_1).
$$

Each $u_R$ is smooth with compact support. On its support $1+|x|\le R+2\le 2(1+R)$, so $p_{k_j,\alpha_j}(u_R)\le c\,2^M\|\partial^{\alpha_j}\phi\|_\infty$. Choose $c>0$ once, small enough to meet all the bounds. Then every $u_R$ lies in $U$. Yet evaluating at $Re_1$ gives $p_{M+1,0}(u_R)\ge c(1+R)$. The finite list has not controlled even the next weight on the function itself.

In particular, for the fixed neighbourhood $V=\{u:p_{M+1,0}(u)<1\}$, **no nonzero scalar** $\lambda$ satisfies $\lambda U\subset V$: for any such $\lambda$, take $R$ large enough that $|\lambda|c(1+R)\ge1$. This includes the positive rescalings $1/(n+1)$ over either scalar field. Thus every zero-neighbourhood fails to be bounded, ruling out a compatible norm, not the existence of continuous norms. The dimension hypothesis matters: on $\mathbb R^0$ a function is just one scalar and its absolute value does induce the topology.

Source: Frédéric Paulin, [*Topologie, analyse et calcul différentiel*, §1.3, pp. 19–20](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=19): the real-valued example and exercise E.7(2–3). The translated-bump argument also works for complex-valued functions of real variables.

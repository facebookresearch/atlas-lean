# The separating test-function metric for the lookdown limit

Let $E$ be a nonempty complete separable metric space, and let $\mathcal P(E)$ be the set of Borel probability measures on $E$. Let $(P_t)_{t\ge 0}$ be a time-homogeneous Markov transition family: each $P_t(x,\cdot)$ is a probability measure, $x\mapsto P_t(x,A)$ is Borel for every Borel set $A\subseteq E$, $P_0(x,\cdot)$ is the unit mass at $x$, and $P_{s+t}(x,A)=\int_E P_t(y,A)P_s(x,dy)$ for $s,t\ge 0$. Write $T_t f(x)=\int_E f(y)P_t(x,dy)$. The domain $\mathcal D(B)$ of the weak generator consists of the bounded Borel functions $f:E\to\mathbb R$ for which $(T_t f-f)/t$ has a pointwise limit as $t\downarrow 0$ and is uniformly bounded over $x\in E$ and all sufficiently small $t>0$; $Bf$ is that limit. Given a sequence $(f_k)_{k\ge 1}$ in $\mathcal D(B)$ with $\sup_{x\in E}|f_k(x)|\le 1$ for each $k$, assume it separates $\mathcal P(E)$: if two probability measures have the same integrals of every $f_k$, they are equal. For this given sequence, define the metric on $\mathcal P(E)$ by

$$
\rho_B(\mu,\nu)=\sum_{k=1}^{\infty}2^{-k}\left|\int_E f_k\,d\mu-\int_E f_k\,d\nu\right|.
$$

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

None.

## Sources

- P. Donnelly and T. G. Kurtz, “Particle representations for measure-valued population models,” The Annals of Probability 27 (1999), 166–205, doi:10.1214/aop/1022677258, Section 1.3, equation (1.1), pp. 169–170.

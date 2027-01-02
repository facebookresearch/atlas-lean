# Browning-Chiappori collective Slutsky decomposition

The demand of a two-person household that always reaches a Pareto-efficient allocation has a pseudo-Slutsky matrix equal to a symmetric negative semidefinite matrix plus a matrix of rank at most one.

**Setting.** Fix $n\ge2$ goods. Members $A$ and $B$ have $C^2$ strictly concave utilities $u^A,u^B$ on an open convex set $X\subseteq\mathbb{R}^n_{++}$ of household bundles, allowing consumption externalities. A $C^1$ Pareto weight $\mu(p,m)\in(0,1)$ is given, and household demand is

$$
x(p,m)=\xi\bigl(p,m,\mu(p,m)\bigr),\qquad\xi(p,m,\mu)=\arg\max_{x\in X,\ p\cdot x\le m}\ \mu\,u^A(x)+(1-\mu)\,u^B(x),
$$

where the maximizer exists, is interior, and $\xi$ is $C^1$. The pseudo-Slutsky matrix is $S=D_px+(D_mx)\,x^{\top}$.

**Theorem (Browning and Chiappori 1998).** For all $(p,m)$,

$$
S(p,m)=\Sigma(p,m)+a(p,m)\,b(p,m)^{\top},
$$

where $\Sigma$ is symmetric and negative semidefinite, $a=\partial\xi/\partial\mu$ and $b=\nabla_p\mu+(\partial\mu/\partial m)\,x$. In particular $S-S^{\top}$ has rank at most two and $S$ differs from a Slutsky matrix by a matrix of rank at most one.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Expansion

- For fixed $\mu$, $\xi(\cdot,\cdot,\mu)$ is the Marshallian demand of the strictly concave utility $\mu u^A+(1-\mu)u^B$, so its Slutsky matrix $\Sigma$ is symmetric and negative semidefinite.
- Differentiate the composition by the chain rule in p and m and collect the terms involving derivatives of the weight.
- The extra terms factor as the outer product $a\,b^{\top}$, which has rank at most one.

## Sources

- [Browning and Chiappori (1998), Efficient intra-household allocations, Econometrica 66](https://doi.org/10.2307/2999616)

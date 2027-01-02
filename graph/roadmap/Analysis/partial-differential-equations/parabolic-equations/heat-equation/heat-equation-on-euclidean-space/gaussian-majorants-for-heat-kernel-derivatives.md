# Gaussian majorants for the derivatives of the heat kernel

Let $n\ge1$ and $p_t(z)=(2\pi t)^{-n/2}\exp(-|z|^2/(2t))$ for $t>0$ and $z\in\mathbb R^n$. Let $j\ge0$ be an integer and $\alpha$ a multi-index.

1. There is a polynomial $Q_{j,\alpha}$ in $n+1$ variables such that $\partial_z^\alpha\partial_t^jp_t(z)=Q_{j,\alpha}(z,1/t)\,p_t(z)$ for all $t>0$ and $z\in\mathbb R^n$.
2. Let $c>0$, $0<t_0<t_1<1/c$ and $r>0$. There are $C<\infty$ and $\delta>0$ such that

    $$
    \bigl|(\partial_z^\alpha\partial_t^jp_t)(x-y)\bigr|\,\exp\Bigl(\frac{c|y|^2}2\Bigr)\le C\exp(-\delta|y|^2)
    $$

    for all $t\in[t_0,t_1]$, all $x\in\mathbb R^n$ with $|x|\le r$ and all $y\in\mathbb R^n$.

The bound $t_1<1/c$ is needed, already for $j=0$ and $\alpha=0$.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): $p_t=\Phi(t/2,\cdot)$
- [Multi-indices of order at most $k$](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)

## Proof depends on

None.

## Expansion

First compare the bound with the majorant in the cited proof. The proof here uses induction on the order and the inequality $2x\cdot y\le\varepsilon|y|^2+|x|^2/\varepsilon$.

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego lecture notes, June 9, 2003, §45.1, proof of Proposition 45.4, p. 952 (not read; unverified), for the use of such majorants.
- The statement in this form and its proof are derived here.

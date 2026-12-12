# Weak cost complementarity implies subadditivity

If producing more of one good never raises the marginal cost of another, splitting product lines across firms cannot save money: cost complementarity yields economies of scope, and with nonincreasing own marginal costs it yields subadditivity.

**Setting.** Let $C(z)=F\cdot\mathbf 1[z\neq 0]+c(z)$ on $\mathbb{R}^m_+$ with $F\ge 0$, $c(0)=0$, and $c$ twice continuously differentiable on a neighborhood of the box $[0,y]$, $y\in\mathbb{R}^m_+$.

**Theorem (Baumol, Panzar and Willig 1982).**

1. If $\partial^2c/\partial z_i\partial z_j\le 0$ on $[0,y]$ for all $i\neq j$, then for every partition $\{T,N\setminus T\}$ with $y_T\neq 0\neq y_{N\setminus T}$,

    $$
    C(y_T)+C(y_{N\setminus T})-C(y)\ge F\ge 0,
    $$

    with strict economies of scope when $F>0$.
2. If in addition $\partial^2c/\partial z_i^2\le 0$ on $[0,y]$ for all $i$, then for all nonzero $a,b\ge 0$ with $a+b\le y$,

    $$
    C(a)+C(b)-C(a+b)\ge F\ge 0.
    $$

**Proof idea.** Under the sign conditions each relevant marginal cost $\partial c/\partial z_i$ is nonincreasing in the other coordinates, so

$$
c(a+b)-c(b)=\int_0^1\nabla c(b+sa)\cdot a\,ds\le\int_0^1\nabla c(sa)\cdot a\,ds=c(a).
$$

Part (1) is the case $a=y_T$, $b=y_{N\setminus T}$, where only cross partials between the two groups matter.

## Depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Proof depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Sources

- Baumol, Panzar and Willig (1982), Contestable Markets and the Theory of Industry Structure, Harcourt Brace Jovanovich; review record of the book in The Canadian Journal of Economics: [doi:10.2307/134928](https://doi.org/10.2307/134928)

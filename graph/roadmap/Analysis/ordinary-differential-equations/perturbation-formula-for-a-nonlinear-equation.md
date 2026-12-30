# Perturbation formula for a nonlinear differential equation

Let $E$ be a real Banach space, $U\subset\mathbb R\times E$ open and $f:U\to E$ continuous with a partial derivative in the state variable that is continuous from $U$ to $\mathcal L(E,E)$. For $(t,x)\in U$ let $R(s,t,x)$ be the value at time $s$ of the maximal solution of $v'=f(r,v)$ with $v(t)=x$, and let $\partial_3R$ be the derivative of $R$ in $x$.

Let $t_0\le t_1$ and let $u:[t_0,t_1]\to E$ be continuously differentiable. Suppose that for every $\sigma\in[t_0,t_1]$ the point $(\sigma,u(\sigma))$ lies in $U$ and the maximal solution through it is defined at the time $t_1$. Then

$$
u(t_1)-R\bigl(t_1,t_0,u(t_0)\bigr)=\int_{t_0}^{t_1}\partial_3R\bigl(t_1,\sigma,u(\sigma)\bigr)\,\bigl(u'(\sigma)-f(\sigma,u(\sigma))\bigr)\,d\sigma .
$$

The left side compares $u$ with the exact solution that has the same value at $t_0$; the integrand carries the defect of $u$ at the time $\sigma$ to the time $t_1$. This is a nonlinear form of the variation of constants formula, also called the Alekseev–Gröbner formula.

## Depends on

- [The differential of a nonlinear ODE with respect to its initial data](dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): the solution map $R$, its domain and its derivatives.

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): its formula for $\partial_2R$ shows that the integrand is the derivative of $\sigma\mapsto R(t_1,\sigma,u(\sigma))$.
- [Fréchet derivative of a composition](../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the chain rule for $\sigma\mapsto R(t_1,\sigma,u(\sigma))$.
- [Integral of a derivative on an ordered interval](../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Related topics

- [Duhamel's formula (variation of constants)](duhamel-variation-of-constants.md): the linear case with constant coefficients.

## Expansion

A good expansion:

- checks the statement against the source on the nonlinear variation of constants formula credited below, with an exact theorem and page;
- gives a page to the derivative of $\sigma\mapsto R(t_1,\sigma,u(\sigma))$ along a continuously differentiable curve $u$.

## Sources

The main result is derived here. The solution map $R$ and its derivatives are those of the [page linked above](dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md), and the following source is credited for the subject only.

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section I.14, on the nonlinear variation of constants formula (not read; unverified).

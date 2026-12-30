# Derivative of the terminal state along a curve

Let $E$ be a real Banach space, $U\subset\mathbb R\times E$ open and $f:U\to E$ continuous with a partial derivative in the state variable that is continuous from $U$ to $\mathcal L(E,E)$. For $(t,x)\in U$ let $R(s,t,x)$ be the value at time $s$ of the maximal solution of $v'=f(r,v)$ with $v(t)=x$, and let $\partial_3R$ be the derivative of $R$ in $x$.

Let $t_0<t_1$ and let $u:[t_0,t_1]\to E$ be continuously differentiable. Suppose that for every $\sigma\in[t_0,t_1]$ the point $(\sigma,u(\sigma))$ lies in $U$ and the maximal solution through it is defined at the time $t_1$. Define $G(\sigma)=R(t_1,\sigma,u(\sigma))$. Then $G$ is continuously differentiable on the closed interval, with

$$
G'(\sigma)=\partial_3 R(t_1,\sigma,u(\sigma))\bigl(u'(\sigma)-f(\sigma,u(\sigma))\bigr).
$$

Derivatives at the endpoints are one-sided. The observation time $t_1$ is fixed, even when the starting time approaches $t_1$.

## Depends on

- [The differential of a nonlinear ODE with respect to its initial data](dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): the solution map $R$, its domain and its derivatives.
- [Continuous differentiability on a set](../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): the solution domain is open, the solution map is $C^1$ and $\partial_2R=-\partial_3R\,f$ at the starting data.
- [Pairing two derivatives](../calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivatives-of-maps-into-products/pairing-two-derivatives.md)
- [Testing smoothness in each coordinate](../calculus-in-normed-spaces/smooth-maps/coordinatewise-smoothness-in-finite-products/testing-smoothness-in-each-coordinate.md): apply this to the triple after extending the curve at both endpoints.
- [Composition of continuously differentiable maps on sets](../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): the triple stays in the open solution domain.
- [Fréchet derivative of a composition](../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the chain rule for $\sigma\mapsto R(t_1,\sigma,u(\sigma))$.

## Expansion

Differentiate the triple of arguments in the real direction $1$. The observation time contributes zero, the starting time contributes one, and the state contributes $u'(\sigma)$. At the endpoints use affine extensions with the prescribed one-sided slopes. Check that only the state derivative of the vector field is needed, not a time derivative.

## Sources

Derived here from the first variation formula and the chain rule.

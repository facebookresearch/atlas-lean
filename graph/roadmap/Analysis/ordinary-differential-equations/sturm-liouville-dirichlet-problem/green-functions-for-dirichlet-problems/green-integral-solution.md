# Dirichlet solution from a classical Green function

On $I=[0,1]$ let $Lu=au''+bu'+cu$, where $a:I\to\mathbb R$ and $b,c:I\to\mathbb C$ are continuous and $a(x)>0$ throughout $I$. Suppose $g$ is a classical Dirichlet Green function for $L$. For each continuous $f:I\to\mathbb C$, the function

$$
u(x)=\int_0^1 g(x,y)f(y)\,dy
$$

belongs to $C^2(I;\mathbb C)$, vanishes at $0$ and $1$, and satisfies $Lu=f$.

## Depends on

- [Dirichlet realization of a second-order ordinary differential expression](second-order-dirichlet-realization.md)
- [Classical Green function for a second-order Dirichlet problem](classical-dirichlet-green-function.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

None.

## Expansion

- Prove that if $\alpha,\beta$ are continuously differentiable on an interval and $h(x,y)$ is continuous on $\alpha(x)\le y\le\beta(x)$, with a continuous partial derivative $h_x$ there, then $\frac{d}{dx}\int_{\alpha(x)}^{\beta(x)}h(x,y)\,dy=\beta'(x)h(x,\beta(x))-\alpha'(x)h(x,\alpha(x))+\int_{\alpha(x)}^{\beta(x)}h_x(x,y)\,dy$ (used without proof in Hunter and Nachtergaele, 2001, §10.3, proof of Proposition 10.12, (10.18), p. 255).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf), World Scientific, 2001, §10.3, (10.9)–(10.11), p. 253, and Proposition 10.12, including (10.17)–(10.18), pp. 255–256.

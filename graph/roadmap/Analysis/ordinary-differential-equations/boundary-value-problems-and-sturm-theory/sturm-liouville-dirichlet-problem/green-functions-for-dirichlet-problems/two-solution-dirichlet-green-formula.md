# Two-solution formula for the Dirichlet Green function

On $I=[0,1]$ let $Lu=au''+bu'+cu$, with continuous coefficients $a,b,c:I\to\mathbb C$ and $a$ nowhere zero. Suppose $Lu=0$ has no nonzero solution satisfying both Dirichlet conditions $u(0)=u(1)=0$. Choose nonzero solutions $v,w$ of $Lu=0$ with $v(0)=0$ and $w(1)=0$, and put $W=vw'-v'w$. There is a unique classical Dirichlet Green function for $L$. Its values on $I^2$ are

$$
g(x,y)=\frac{v(\min\{x,y\})\,w(\max\{x,y\})}{a(y)W(y)}.
$$

## Depends on

- [Dirichlet realization of a second-order ordinary differential expression](second-order-dirichlet-realization.md)
- [Classical Green function for a second-order Dirichlet problem](classical-dirichlet-green-function.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Independence of solutions vanishing at opposite endpoints](independence-at-opposite-endpoints.md)
- [Nonvanishing of the Wronskian of independent solutions](nonvanishing-wronskian-of-solutions.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf), World Scientific, 2001, §10.3, (10.19)–(10.23) and the uniqueness assertion at the end of p. 256.

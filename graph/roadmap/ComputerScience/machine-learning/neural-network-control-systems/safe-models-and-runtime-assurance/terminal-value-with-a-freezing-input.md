# Terminal value of the differential game with a freezing input

In the differential game with nonanticipative disturbance strategies, let $g:\mathbb R^n\to\mathbb R$ be the bounded Lipschitz function defining the closed target $G_0=\{g\le 0\}$. Augment the disturbance set $D$ to $D\times[0,1]$. Write $\widetilde\Gamma_t$ for the nonanticipative strategies with this output set. Each response $\widetilde\gamma[u]=(d,b)$ now includes a measurable speed $b:[t,0]\to[0,1]$.

For $x\in\mathbb R^n$ and $-T\le t\le 0$, let $Y^{u,(d,b)}_{x,t}$ be the trajectory starting at $x$ at time $t$ with

$$
\dot Y(s)=b(s)f(Y(s),u(s),d(s))\quad\text{for a.e. }s\in[t,0].
$$

The **terminal value** is

$$
v(x,t)=\inf_{\widetilde\gamma\in\widetilde\Gamma_t}
\sup_{u\in\mathcal U_t}g\left(Y^{u,\widetilde\gamma[u]}_{x,t}(0)\right).
$$

The payoff samples only the endpoint. The disturbance can stop the motion by setting $b=0$ or use the original dynamics with $b=1$.

## Depends on

- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Backward reachable tube of a closed target](backward-reachable-tube-of-a-closed-target.md)
- [Greatest lower bound of a subset](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

## Sources

- I. M. Mitchell, A. M. Bayen and C. J. Tomlin, [*A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*](https://www.cs.ubc.ca/~mitchell/Papers/publishedIEEEtac05.pdf), IEEE Transactions on Automatic Control 50 (2005), §II-A, Assumption 3; Appendix A, pp. 953–954, (10) and the discussion of the freezing input; Appendix B, p. 955, (16).

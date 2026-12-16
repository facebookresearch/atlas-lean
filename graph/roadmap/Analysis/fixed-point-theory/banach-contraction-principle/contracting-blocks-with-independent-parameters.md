# Contracting blocks with independent parameters

Let $C$ be a nonempty closed subset of a Banach space, $\Lambda$ a subset of a Banach space and $K_\lambda:C\to C$ a family indexed by $\lambda\in\Lambda$.

Suppose the maps $K_\lambda:C\to C$ satisfy the summable mixed composition bound and depend continuously on $\lambda$ at each fixed state. For every fixed $m\ge1$ and $x\in C$, the map

$$(\lambda_1,\ldots,\lambda_m)\longmapsto K_{\lambda_m}\circ\cdots\circ K_{\lambda_1}(x)$$

is continuous on $\Lambda^m$. Moreover one can choose $m$ such that all these length-$m$ compositions are contractions with the same bound $\theta_m<1$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Summable mixed composition bound](summable-mixed-composition-bound.md)

## Expansion

Attach the induction after (9.43), p. 269: at the last step use the common one-step Lipschitz bound on the change of input and pointwise parameter continuity at the limiting input; summability gives $\theta_m<1$ for large $m$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, proof of Theorem 9.12, p. 269, continuity induction after (9.43) and choice of a sufficiently long block.

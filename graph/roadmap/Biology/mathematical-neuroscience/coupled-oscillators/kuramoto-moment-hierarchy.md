# Kuramoto moment hierarchy and linearization at incoherence

Let $K>0$, let $g$ be a probability density on $\mathbb R$, and take a continuum Kuramoto solution with initial phase law $h$ independent of frequency. With the conditional laws transported along characteristics, $Z_0=1$, and for each integer $j\ge 1$ the moments satisfy

$$
\partial_t Z_j=ij\omega Z_j+\frac{jK}{2}
\left(\eta Z_{j-1}-\overline\eta Z_{j+1}\right),\qquad Z_j(0,\omega)=h_j.
$$

Here $\eta=(Z_1,P_0)$ and the time derivative is taken at fixed frequency, from the right at zero. Each $Z_j(t,\cdot)$ belongs to $L^2(g\,d\omega)$ since $|Z_j|\le 1$.

Keeping just the terms linear in the positive modes about the incoherent state gives $\dot u_j=T_j u_j$ on the multiplication domain: only $j=1$ retains a coupling term, $K(u_1,P_0)P_0/2$. The moment equations do not require a convergent density series.

## Depends on

- [Continuum Kuramoto flow and order parameter](continuum-kuramoto-flow.md)
- [Incoherence](kuramoto-incoherence.md)
- [Linear operators for Kuramoto phase modes](kuramoto-mode-operators.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), (2.3), (2.5), (3.1)–(3.7), the remark before §3.1 and (6.1).

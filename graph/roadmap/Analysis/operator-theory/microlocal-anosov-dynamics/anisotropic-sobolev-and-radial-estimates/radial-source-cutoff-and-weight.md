# Homogeneous cutoff and weight at a radial source

Let $M$ be a closed smooth manifold, $Y = T^*M \setminus 0$ its cotangent bundle with the zero section removed, and $\kappa : Y \to S^*M = Y/\mathbb{R}_{>0}$ the projection onto positive rays. A conic set is a union of such rays. Fix a fiber norm $|\xi|$ smooth off the zero section, and write $|(x,\xi)| = |\xi|$. Let $p$ be a smooth real Hamiltonian on $T^*M$ with $p(x,r\xi)=r p(x,\xi)$ for $r>0$. Write $\Phi_t = e^{tH_p}$ for its Hamiltonian flow.

Let $L \subset Y$ be closed, conic and invariant under $\Phi_t$. Suppose an open conic neighborhood $U$ of $L$ satisfies both radial source conditions:

- For every neighborhood $V$ of $\kappa(L)$ in $S^*M$, one has $\kappa(\Phi_{-t}(U)) \subset V$ for all sufficiently large $t$.
- There are $C,\theta>0$ such that $|\Phi_{-t}(x,\xi)| \ge C^{-1} e^{\theta t}|\xi|$ for all $(x,\xi) \in U$ and $t \ge 0$.

Then there exist smooth functions $f_0 : Y \to [0,1]$ and $f_1 : Y \to [0,\infty)$, homogeneous in the sense that $f_j(x,r\xi)=r^j f_j(x,\xi)$ for $j=0,1$ and $r>0$, and a constant $c>0$ such that:

- $f_0$ equals $1$ on a neighborhood of $L$, has support contained in $U$, and satisfies $H_p f_0 \le 0$ throughout $Y$.
- $f_1(x,\xi) \ge c|\xi|$ throughout $Y$, and $H_p f_1 \le -c f_1$ on $U$.

## Depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Smooth separation of disjoint closed sets](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md)
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), 543–577, [arXiv:1306.4203v4](https://arxiv.org/pdf/1306.4203v4), §2.3, (2.12), p. 9, and §C.3, Lemma C.1, parts 1–2, pp. 34–35 (not read; unverified).

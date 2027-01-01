# Cutting off a holomorphic function gives compactly supported barred derivatives

Let $U\subseteq\mathbb C^n$ be a domain, $n\ge2$, and let $K\subset U$ be compact with $U\setminus K$ connected. Suppose $f$ is holomorphic on $U\setminus K$. Choose a smooth real function $\chi$ with compact support in $U$ that equals $1$ on an open neighborhood of $K$. Define $f_0=(1-\chi)f$ on $U\setminus K$ and $f_0=0$ on $K$.

Then $f_0$ is smooth on $U$. Set $g_j=\partial f_0/\partial\bar z_j$ in $U$ and extend $g_j$ by zero outside $U$. Each $g_j$ is smooth on all of $\mathbb C^n$, with support compactly contained in $U\setminus K$. On $U\setminus K$ one has

$$g_j=-f\,\frac{\partial\chi}{\partial\bar z_j}.$$

These coefficients satisfy the compatibility equations on $\mathbb C^n$:

$$\frac{\partial g_j}{\partial\bar z_\ell}=\frac{\partial g_\ell}{\partial\bar z_j}\qquad(1\le j,\ell\le n).$$

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy of $f$ means complex Fréchet differentiability at every point of $U\setminus K$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth means continuously differentiable to every order in the underlying real coordinates.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): take the barred derivative along each complex coordinate vector.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the support of a coefficient is the closure of its nonzero set.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact support in the stated open set means this closure is compact and contained in that set.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the hypotheses on the domain and on its complement of the compact set are those of the extension theorem.

## Proof depends on

- [Holomorphic functions of several variables are smooth](../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): $f$ is smooth where defined. The product is smooth there, and the zero prescription for $f_0$ is smooth near $K$ because $1-\chi$ vanishes on a neighborhood, not just on $K$.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-2.md): on the open set $U$, a barred derivative of the smooth $f_0$ is smooth, by applying the regularity theorem at each finite order.
- [Leibniz rule for Wirtinger derivatives](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): differentiate $(1-\chi)f$ on $U\setminus K$.
- [Bar Deriv Along eq zero of differentiable At](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): the term involving the barred derivative of $f$ vanishes, leaving the stated minus sign.
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md): the support of each coefficient lies in the compact support of $\chi$ and misses the open set where $\chi$ is identically one near $K$. Outside the support of $\chi$ the coefficient is locally zero, so its zero extension is smooth also at the boundary of $U$.
- [Bar Deriv Along comm](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-comm.md): on $U$ the two barred derivatives of the smooth $f_0$ commute. Off $U$ both sides vanish locally.

## Related topics

- [Hartogs extension theorem](hartogs-extension.md): the extension theorem goes on to solve the system with these coefficients; the cutoff alone does not produce a holomorphic extension.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=135), v4.5 (December 9, 2026), §4.3, first part of the proof of Theorem 4.3.1, printed p. 135; equation (4.1) in §4.2, p. 132. Constructing the cutoff is posed as an exercise in Exercise 4.3.1, p. 136.

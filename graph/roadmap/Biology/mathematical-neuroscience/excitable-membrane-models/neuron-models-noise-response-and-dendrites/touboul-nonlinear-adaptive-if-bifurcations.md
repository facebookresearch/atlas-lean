# Touboul bifurcation classification of nonlinear adaptive integrate-and-fire neurons

For adaptive integrate-and-fire neurons with a convex spike current of positive curvature, the subthreshold dynamics at fixed adaptation rate are organized by one Bogdanov-Takens point joining saddle-node and Andronov-Hopf curves, with an explicit sign deciding Hopf criticality.

Let $\dot v = F(v) - w + I$, $\dot w = a(b v - w)$ with fixed $a > 0$ and parameters $(b, I) \in \mathbb{R}^2$, where $F \in C^3(\mathbb{R})$ has $F'' > 0$ everywhere, $F'(v) \to +\infty$ as $v \to +\infty$ and $\int^{\infty} dv/F(v) < \infty$, so $v$ blows up in finite time; spikes reset $(v, w) \mapsto (v_r, w + d)$, and only the flow between resets is studied. Assume $a$ and $b$ lie in the range of $F'$, and let $v_a = (F')^{-1}(a)$.

**Theorem (Touboul, 2008).** Under the hypotheses above, equilibria are the solutions of $F(v) - b v + I = 0$; saddle-node bifurcations occur at $v = (F')^{-1}(b)$, $I = b v - F(v)$; for $b > a$ the equilibrium $v_a$ undergoes a transversal Andronov-Hopf bifurcation as $I$ crosses $I_H(b) = b v_a - F(v_a)$; and the two curves meet at the unique Bogdanov-Takens point $b = a$, $I = a v_a - F(v_a)$, which is nondegenerate because $F''(v_a) > 0$. The Hopf bifurcation is subcritical if $\ell > 0$ and supercritical if $\ell < 0$, where

$$
\ell = F'''(v_a) + \frac{F''(v_a)^2}{b - a} ,
$$

and $\ell = 0$ marks a degenerate (Bautin) Hopf point not covered by this statement. The quadratic and exponential integrate-and-fire models satisfy the hypotheses.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Planar Hopf normal form and first Lyapunov coefficient](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/planar-hopf-normal-form-and-first-lyapunov-coefficient.md)
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Equilibria and Jacobian (trace F'(v) - a, determinant a(b - F'(v))) as functions of (b, I).
2. Saddle-node and Hopf curves, transversality d(trace)/dI = F''(v_a)/(b - a) > 0, and the nondegenerate Bogdanov-Takens point.
3. First Lyapunov coefficient at the Hopf points and the sign of ell.

## Sources

- [J. Touboul, *Bifurcation analysis of a general class of nonlinear integrate-and-fire neurons*, SIAM J. Appl. Math. 68 (2008), 1045-1079](https://doi.org/10.1137/070687268)

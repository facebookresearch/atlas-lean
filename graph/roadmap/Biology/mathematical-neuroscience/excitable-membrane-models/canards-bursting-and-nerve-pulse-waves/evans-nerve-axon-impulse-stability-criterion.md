# Evans stability criterion for nerve axon impulses

For nerve axon equations, if the linearization about a travelling impulse has a simple translation eigenvalue at zero and its semigroup decays exponentially on the complementary subspace, then nearby solutions converge exponentially to a translate of the impulse.

Let $u_t = u_{xx} + f(u, w)$, $w_t = g(u, w)$ with $u \in \mathbb{R}$, $w \in \mathbb{R}^n$, $x \in \mathbb{R}$ and $f, g$ smooth with $(0,0)$ a stable rest state, and let $U(x + ct)$, $c > 0$, be a travelling impulse converging exponentially to the rest state as $x + ct \to \pm\infty$. Let $L$ be the linearization about $U$ in the moving frame on the space $X$ of bounded uniformly continuous functions with the supremum norm. Assume that $0$ is an isolated, algebraically simple eigenvalue of $L$ with eigenfunction $U'$, let $P$ be the spectral (Riesz) projection onto its eigenspace, and assume the semigroup bound $\|e^{tL}(I - P)\| \le K_0 e^{-\kappa t}$ for all $t \ge 0$ with $K_0 \ge 1$ and $\kappa > 0$.

**Theorem (Evans, 1973).** Under the hypotheses above, there are $\delta, C > 0$ such that every solution with $\|(u,w)(\cdot,0) - U\|_\infty < \delta$ satisfies, for some phase $\theta$ and all $t \ge 0$,

$$
\big\| (u,w)(\cdot, t) - U(\cdot + ct + \theta) \big\|_\infty \le C e^{-\kappa t} \big\| (u,w)(\cdot,0) - U \big\|_\infty .
$$

Thus, given the exponential semigroup bound on the complement of the translation mode, the impulse is nonlinearly orbitally stable with asymptotic phase. Evans's paper establishes this conditional nonlinear stability for nerve axon equations; deriving the semigroup bound from spectral information in this setting is a separate problem not stated here.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linearization about the impulse and the location of its essential spectrum in Re lambda < 0.
2. Semigroup estimates on the complement of the translation eigenspace.
3. Nonlinear orbital stability with asymptotic phase by a variation-of-constants and contraction argument.

## Sources

- [J. W. Evans, *Nerve axon equations. III. Stability of the nerve impulse*, Indiana University Mathematics Journal 22 (1973), no. 6, 577-593](https://doi.org/10.1512/iumj.1973.22.22048)
